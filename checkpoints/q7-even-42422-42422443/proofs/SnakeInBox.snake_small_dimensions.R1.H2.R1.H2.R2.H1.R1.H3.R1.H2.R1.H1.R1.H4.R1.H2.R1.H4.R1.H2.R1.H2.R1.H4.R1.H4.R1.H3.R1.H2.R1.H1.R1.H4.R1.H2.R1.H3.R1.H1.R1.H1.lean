import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s38135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034801) (lf 936825693676208140) (lf 57349)) (node (lf 15100813457) (lf 1080958479508570156) (lf 1062957271447273520) (lf 15100813457)) (node (lf 1630279) (lf 783720896249823260) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 127552476479583) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3506479) (lf 9002812830075578630164) (lf 9597722763)) (node (lf 33538124898341) (lf 16643981379) (lf 936859778536783932) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 6715425585324827770924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3318163) (lf 891802890870849572) (lf 3422724115)) (node (lf 133603213598867) (lf 8855211853688846254096) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443482325) (lf 8855401021365870575662) (lf 16443482325) (lf 16443482325)) (node (lf 66528306159701) (lf 828752500516913188) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101715094462601) (lf 954870333050617872) (lf 8560118003799113007142) (lf 101715094462601)) (node (lf 3825639449) (lf 819738698689249304) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 123159127523406) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 936856483760046148) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 3260675) (lf 738671706776043540) (lf 1335435)) (node (lf 94569074278532) (lf 963877534318641198) (lf 1098993765584617520) (lf 94569074278532)) (node (lf 1712327) (lf 954862082686615580) (lf 1712327) (lf 1712327)) (node (lf 9076870068535266164902) (lf 1044912086343999500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652997285959254020) (lf 3522875) (lf 1098959680723976212) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 1008923977362178134) (lf 9002920942854914785348) (lf 95119232770189)) (node (lf 15101206673) (lf 113261241024556) (lf 15101206673) (lf 15101206673)) (node (lf 16040911055) (lf 1062960569982378058) (lf 16040911055) (lf 16040911055))) (node (node (lf 29138736029715) (lf 3244397) (lf 828752495416639524) (lf 29138736029715)) (node (lf 33538930286629) (lf 7896017190651223769104) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134423) (lf 131953475846196) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028053) (lf 936839991085629478) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85232590957988797898440714) (lf 927848735823216664) (lf 8707908129171172032550) (lf 85232590957988797898440714)) (node (lf 94905178124558541550600218) (lf 9297933715856727310360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 131956025983066) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 1062970467466182748) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 9002758786880050085908) (lf 10000375941)) (node (lf 3825524773) (lf 13087719478) (lf 9002893911361545863218) (lf 3825524773)) (node (lf 1663051) (lf 14227767324) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 891802892548751396) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723143) (lf 3260743) (lf 9002920916466635718676) (lf 5301723143)) (node (lf 91277957943849737030778894) (lf 6420151563962208682000) (lf 9002956972751445442630) (lf 91277957943849737030778894)) (node (lf 120410819158163) (lf 8265105209906579554348) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991730552880) (lf 738667313829806092) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087250813074) (lf 3309941) (lf 8117450188125295378468) (lf 954862087250813074)) (node (lf 101716973625493) (lf 9150422809263519252496) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843353) (lf 9297996782744185028662) (lf 1843353) (lf 1843353)) (node (lf 16712130791) (lf 1098971776694517802) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127537679366701088780) (lf 102265520603164) (lf 1062942977796046890) (lf 85837127537679366701088780)) (node (lf 68723570810925) (lf 9297978751853001097240) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 9150593980134220103758) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 6125057699778824273932) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 909808493555744788) (lf 11208417415)) (node (lf 102816082665643) (lf 981891933633462330) (lf 7674755362948341383224) (lf 102816082665643)) (node (lf 61028331806791) (lf 1080987063388209180) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930605) (lf 111057050353712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44533509398541) (lf 3227987) (lf 6789149506826970382372) (lf 44533509398541)) (node (lf 62125695672337) (lf 9663905808) (lf 8707908158857985982556) (lf 62125695672337)) (node (lf 64327672045637) (lf 7896026214343152943150) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 765693309640589332) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 3359103) (lf 9003056033251550101540) (lf 12282159251)) (node (lf 101717107957911) (lf 8855401004873196158992) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 9298276005921082507318) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710125199416) (lf 945853787410153522) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1826977) (lf 138549404860444) (lf 1062950674377408560) (lf 1826977)) (node (lf 565315) (lf 8855364980474223640600) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 974959) (lf 8707628891700623392780) (lf 974959) (lf 974959))))) (node (node (node (node (lf 155659) (lf 17249050865) (lf 1098955282677465100) (lf 155659)) (node (lf 352291) (lf 1116987273641484332) (lf 1044943972181000240) (lf 352291)) (node (lf 12027736546106338197510) (lf 981879282806915100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927751) (lf 666609717040283660) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3277107) (lf 7748461254658811691028) (lf 11476787339)) (node (lf 59927477723179) (lf 963883583041880142) (lf 990906273405468732) (lf 59927477723179)) (node (lf 62127843434513) (lf 7822230229749414133804) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 1098986069003329604) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3473761) (lf 990882084149395492) (lf 10134659219)) (node (lf 8929061900174174208146) (lf 6715398548333900709904) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443416725) (lf 9298167915131978907694) (lf 16443416725) (lf 16443416725)) (node (lf 66528305913909) (lf 936838891574001700) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10805780629) (lf 1116999919636250640) (lf 1098969576328626214) (lf 10805780629)) (node (lf 12416639157) (lf 1080947480969052184) (lf 12416639157) (lf 12416639157)) (node (lf 12839492372788973043740) (lf 117661971955796) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255135803) (lf 1062957273326649412) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 7748371182666264117268) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 1135014320159031342) (lf 1062977062656868400) (lf 3691372583)) (node (lf 15637995657) (lf 837769590141796380) (lf 15637995657) (lf 15637995657)) (node (lf 7584161893) (lf 81368088805396) (lf 7584161893) (lf 7584161893))) (node (node (lf 774698310208405636) (lf 3326269) (lf 7748515297854340235284) (lf 774698310208405636)) (node (lf 95119165653132) (lf 1008926176385433690) (lf 8707800059272789360708) (lf 95119165653132)) (node (lf 50033618231379) (lf 123156845821996) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1062963868517261392) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 3211631) (lf 8707691955289546227748) (lf 46732801155093)) (node (lf 64325255864357) (lf 6863008529720864587792) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761493) (lf 8855364995867386429492) (lf 1761493) (lf 1761493)) (node (lf 1135043461982863572) (lf 1062940780652232742) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698111115) (lf 981891931351760920) (lf 882798990016774186) (lf 14698111115)) (node (lf 102816283967642) (lf 8855220865286147522584) (lf 102816283967642) (lf 102816283967642)) (node (lf 778319) (lf 136354475212896) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 1099008060578234476) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221666949) (lf 3522841) (lf 7305676346494193844244) (lf 13221666949)) (node (lf 7046897703) (lf 981884785264377910) (lf 9002947954557074407474) (lf 7046897703)) (node (lf 12175328519691862294538) (lf 16107044892) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 990882084351082532) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 3244363) (lf 8707800032884510294036) (lf 11745239183)) (node (lf 96218677297294) (lf 83572547584016) (lf 8117513259410799607882) (lf 96218677297294)) (node (lf 8929206034056162730178) (lf 9298140892434703007788) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192074449) (lf 801717708613107724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 3424633) (lf 8707755005684329529380) (lf 1237015)) (node (lf 828761849185206420) (lf 117657408552976) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398278219) (lf 123157516910646) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 107761266884656) (lf 16577880247) (lf 16577880247))) (node (node (lf 270359) (lf 548892) (lf 882803388063301680) (lf 270359)) (node (lf 11658900734477227950124) (lf 9150422813661565763608) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 843877) (lf 8265123246295321624660) (lf 843877) (lf 843877)) (node (lf 9445872513900345131228) (lf 738667308729532428) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 84122371432583) (lf 3326245) (lf 1044916484390125588) (lf 84122371432583)) (node (lf 129205167038635) (lf 1135009371618508858) (lf 9002956965054864048184) (lf 129205167038635)) (node (lf 61028197556239) (lf 1135039055815114780) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314407980) (lf 909824987639660594) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10035389090458612408334) (lf 3539285) (lf 7674593222366639472676) (lf 10035389090458612408334)) (node (lf 63225878470707) (lf 1080943082922541072) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544308438262509879316) (lf 8264979110216524578862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896691) (lf 81372987752468) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 3506559) (lf 828753594659766310) (lf 14429905047)) (node (lf 828762948696850582) (lf 8855419019271705673744) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 136351925076026) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 101164197052472) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 999887088542466190) (lf 810742501865848876) (lf 111055640952880) (lf 999887088542466190)) (node (lf 1614019) (lf 8043744270026546003992) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 81372988039188) (lf 1597603) (lf 1597603)) (node (lf 2105591) (lf 882782497342357516) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204357) (lf 2105593) (lf 8707800028486463782924) (lf 1204357)) (node (lf 1400995) (lf 878301994572759086) (lf 1044946171204288560) (lf 1400995)) (node (lf 13893165191) (lf 810743593928343580) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 801717705861644300) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3424567) (lf 882786895388966932) (lf 13624500363)) (node (lf 59926672416805) (lf 1080977173353726030) (lf 990907372917112892) (lf 59926672416805)) (node (lf 1513271052884099088) (lf 100067101294636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7449731119) (lf 990900776048754758) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3162467) (lf 6789203550022498926628) (lf 12013723795)) (node (lf 31339638579221) (lf 7822203192758487072784) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 8264961099116549947444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434528969722038816768052) (lf 1098968478159634468) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10805780617) (lf 774708756306296856) (lf 8560172046994641551398) (lf 10805780617)) (node (lf 12416622745) (lf 6641602569237720039448) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766869) (lf 136353669906516) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 990906276358357072) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 9002749779680795328532) (lf 4630618117)) (node (lf 127005875364007) (lf 13087703092) (lf 9002839868166017318962) (lf 127005875364007)) (node (lf 1908933) (lf 981884780365135900) (lf 1908933) (lf 1908933)) (node (lf 136905372803303) (lf 936830092729516052) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94567463469188) (lf 3195205) (lf 7674737328758622568468) (lf 94567463469188)) (node (lf 129753983254668) (lf 1117015865977405536) (lf 9002956971651933814852) (lf 129753983254668)) (node (lf 102158438020456222141603906) (lf 7822347323339725979692) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695729) (lf 1044950569250971730) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 909817289648865316) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 8855256889685120040976) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101255833) (lf 8265105214304626065460) (lf 15101255833) (lf 15101255833)) (node (lf 1135043461982617780) (lf 93467615658026) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 33537051025429) (lf 1135014318682636312) (lf 990885382684278826) (lf 33537051025429)) (node (lf 1126002723126591642) (lf 8264952076524132401176) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 138555109113976) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 666609714691473420) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 8117333085738890510356) (lf 4764852231)) (node (lf 7046897713) (lf 1080971125167358006) (lf 8707908135768241799218) (lf 7046897713)) (node (lf 129206509461643) (lf 1008922871206674460) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 93464864096298) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3178833) (lf 9002956945263654748180) (lf 11745222791)) (node (lf 3288719405) (lf 8264825971336519286800) (lf 8117513262709334491216) (lf 3288719405)) (node (lf 8929206034056095482002) (lf 9150666019036560490540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419314385) (lf 909804099670196236) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838675991) (lf 3187075) (lf 7748569349845961801764) (lf 5838675991)) (node (lf 1098977826827436180) (lf 136349106503696) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608357357961242) (lf 8265096208204882935862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 115457848393776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 221199) (lf 117660831105052) (lf 1062947375842476080) (lf 221199)) (node (lf 516151) (lf 117657945423896) (lf 516151) (lf 516151)) (node (lf 942183) (lf 8265123247394833252438) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 6272640659568023879692) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10268844169) (lf 3162411) (lf 801722101559345172) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 14362894422) (lf 9003074058645175894072) (lf 8633859947400709554314)) (node (lf 131405666967755) (lf 95669054717996) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 111057050353724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88520417976457) (lf 3490135) (lf 765702099828031524) (lf 88520417976457)) (node (lf 100617462112403) (lf 6715389541134645952528) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443416787) (lf 123156980039726) (lf 16443416787) (lf 16443416787)) (node (lf 16577880275) (lf 990873291009523732) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345598996) (lf 878285499884830736) (lf 990883183661023270) (lf 10330428900450345598996)) (node (lf 1107986125593821334) (lf 9150593946049359642640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057755) (lf 8855446063959214129210) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114409) (lf 1044936277747367992) (lf 16712114409) (lf 16712114409))) (node (node (lf 6509830173) (lf 11544059948) (lf 129749620326448) (lf 6509830173)) (node (lf 1613893) (lf 8855419023669752184856) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9127583804) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 1062926485121531916) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 6125057704176870785044) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 11677491246) (lf 1044949469739221040) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 1008901980485435420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 909804096918732812) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3359035) (lf 945837291111677972) (lf 24740957921293)) (node (lf 33538124849165) (lf 1008922877850550356) (lf 1062977062656868412) (lf 33538124849165)) (node (lf 14027448465) (lf 9150404810258172526636) (lf 14027448465) (lf 14027448465)) (node (lf 16175194319) (lf 936859779543466058) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3211625) (lf 7674647265562168016932) (lf 14161436819)) (node (lf 64325524299827) (lf 9297942718657935556624) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248672278) (lf 116560312827956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320661) (lf 828753600028540966) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 878301993096364056) (lf 8560226090190170095654) (lf 1269787)) (node (lf 1531963) (lf 7822194189957278826520) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 131955757547606) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 1044950571398529106) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9463472261) (lf 3227925) (lf 7231871355800711905300) (lf 9463472261)) (node (lf 1035923583015338118) (lf 1008913530995081268) (lf 1044932977064640562) (lf 1035923583015338118)) (node (lf 1712265) (lf 12482723868) (lf 1712265) (lf 1712265)) (node (lf 136355549880550) (lf 1062930883168428052) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3154255887) (lf 3342661) (lf 7674755343157132083220) (lf 3154255887)) (node (lf 61026049777679) (lf 1135039060579942512) (lf 9003056050843736145988) (lf 61026049777679)) (node (lf 102158438020456222074355730) (lf 8265096202707324796972) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 1098999263142838335) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 117110136316053) (lf 3539313) (lf 1044925280483246116) (lf 117110136316053)) (node (lf 134702591025331) (lf 7822257235954015617040) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711950549) (lf 102266795671606) (lf 16711950549) (lf 16711950549)) (node (lf 8121147447) (lf 945849389363642410) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 98966985670684) (lf 8117396148228301717546) (lf 51129237020685)) (node (lf 33539064438813) (lf 7896026202248525037592) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695200) (lf 8265105228598277226574) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 7748299120674179547148) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 828743699055116308) (lf 11208302727)) (node (lf 1400875) (lf 13087752250) (lf 1062950674377441336) (lf 1400875)) (node (lf 1053962173196812426) (lf 1008923970718318620) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1098971775352168490) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3293521) (lf 9003056024455457079316) (lf 1187857)) (node (lf 7583703087) (lf 774698303697944592) (lf 8707908152260916215888) (lf 7583703087)) (node (lf 51132995624981) (lf 7822230230848925761582) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837136) (lf 1062926487001071628) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268893331) (lf 3416479) (lf 9002947946860493013028) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 9150512881256066826256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 9150593966940080570422) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515496) (lf 134149546344496) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86441664369572614215221262) (lf 131952334995484) (lf 891813885987192880) (lf 86441664369572614215221262)) (node (lf 17181376672) (lf 136349643374616) (lf 17181376672) (lf 17181376672)) (node (lf 1990887) (lf 9298239994716249522262) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 8560036924712169029644) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2885787659) (lf 3326251) (lf 7674647256766074994708) (lf 2885787659)) (node (lf 26941055131685) (lf 16107044899) (lf 1062957271447273532) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 8264925065921484406828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399415980) (lf 129749620613180) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 936836693155233932) (lf 3440987) (lf 801730896981262372) (lf 936836693155233932)) (node (lf 133602810945683) (lf 7822194185559232315408) (lf 133602810945683) (lf 133602810945683)) (node (lf 121510330785941) (lf 8265069182209072152622) (lf 121510330785941) (lf 121510330785941)) (node (lf 16309182643) (lf 747687707224096804) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261038684137005078) (lf 878297594512916496) (lf 7674647266661679644710) (lf 1261038684137005078)) (node (lf 66524279136309) (lf 9298275985030361579536) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 9298239979323086733370) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 127552476479548) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805780625) (lf 963864889196724268) (lf 936856480001851440) (lf 10805780625)) (node (lf 11953940565910645915652) (lf 9298167903037351002136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 114358336872528) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 7674674273965792755724) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 8658034785) (lf 990868890009960460) (lf 90117)) (node (lf 1843361) (lf 1080971124496269356) (lf 1098986069003108400) (lf 1843361)) (node (lf 56630687948871) (lf 810742494416699420) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 129751499767903) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3522863) (lf 828743699323617300) (lf 10403029131)) (node (lf 24741897609229) (lf 16644595832) (lf 990902974870536252) (lf 24741897609229)) (node (lf 1712209) (lf 6862999537914772619308) (lf 1712209) (lf 1712209)) (node (lf 7584211051) (lf 990899676537126980) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 3375457) (lf 909817289648767012) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 9150359758868735950864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832803989) (lf 9298140893534214635566) (lf 14832803989) (lf 14832803989)) (node (lf 68727597867093) (lf 90169080774692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893321) (lf 963877532305375248) (lf 936839987327369254) (lf 10268893321)) (node (lf 8120639541) (lf 10200776728) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 131955220676686) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615731) (lf 945863683014803524) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7231862348601457147924) (lf 1597579)) (node (lf 98967120789636) (lf 1008913530592428078) (lf 1044956066809086000) (lf 98967120789636)) (node (lf 14027382921) (lf 963869282075574300) (lf 14027382921) (lf 14027382921)) (node (lf 1908841) (lf 1062926485121916940) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997286160605188) (lf 3178813) (lf 7305793440084505690132) (lf 9887652997286160605188)) (node (lf 130303739125925) (lf 1080981571400237142) (lf 7748569367438147846212) (lf 130303739125925)) (node (lf 16174948497) (lf 116559775957036) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 945870277333106768) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496389) (lf 3260781) (lf 7231952429390097743908) (lf 15944596496389)) (node (lf 33538930286613) (lf 8264952072126085890064) (lf 33538930286613) (lf 33538930286613)) (node (lf 16577650887) (lf 136351522422836) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028021) (lf 945847190340386854) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12550627475) (lf 954870333587488792) (lf 801734195516145706) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 6715398552731947221016) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 136354072559706) (lf 794719) (lf 794719)) (node (lf 68727732019293) (lf 1098999264485212252) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 765693303735009300) (lf 11074117765)) (node (lf 7046750245) (lf 927848737836482614) (lf 9002902918560800620594) (lf 7046750245)) (node (lf 12175328519692063694914) (lf 14362001436) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 909817291058266148) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3293511) (lf 7748569341049868779540) (lf 5301985295)) (node (lf 96218744414351) (lf 6641512492847125954576) (lf 9003002008747719229510) (lf 96218744414351)) (node (lf 133604958691475) (lf 8855401020266358947884) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279994892218925104) (lf 747674513084563468) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 8560172045895129923620) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 9297996761853464100880) (lf 134702591025317) (lf 134702591025317)) (node (lf 2039961) (lf 113261912113206) (lf 2039961) (lf 2039961)) (node (lf 16712130775) (lf 97865662087216) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280084) (lf 107214866432028) (lf 8117504234619358806058) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 102264782405656) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304993) (lf 9150666037728258162766) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719069) (lf 6272631652368769122316) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 936830091722620948) (lf 13355901063)) (node (lf 96218878664843) (lf 1008913531397734458) (lf 7748569360841078079544) (lf 96218878664843)) (node (lf 44535523106831) (lf 1117015860944044060) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314408036) (lf 114355585286192) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035244966473436872716) (lf 3277139) (lf 747687702123823140) (lf 10035244966473436872716)) (node (lf 7583703057) (lf 954842291477118992) (lf 9003056064037875679324) (lf 7583703057)) (node (lf 51132995510293) (lf 8264961095818015064110) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679219) (lf 81372987654164) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 3383707) (lf 9003074047650059616292) (lf 14429642899)) (node (lf 135802102669491) (lf 9150548910053085855760) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 117660227125306) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130805) (lf 1044932979212484658) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269911) (lf 138551552344092) (lf 1098979471933243440) (lf 1269911)) (node (lf 581699) (lf 8043735262827291246616) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9298276029010826690656) (lf 1925283) (lf 1925283)) (node (lf 974943) (lf 801717702841729036) (lf 974943) (lf 974943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050849) (lf 7748515293456293724172) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1116999921515298860) (lf 1098987168514752560) (lf 417827)) (node (lf 98531217821735768159698950) (lf 1008900880973791260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 738667311078342668) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3309875) (lf 8560117993903508357140) (lf 13624270987)) (node (lf 59926403964941) (lf 981897981551394894) (lf 1044949469739221052) (lf 59926403964941)) (node (lf 62128917192721) (lf 8264952087519248678956) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960495) (lf 909835982755938374) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 3490145) (lf 1044925280483147812) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 6862972500923845558288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206597) (lf 9150666020136072118318) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 990882087102545956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268876937) (lf 1134996725959720976) (lf 7674728331454972461094) (lf 10268876937)) (node (lf 101717107974297) (lf 1116976278524887064) (lf 101717107974297) (lf 101717107974297)) (node (lf 12839492374438441811996) (lf 119860995244116) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599027) (lf 1098986070345678916) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 3326221) (lf 8117306064141126238228) (lf 1089541)) (node (lf 3154436103) (lf 878301994975412276) (lf 1099005860212703280) (lf 3154436103)) (node (lf 1712325) (lf 12214255644) (lf 1712325) (lf 1712325)) (node (lf 8121032805) (lf 882786897200971796) (lf 8121032805) (lf 8121032805))) (node (node (lf 79174300680324) (lf 3350935) (lf 8117450179329202356244) (lf 79174300680324)) (node (lf 129753983303844) (lf 1117012567442522202) (lf 9002947964452679057476) (lf 129753983303844)) (node (lf 63227757764691) (lf 131952938975276) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129856946281) (lf 1098992666072973375) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 3285391) (lf 9002839860469435924516) (lf 46732801187861)) (node (lf 64325255864341) (lf 100065222246416) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711868629) (lf 8265096207105371308084) (lf 16711868629) (lf 16711868629)) (node (lf 1135043461982863540) (lf 1098969577671262246) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14698373275) (lf 1008913529116033048) (lf 909820588183650346) (lf 14698373275)) (node (lf 137451504287914) (lf 9150368770466037219352) (lf 137451504287914) (lf 137451504287914)) (node (lf 1843423) (lf 138553498501216) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 6272559594774731063308) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221798021) (lf 3326235) (lf 7453250299084138692628) (lf 13221798021)) (node (lf 3825606693) (lf 981891933365026870) (lf 9002956961756329164850) (lf 3825606693)) (node (lf 99740291233317385788735498) (lf 16643981340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 1044925280483532836) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3342667) (lf 9002947938064399990804) (lf 13892722831)) (node (lf 130853629149350) (lf 7600743184681767469072) (lf 9002956974950468698186) (lf 130853629149350)) (node (lf 8043744303020015894674) (lf 8855446056262632734764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 828739306377379852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910035) (lf 3449251) (lf 9002902910864219226148) (lf 1677910035)) (node (lf 1098979476296319140) (lf 119856431841296) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 67626206978131) (lf 131953610063926) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577781975) (lf 108860778528816) (lf 16577781975) (lf 16577781975))) (node (node (lf 270351) (lf 1597468) (lf 936846584397054000) (lf 270351)) (node (lf 95509714816837451367415836) (lf 9297996766251510611992) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 876645) (lf 9150593983432754987092) (lf 876645) (lf 876645)) (node (lf 1153060609606975724) (lf 7674584201973245181964) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 9731907719) (lf 3162407) (lf 1062930883168043028) (lf 9731907719)) (node (lf 102816082649227) (lf 1135014320964337722) (lf 8707854095871248138296) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1135043453861691420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590572) (lf 936846585403932722) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035389090458612408332) (lf 3359063) (lf 8560036937906308562980) (lf 10035389090458612408332)) (node (lf 92487031301390908245950482) (lf 1116971880478375952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509764628) (lf 113261375242286) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846332147) (lf 882786899952435220) (lf 16846332147) (lf 16846332147))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 91263492030502) (lf 7896026202252887867526)) (node (lf 1107986675685277862) (lf 9150566924451595370512) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956382669815962) (lf 138550948364346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130745) (lf 882806691161735224) (lf 16712130745) (lf 16712130745))) (node (node (lf 1318945) (lf 819749701120606252) (lf 114354578489392) (lf 1318945)) (node (lf 1630403) (lf 8855401009271242670104) (lf 1630403) (lf 1630403)) (node (lf 1089999768120737954) (lf 90169080799268) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 2105583) (lf 936825693676109836) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 8117513225325939146764) (lf 1335429)) (node (lf 1466531) (lf 878304193596047406) (lf 1098989367538040880) (lf 1466531)) (node (lf 15503909063) (lf 819750793317302300) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 76972189777932) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3473719) (lf 891794094777925652) (lf 1155085)) (node (lf 33538393350157) (lf 1117005970372755534) (lf 1062964968028782652) (lf 33538393350157)) (node (lf 12396716473473078771728) (lf 7822239236948668891180) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110620845065368920025317422) (lf 1044943972181205062) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 3260771) (lf 801730897652367396) (lf 14161207443)) (node (lf 64325255864371) (lf 8264925050528321617936) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 8855256909476329340980) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 765703205245239334) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416458905) (lf 878296495538143256) (lf 9002893904764476096550) (lf 12416458905)) (node (lf 16711622837) (lf 6715389545532692463640) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 138552693194836) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315739) (lf 1044949471886901328) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 747678905225494548) (lf 2483200005)) (node (lf 127005338427527) (lf 927848737702264884) (lf 882803388063383602) (lf 127005338427527)) (node (lf 1613961) (lf 1008906378532012060) (lf 1613961) (lf 1613961)) (node (lf 16175145191) (lf 990873288056496148) (lf 16175145191) (lf 16175145191))) (node (node (lf 94567664820356) (lf 3227973) (lf 7748524305053594992660) (lf 94567664820356)) (node (lf 1433647) (lf 1135030262339436640) (lf 8560280149878373056580) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 8265069181109560524844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186161) (lf 1062964968028889170) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516071190675) (lf 3457393) (lf 936838887815741476) (lf 99516071190675)) (node (lf 64324987297813) (lf 9150404794865009737744) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040023) (lf 8265123228703135580212) (lf 2040023) (lf 2040023)) (node (lf 2023543) (lf 882798994580340778) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 94568939094044) (lf 1044928579018031146) (lf 18143888187405)) (node (lf 33539064504365) (lf 8855247886883911794712) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 7896161339924160348238) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 7231790286609372577804) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 8560054943508725055508) (lf 4765048839)) (node (lf 1333096279248781348) (lf 1116999922186387510) (lf 9003056040948131495986) (lf 1333096279248781348)) (node (lf 1053962173398212802) (lf 1080980466318344220) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 882798991828877354) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3211601) (lf 8560280123490093989908) (lf 13892706439)) (node (lf 26941189365777) (lf 8855121781696298680336) (lf 9002956978249003581520) (lf 26941189365777)) (node (lf 1744981) (lf 9298239971626505338924) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 945832896689225740) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838659603) (lf 3219847) (lf 8117504231320823922724) (lf 5838659603)) (node (lf 1098979476296204436) (lf 138548129792016) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608357357895706) (lf 8855401025763917086774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 120955406614576) (lf 2039929) (lf 2039929))) (node (node (lf 778267) (lf 119859854393372) (lf 1098976173398310960) (lf 778267)) (node (lf 516143) (lf 119856968712216) (lf 516143) (lf 516143)) (node (lf 942187) (lf 9150566962934502342742) (lf 942187) (lf 942187)) (node (lf 1153060609204256988) (lf 747674507178983436) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 684626317392527492) (lf 3244331) (lf 7231925398996240449556) (lf 684626317392527492)) (node (lf 8633913990596238000266) (lf 14631329882) (lf 936856480001851452) (lf 8633913990596238000266)) (node (lf 114912858300559) (lf 7600842279266732589100) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 114355585286204) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 3539287) (lf 765702100633337892) (lf 114908697043081)) (node (lf 133602945179827) (lf 6862963493724590800912) (lf 133602945179827) (lf 133602945179827)) (node (lf 14295916693) (lf 131953073193006) (lf 14295916693) (lf 14295916693)) (node (lf 16577880243) (lf 1044916486538067988) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261025489527685140) (lf 107212047613968) (lf 1044926379994775590) (lf 1261025489527685140)) (node (lf 1515577) (lf 9298167898639304491024) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 9150593969139103825978) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 107761266884668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214797329) (lf 11543273516) (lf 134148203708464) (lf 2214797329)) (node (lf 1459221260487139394) (lf 9298140881439586730008) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258149) (lf 107761267105860) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 1098955282677366796) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 738671705970737172) (lf 1335431)) (node (lf 99517413499013) (lf 13087653934) (lf 1062963868517138480) (lf 99517413499013)) (node (lf 14027382981) (lf 1080959575597105180) (lf 14027382981) (lf 14027382981)) (node (lf 16577781959) (lf 936825694683004940) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 3391803) (lf 990873288056471572) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 1117009268907638868) (lf 1099008059235991612) (lf 59927477723173)) (node (lf 132506252353743) (lf 9297978762848117375020) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 8117369123332002562084) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 6862999522521609830416) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248573974) (lf 117659824472116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664576213) (lf 91268592402470) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959660571) (lf 878304192119652376) (lf 9002947947960004640806) (lf 3959660571)) (node (lf 33539064487979) (lf 8264916047727113371672) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295962) (lf 136353804124246) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846119099) (lf 1062964969908043858) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 7674593213570546450452) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1135006073083625524) (lf 1062947375842558002) (lf 1035927981061849222)) (node (lf 15638077577) (lf 1008908577555300380) (lf 15638077577) (lf 15638077577)) (node (lf 1925227) (lf 1098959680724262932) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3162439) (lf 7748542319452104507412) (lf 5301739535)) (node (lf 91277957943850287122169894) (lf 1135043458626453624) (lf 9003074065242245660740) (lf 91277957943850287122169894)) (node (lf 120410953392339) (lf 8855392013067104190508) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 1099005860212703327) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117110136283269) (lf 3178869) (lf 1062939679261163556) (lf 117110136283269)) (node (lf 99517816152213) (lf 7896044212248988041232) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040021) (lf 7896044233139708969014) (lf 2040021) (lf 2040021)) (node (lf 7986798647) (lf 990885385637429290) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569877) (lf 107214463729692) (lf 936842186350624810) (lf 51131384569877)) (node (lf 68723570860077) (lf 8264961083723387158552) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095471648) (lf 9150548944137946316878) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067245805) (lf 8117234002149041668108) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 81367887380500) (lf 13355786375)) (node (lf 32438747504683) (lf 927848738104918074) (lf 1098979471933276216) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 1080981565829988380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 4228350000) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 26939175854093) (lf 3342673) (lf 9003074038853966594068) (lf 26939175854093)) (node (lf 62125695688721) (lf 783705503086903312) (lf 9003002015344788996178) (lf 62125695688721)) (node (lf 64327135158341) (lf 8264952088618760306734) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804368) (lf 1098955284020101132) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268893319) (lf 3441021) (lf 9002956954059747770404) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 8855391997673941401616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 9298167919530025418806) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 97865662169138) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1319067) (lf 131954482479132) (lf 909828284765110320) (lf 1319067)) (node (lf 2097312) (lf 138548666662936) (lf 2097312) (lf 2097312)) (node (lf 1892547) (lf 9150666044325327929434) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 765688905688498188) (lf 1007735) (lf 1007735)))) (node (node (node (lf 5033271307) (lf 3359023) (lf 7748434233061047418900) (lf 5033271307)) (node (lf 33538393350187) (lf 16107044931) (lf 1098986069003108412) (lf 33538393350187)) (node (lf 8191291231262545068174) (lf 8855220876281263800364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302050988) (lf 891820484734795844) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 936836693155233928) (lf 3244381) (lf 828752495148138532) (lf 936836693155233928)) (node (lf 102816619585683) (lf 7895981161854204739600) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 8265096203806836424750) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 765702105733611556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261038684137005076) (lf 878301992559493136) (lf 8117369124431514189862) (lf 1261038684137005076)) (node (lf 3825655833) (lf 774702701744455704) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057749) (lf 9298276008120105762874) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018041) (lf 129751499767868) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319065) (lf 981879287706239020) (lf 945863679390810160) (lf 1319065)) (node (lf 11953940565910645915652) (lf 9150666008041444212760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 115457848500306) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 8707691942095406694412) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155653) (lf 8657969249) (lf 1044912086343712780) (lf 155653)) (node (lf 303139) (lf 1116987273641295907) (lf 936857579513495600) (lf 303139)) (node (lf 12027736550504854511682) (lf 11543085084) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 134149546344511) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3162419) (lf 7231952420594004721684) (lf 11476770955)) (node (lf 59926403964965) (lf 16913031292) (lf 1044946171204288572) (lf 59926403964965)) (node (lf 62128917192783) (lf 98967589650476) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 1044942872669577284) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 3408225) (lf 936838887815643172) (lf 5570256915)) (node (lf 8929061901273753084066) (lf 9297933711458680799248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443416773) (lf 8855446057362144362542) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867061) (lf 882795696045457444) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416393367) (lf 1008913528579162128) (lf 990883183661121574) (lf 12416393367)) (node (lf 66524279119897) (lf 981868287690506264) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839366271999406669852) (lf 136353267253326) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615707) (lf 990899679288590404) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 3293443) (lf 7305649324896429572116) (lf 1335443)) (node (lf 810742502000967812) (lf 1080971124630487086) (lf 1062970465587003440) (lf 810742502000967812)) (node (lf 1908935) (lf 1008905279020367900) (lf 1908935) (lf 1908935)) (node (lf 7584161895) (lf 1098955282677751820) (lf 7584161895) (lf 7584161895))) (node (node (lf 95117487743115) (lf 3277117) (lf 7453367392674450538516) (lf 95117487743115)) (node (lf 130303739125901) (lf 1117010368419266646) (lf 8117504248913009967172) (lf 130303739125901)) (node (lf 1080987069898670224) (lf 117659287601196) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040714415) (lf 990906273606893648) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 3309933) (lf 7674674287159932289060) (lf 29139004497941)) (node (lf 64325524332597) (lf 8855247882485865283600) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 138550545711156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641074869) (lf 990883186614173734) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14698111123) (lf 963859940656201752) (lf 828755793683021866) (lf 14698111123)) (node (lf 102816351084699) (lf 95667712540696) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 138553095848026) (lf 778331) (lf 778331)) (node (lf 68727732019261) (lf 1062977064535949416) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221601413) (lf 3473689) (lf 6567806583544469602324) (lf 13221601413)) (node (lf 3825606695) (lf 954870335600754742) (lf 8117504239017405317170) (lf 3825606695)) (node (lf 12175256455500754599946) (lf 14630469660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 936838888822538276) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3162443) (lf 8117504222524730900500) (lf 9731956875)) (node (lf 131403384971431) (lf 6715299469142098378768) (lf 8117504252211544850506) (lf 131403384971431)) (node (lf 133605361377491) (lf 9150548925446248644652) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 765688911594078220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087049461892) (lf 3375481) (lf 8707745998485074772004) (lf 954862087049461892)) (node (lf 134702591025301) (lf 113259361976336) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867253227672) (lf 116560447045686) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130743) (lf 101164197019696) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280076) (lf 286748) (lf 828760191729549360) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 8264979098121896673304) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474257) (lf 9298239990318203011150) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653533) (lf 738667307924226060) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 945837291111579668) (lf 13356032135)) (node (lf 129204361732267) (lf 1080971125435793466) (lf 8117504242315940200504) (lf 129204361732267)) (node (lf 61028197556295) (lf 1135030259721961500) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630956) (lf 120952655151152) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10035389090457605750796) (lf 3342675) (lf 7231871364596804927524) (lf 10035389090457605750796)) (node (lf 1466419) (lf 963849490866077712) (lf 9003074085033454960744) (lf 1466419)) (node (lf 64327672045589) (lf 8855256906177794457646) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332435) (lf 801722106659618836) (lf 8255332435) (lf 8255332435))) (node (node (lf 12282159239) (lf 3408255) (lf 765703199339659302) (lf 12282159239)) (node (lf 101717107859607) (lf 9298122862643030704144) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 123157785346106) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 1062947377721999410) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269903) (lf 783720904101576748) (lf 107756703416368) (lf 1269903)) (node (lf 614467) (lf 8265096191712208519192) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9298276037806919712880) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 828739301008605196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1106053) (lf 2105597) (lf 9002893890470824935436) (lf 1106053)) (node (lf 1351843) (lf 1135001675037114412) (lf 936859778536783920) (lf 1351843)) (node (lf 14430101703) (lf 1080958476085461020) (lf 14430101703) (lf 14430101703)) (node (lf 6912794663) (lf 765688908842614796) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3326259) (lf 8707691946493453205524) (lf 11476885643)) (node (lf 33538393350181) (lf 1008919579315667022) (lf 1062963868517138492) (lf 33538393350181)) (node (lf 1513271053890756686) (lf 8855247897879028072492) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449927759) (lf 936857580520210502) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 3514795) (lf 1062939679261065252) (lf 12013707411)) (node (lf 1482805) (lf 95667175669776) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 9298239972726016966702) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582389332) (lf 1044925282631090212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12416393365) (lf 89620398440472) (lf 7748515307749944885286) (lf 12416393365)) (node (lf 12416639129) (lf 1134990677302804504) (lf 12416639129) (lf 12416639129)) (node (lf 123709890978005) (lf 123159530176596) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 1062960571861532746) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 8560027921910960783380) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 837768497676632116) (lf 1099008059235991600) (lf 88859811120685952352403462)) (node (lf 15638077637) (lf 954863182198259740) (lf 15638077637) (lf 15638077637)) (node (lf 8121098345) (lf 891794096455729172) (lf 8121098345) (lf 8121098345))) (node (node (lf 774698310208405636) (lf 3547567) (lf 8560172037099036901396) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 1135026965952036954) (lf 8117513256112264724548) (lf 1062944631225090188)) (node (lf 63228026216531) (lf 136350985551916) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 1098992666073096272) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 882795691481989156) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 7896026197850478526480) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843415) (lf 8855392017465150701620) (lf 1843415) (lf 1843415)) (node (lf 1117027414004367540) (lf 93467615559722) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 981886983751221386) (lf 1080971123154092056) (lf 936842186350526506) (lf 981886983751221386)) (node (lf 137451504287898) (lf 6715425574329711493144) (lf 137451504287898) (lf 137451504287898)) (node (lf 1827035) (lf 136355548954736) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 666609713886167052) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7674611227969055965204) (lf 7231862348606289805445)) (node (lf 7046832165) (lf 1008913531129298998) (lf 8707854092572713254962) (lf 7046832165)) (node (lf 129207314800843) (lf 16912449564) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1098968476817285156) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3359055) (lf 8117513229723985657876) (lf 11745222795)) (node (lf 130853629149326) (lf 7822104113566684741648) (lf 9003002010946742485066) (lf 130853629149326)) (node (lf 8929188018558074372242) (lf 9150593961442522431532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 76974941241356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910023) (lf 3506553) (lf 8560199067492894195748) (lf 1677910023)) (node (lf 1098979476296319124) (lf 123154966773776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278171) (lf 136351656640566) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781943) (lf 111059801817136) (lf 16577781943) (lf 16577781943))) (node (node (lf 778273) (lf 113262784528412) (lf 990889780730806320) (lf 778273)) (node (lf 11658900734476825231388) (lf 113259898847256) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 942181) (lf 9150666041026793046100) (lf 942181) (lf 942181)) (node (lf 1153060609606975708) (lf 8560027917512914272268) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 84122371432581) (lf 3424553) (lf 1098959680723877908) (lf 84122371432581)) (node (lf 6862972516324592599178) (lf 13826023502) (lf 9003002001051137835064) (lf 6862972516324592599178)) (node (lf 100949364644900102929432590) (lf 6641611587432091074604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314358828) (lf 107758515421244) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 79724190736521) (lf 3408215) (lf 8707610890496253411364) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 6420241635954756255760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832804051) (lf 116559910174766) (lf 14832804051) (lf 14832804051)) (node (lf 16443662547) (lf 909808497716707348) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 107212047671312) (lf 882796790993518630) (lf 1253401)) (node (lf 1107986675685277846) (lf 9298140877041540218896) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 8265069188806141919290) (lf 1810525) (lf 1810525)) (node (lf 17249018101) (lf 936849886690279480) (lf 17249018101) (lf 17249018101))) (node (node (lf 2214830105) (lf 837764099630121004) (lf 120952453562416) (lf 2214830105)) (node (lf 1663171) (lf 9150548914451132366872) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 90169081061412) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 990868890009862156) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597573) (lf 2105585) (lf 9002956940865608237068) (lf 1597573)) (node (lf 1351717) (lf 11677319203) (lf 945870276460675120) (lf 1351717)) (node (lf 14430036103) (lf 11677319196) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 882782499154460684) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3506487) (lf 909808493555843092) (lf 15944059559947)) (node (lf 59927477755949) (lf 1135020368882270286) (lf 1044956066809086012) (lf 59927477755949)) (node (lf 15101206735) (lf 8264961094718503436332) (lf 15101206735) (lf 15101206735)) (node (lf 16175194347) (lf 1062958370959122502) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 3309923) (lf 7231925407792333471780) (lf 12013756563)) (node (lf 33538661834789) (lf 8855220860888101011472) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 102266661453876) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187076642734132) (lf 91268592304166) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416393353) (lf 878297595049787416) (lf 7674737338654227218470) (lf 12416393353)) (node (lf 16711622809) (lf 94568200896536) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520916) (lf 119861129461846) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846315707) (lf 1062963870396416080) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 6567788569145960087572) (lf 4630683653)) (node (lf 819750800901554310) (lf 954870335466537012) (lf 936846584397135922) (lf 819750800901554310)) (node (lf 15637979273) (lf 1116992771199516700) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 990873288258060308) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3260741) (lf 8117459186528457113620) (lf 1171471)) (node (lf 26941189349415) (lf 1135030264486920288) (lf 9003002007648207601732) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 8855364991469339918380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 1044956066809110620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136283283) (lf 3482023) (lf 945846087204700196) (lf 117110136283283)) (node (lf 101716973740197) (lf 9297978747454954586128) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761433) (lf 8855446060660679245876) (lf 1761433) (lf 1761433)) (node (lf 8121147507) (lf 909820592344612906) (lf 8121147507) (lf 8121147507))) (node (node (lf 51131384602653) (lf 107213926793244) (lf 1062942977795948586) (lf 51131384602653)) (node (lf 33539064504349) (lf 6863008534118911098904) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695248) (lf 8265096221399022469198) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852675792889672658288700) (lf 7453151215494289850380) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 9002776801278559600660) (lf 9597689991)) (node (lf 10920940896786848202788) (lf 1135007172595253302) (lf 936849882932019256) (lf 10920940896786848202788)) (node (lf 981897982089117834) (lf 1117009263874179100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 909820589593149482) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3244369) (lf 9003001981259928535060) (lf 13892968591)) (node (lf 62125695688749) (lf 9150269686876188377104) (lf 8707854109065387671632) (lf 62125695688749)) (node (lf 51132995625029) (lf 9298276000423524368428) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 990868892963012620) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838659591) (lf 3375485) (lf 8560226089090658467876) (lf 5838659591)) (node (lf 1499191) (lf 8265069165716397735952) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 8265123229802647207990) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393833) (lf 127552476479536) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 188431) (lf 123156241842204) (lf 101159096746032) (lf 188431)) (node (lf 1507488) (lf 123155503644696) (lf 1507488) (lf 1507488)) (node (lf 106994141370981130044981282) (lf 9298140915524447191126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 7674593209172499939340) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1138699) (lf 3260715) (lf 7305712375291212873748) (lf 1138699)) (node (lf 8633913991695749628042) (lf 15033720928) (lf 990899676335603772) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 7822203208151649861676) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091565) (lf 120952453587004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114909770817677) (lf 3359067) (lf 7674611236765148987428) (lf 114909770817677)) (node (lf 102816485367955) (lf 94567664025616) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510330785989) (lf 136351119769646) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 1062930885047582740) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428900450345598996) (lf 774708755769425936) (lf 1098969576328527910) (lf 10330428900450345598996)) (node (lf 3825655861) (lf 9150666003643397701648) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605909) (lf 9298167921729048674362) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114361) (lf 114358336749628) (lf 16712114361) (lf 16712114361))) (node (node (lf 6509830169) (lf 13087637548) (lf 891820483057057840) (lf 6509830169)) (node (lf 1459212463387459588) (lf 8855446045267516456984) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852630117) (lf 108860778733638) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 801717703512834060) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 6567779561946705330196) (lf 1597575)) (node (lf 810742502000967812) (lf 927848737299611694) (lf 1098992666072973360) (lf 810742502000967812)) (node (lf 1630405) (lf 1135002771930857500) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 945832893937762316) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3440955) (lf 1044916484390223892) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 1135023667417153620) (lf 9002902928456405270596) (lf 59926403915789)) (node (lf 123709085573265) (lf 102266124582956) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943823) (lf 990902975072010314) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3178861) (lf 8560090981101837107236) (lf 1220629)) (node (lf 64324987412517) (lf 98965710602256) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134471) (lf 119858847760436) (lf 14430134471) (lf 14430134471)) (node (lf 139104664576181) (lf 882796795557085222) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6107144219) (lf 10939990040) (lf 9002956955159259398182) (lf 6107144219)) (node (lf 67624059232299) (lf 8855211858086892765208) (lf 67624059232299) (lf 67624059232299)) (node (lf 138553297944788) (lf 138552827412566) (lf 138553297944788) (lf 138553297944788)) (node (lf 9298289549712696230074) (lf 1098993766927073362) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11074084997) (lf 3293461) (lf 7748380189865518874644) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1135014320561684532) (lf 1098976173398392882) (lf 8486322024707295297670)) (node (lf 1908873) (lf 1116994970222805020) (lf 1908873) (lf 1908873)) (node (lf 7449976939) (lf 90166329212964) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239499) (lf 3211591) (lf 8117477200926966628372) (lf 3154239499)) (node (lf 91277957943850287122169870) (lf 684626310076760080) (lf 9002947965552190685254) (lf 91277957943850287122169870)) (node (lf 133605092925651) (lf 9150539918246993887276) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225344864161882050265136) (lf 1099008059235991647) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 3228021) (lf 1098968476816998436) (lf 810731505810817156)) (node (lf 134702322573477) (lf 8264979093723850162192) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745049) (lf 8264979114614571089974) (lf 1745049) (lf 1745049)) (node (lf 7986667575) (lf 1044928581165973546) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 100066497314844) (lf 990885382684377130) (lf 51131384569869)) (node (lf 68723570860061) (lf 8855256894083166552088) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 8265123242996786741326) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067245789) (lf 8559955859918876213260) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 882786895388868628) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 954870335869190202) (lf 7748515317645549535288) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1117010363385823260) (lf 1695823) (lf 1695823)) (node (lf 68726792478765) (lf 107758515421232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898509) (lf 3162451) (lf 6272640672762163413028) (lf 44531361898509)) (node (lf 3288702993) (lf 810727101253779472) (lf 8707908153360427843666) (lf 3288702993)) (node (lf 46734814781461) (lf 8855247898978539700270) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011597586640) (lf 738671711876317204) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12282175639) (lf 3506557) (lf 9003001990056021557284) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 9298113855443775946768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 9150666024534118629430) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 882803392626851890) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319063) (lf 136350381572124) (lf 936849882931986480) (lf 1319063)) (node (lf 17181376672) (lf 7896134288639582126104) (lf 17181376672) (lf 17181376672)) (node (lf 1892515) (lf 9298239996915272777818) (lf 1892515) (lf 1892515)) (node (lf 1007727) (lf 765688906493804556) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2885804043) (lf 3440943) (lf 8117369114535909539860) (lf 2885804043)) (node (lf 26941055131661) (lf 16107724912) (lf 990900775847247932) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 9150368781461153497132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554371817644) (lf 909834883244310596) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 936836693155217544) (lf 3277149) (lf 90163980402724) (lf 936836693155217544)) (node (lf 133603213631667) (lf 8043555114444149587984) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 8855392014166615818286) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 90169080676388) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 837759150552727568) (lf 9002812839971183280166) (lf 101715094462613)) (node (lf 8120639543) (lf 783709901133414424) (lf 8120639543) (lf 8120639543)) (node (lf 53332555767837) (lf 116562057658446) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712016057) (lf 134149546344508) (lf 16712016057) (lf 16712016057))) (node (node (lf 15100813465) (lf 1008900885470511148) (lf 990899676335603760) (lf 15100813465)) (node (lf 14295801989) (lf 9298239960631389061144) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 120955406614591) (lf 7852564517) (lf 7852564517)) (node (lf 8658067569) (lf 882782497342455820) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 90119) (lf 17249050873) (lf 1062926485121630220) (lf 90119)) (node (lf 319523) (lf 1116987276527599660) (lf 990900775847247920) (lf 319523)) (node (lf 12027664488512300269574) (lf 954857684640038940) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 134149546344543) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3227955) (lf 7674674278363839266836) (lf 13624254603)) (node (lf 33538124898317) (lf 954876383787122766) (lf 945870276460675132) (lf 33538124898317)) (node (lf 53331750412305) (lf 7600869300864496861228) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 1062957271447494724) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3440993) (lf 945846087204601892) (lf 5570453523)) (node (lf 8929043885775664726162) (lf 6641611572038928285712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 9150593962542034059310) (lf 14295802005) (lf 14295802005)) (node (lf 66528306045013) (lf 909817293809729572) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101715631349909) (lf 1080971122617221136) (lf 1062940778772791334) (lf 101715631349909)) (node (lf 8120639513) (lf 1008889885857382424) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861148) (lf 138552290541646) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615675) (lf 1044942874817134660) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3178765) (lf 7674584206371291693076) (lf 1597587)) (node (lf 1368103) (lf 1116999921649516590) (lf 1098999263142838320) (lf 1368103)) (node (lf 1630345) (lf 1080962874132037660) (lf 1630345) (lf 1630345)) (node (lf 8121032807) (lf 81370236190740) (lf 8121032807) (lf 8121032807))) (node (node (lf 95117487743109) (lf 3309885) (lf 7674728321559367811092) (lf 95117487743109)) (node (lf 130303739076749) (lf 1135024766928781398) (lf 8560226106682844512324) (lf 130303739076749)) (node (lf 1728595) (lf 119858310889516) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 1044949469739343952) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 3342701) (lf 8560118002699601379364) (lf 46731190542357)) (node (lf 31339638464533) (lf 9297969740255699828752) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255893) (lf 8265069185507607035956) (lf 15101255893) (lf 15101255893)) (node (lf 139104664330421) (lf 1044926382142717990) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12550627467) (lf 963877532842246168) (lf 93462515286058) (lf 12550627467)) (node (lf 138001260109995) (lf 7895990173451506008088) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 131956428636256) (lf 778327) (lf 778327)) (node (lf 70926889558125) (lf 1099005861554978920) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 7231889370199221420052) (lf 11074183301)) (node (lf 7046832167) (lf 963877534855512118) (lf 8560226096787239862322) (lf 7046832167)) (node (lf 12175328513094792527882) (lf 15033171996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 945846088077295652) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3195211) (lf 8560226080294565445652) (lf 9731956871)) (node (lf 131403384971407) (lf 6862873421732043227152) (lf 9002947967751213940810) (lf 131403384971407)) (node (lf 120410953375891) (lf 8265123224305089069100) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107217) (lf 76974941143052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087250813060) (lf 3408249) (lf 9002893903664964468772) (lf 954862087250813060)) (node (lf 134702322458773) (lf 116557896908816) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 117659958689846) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 9127297072) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736230924) (lf 1335324) (lf 97860561813552) (lf 85837127663781805736230924)) (node (lf 11658617006051033448476) (lf 8855274908481676066840) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9445746397716005126304) (lf 8043744303011894837332) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139104664527069) (lf 6789140486433576091660) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 990873288056373268) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 1116999922454822970) (lf 8560226100085774745656) (lf 102815948431499)) (node (lf 43435743043599) (lf 1117024657037197340) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144620) (lf 134148203995184) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 82209907429036952849072140) (lf 3424597) (lf 7453232293481722200100) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 1008885487810871312) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 102266258800686) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 828743704423890964) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 3441023) (lf 765703200144965670) (lf 14429642887)) (node (lf 135802102669479) (lf 8265123208911926280208) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 131953878499386) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130793) (lf 1098976174741028914) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237135) (lf 878297596391964716) (lf 108856349261872) (lf 1237135)) (node (lf 680003) (lf 9150539907251877609496) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 76974941528076) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 76969840869388) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138821) (lf 17249018097) (lf 8117504218126684389388) (lf 1138821)) (node (lf 1368227) (lf 878300895061114926) (lf 990902974870536240) (lf 1368227)) (node (lf 15503843527) (lf 1135001672419213340) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 76972189679628) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3359031) (lf 9002839851673342902292) (lf 13624369291)) (node (lf 26941055082509) (lf 1080977167783411747) (lf 1098992666072973372) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 9297969755648862617644) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449927727) (lf 945864779774967878) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 3539297) (lf 1098968476816900132) (lf 14161191059)) (node (lf 33538930286643) (lf 7600842263873569800208) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 7822239241346715402292) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389300) (lf 1062939681140604964) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 101715631349897) (lf 107212584484888) (lf 8117450189224807006246) (lf 101715631349897)) (node (lf 16711622839) (lf 6420241640352802766872) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 131955623329876) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 1098989368880562250) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483134469) (lf 3440913) (lf 8707601874500905631764) (lf 2483134469)) (node (lf 100617059360903) (lf 878304193998700596) (lf 828760191998033970) (lf 100617059360903)) (node (lf 14027366537) (lf 963870381587218460) (lf 14027366537) (lf 14027366537)) (node (lf 13282196226605860044900) (lf 909808494965243924) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 94567664820362) (lf 3178821) (lf 9002893894868871446548) (lf 94567664820362)) (node (lf 129753983303820) (lf 1080987068958376032) (lf 8560235113882099269700) (lf 129753983303820)) (node (lf 50033618214931) (lf 138550008840236) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695761) (lf 990907373118521426) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 891802890870947876) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 8264961079325340647440) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711950551) (lf 9298113875234985246772) (lf 16711950551) (lf 16711950551)) (node (lf 1135041812513849524) (lf 801734201287524394) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 15944730714125) (lf 1116999920173121560) (lf 945849385739485226) (lf 15944730714125)) (node (lf 137451504222362) (lf 98966247473176) (lf 137451504222362) (lf 137451504222362)) (node (lf 1827031) (lf 138554572243056) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 6567707499954620760076) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3391773) (lf 7748398204264028389396) (lf 1105927)) (node (lf 7046897701) (lf 1080963977066709046) (lf 9003001997752602951730) (lf 7046897701)) (node (lf 120410416439435) (lf 963883575726948380) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 1044926379995160614) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3490127) (lf 8560235087493820203028) (lf 13892706443)) (node (lf 130853629116558) (lf 7895891089861657165840) (lf 8707908148962381332554) (lf 130853629116558)) (node (lf 8929206032956583854226) (lf 9298167914032467279916) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347153) (lf 882782501905924108) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3691192343) (lf 3539321) (lf 8707773020082839044132) (lf 3691192343)) (node (lf 9002839869819446395028) (lf 131951059927056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 50033349713947) (lf 138550679928886) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 114358336749616) (lf 16577650871) (lf 16577650871))) (node (node (lf 221207) (lf 116561319460892) (lf 1044932977064558640) (lf 221207)) (node (lf 516155) (lf 116558433779736) (lf 516155) (lf 516155)) (node (lf 876647) (lf 9298276022413756923988) (lf 876647) (lf 876647)) (node (lf 1153060609606910172) (lf 8707601870102859120652) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 9731907717) (lf 3522857) (lf 6789203541226405904404) (lf 9731907717)) (node (lf 8633913991695816810658) (lf 14228676692) (lf 8707908139066776682552) (lf 8633913991695816810658)) (node (lf 114912858300615) (lf 6715398563727063498796) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091627) (lf 108858027065404) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059469) (lf 3424599) (lf 9002758795676143108132) (lf 114908697059469)) (node (lf 102816619602099) (lf 6641602564839673528336) (lf 102816619602099) (lf 102816619602099)) (node (lf 14295916741) (lf 117659421818926) (lf 14295916741) (lf 14295916741)) (node (lf 16443662515) (lf 945837294735736852) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 1597475) (lf 936839987327270950) (lf 31337759301653)) (node (lf 1107986675685179542) (lf 8855446040869469945872) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817045) (lf 8265123232001670463546) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283577) (lf 945857085945036856) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214830097) (lf 11543085091) (lf 127550328635440) (lf 2214830097)) (node (lf 1728707) (lf 8265123213309972791320) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9127583792) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 1044912086343614476) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138823) (lf 2105569) (lf 8707908114877520871436) (lf 1138823)) (node (lf 3557138469) (lf 11678277678) (lf 990906273405468720) (lf 3557138469)) (node (lf 127008023109831) (lf 954858784151683100) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 891789698409218060) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 3522871) (lf 936830091722719252) (lf 24740152582155)) (node (lf 59926672416781) (lf 963886881576763476) (lf 1098999263142838332) (lf 59926672416781)) (node (lf 16174948559) (lf 8855256905078282829868) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 1098987168514957382) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3342691) (lf 7305712384087305895972) (lf 14161240211)) (node (lf 33538661834773) (lf 9150368766067990708240) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 113261777895476) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 801732002264268838) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6789122479188201341064) (lf 878300893584719896) (lf 8560199068592405823526) (lf 6789122479188201341064)) (node (lf 1116994424628740248) (lf 7600833261072361553944) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123160135155924) (lf 123159664394326) (lf 123160135155924) (lf 123160135155924)) (node (lf 16846250203) (lf 990907375869984850) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 747678906030800916) (lf 4630814725)) (node (lf 1035927981531652258) (lf 963877534721294388) (lf 990889780730888242) (lf 1035927981531652258)) (node (lf 1908945) (lf 1135007169977434140) (lf 1908945) (lf 1908945)) (node (lf 16712081641) (lf 1044916484390510612) (lf 16712081641) (lf 16712081641))) (node (node (lf 1140973575) (lf 3293509) (lf 9002902902068126203924) (lf 1140973575)) (node (lf 61026049810447) (lf 1117024662070427760) (lf 8707908145663846449220) (lf 61026049810447)) (node (lf 102158438020455122562727954) (lf 9150512896649229615148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 1062970465587028060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 3506545) (lf 990882084149493796) (lf 99516071190661)) (node (lf 101716973740181) (lf 102264245534736) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843413) (lf 9298167918430513791028) (lf 1843413) (lf 1843413)) (node (lf 8121147479) (lf 936842190108885034) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 107214061027356) (lf 1098971775351783466) (lf 33537050976269)) (node (lf 68723570860085) (lf 100065759117336) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738600452128) (lf 8043744299713359953998) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792889672121417788) (lf 7674512144379207122956) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 801722100888240148) (lf 10134560903)) (node (lf 1333122668064800804) (lf 1135014320695902262) (lf 990893079265771576) (lf 1333122668064800804)) (node (lf 1053955576127045770) (lf 981902372551442460) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 936842187357421610) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842263877932630150) (lf 3260753) (lf 8707908119275567382548) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 9297843639466133225488) (lf 9003002014245277368400) (lf 3288719377)) (node (lf 64327672045651) (lf 98967723868206) (lf 64327672045651) (lf 64327672045651)) (node (lf 1085498367919587536) (lf 1044912088491556876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838921751) (lf 3391869) (lf 8707800041680603316260) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 8855364976076177129488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139091) (lf 8855446061760190873654) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 129751499767856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778263) (lf 123158389325852) (lf 882806686598234160) (lf 778263)) (node (lf 2097336) (lf 131951596797976) (lf 2097336) (lf 2097336)) (node (lf 1925351) (lf 9150666042126304673878) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 8117315066942334484492) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1006739467) (lf 3309867) (lf 7453286327881157722132) (lf 1006739467)) (node (lf 1417261) (lf 15033983072) (lf 1044942872669356092) (lf 1417261)) (node (lf 131405532717199) (lf 7895990184446622285868) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554573168874) (lf 129749620351036) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 720655664502898824) (lf 3391835) (lf 8707628904894762926116) (lf 720655664502898824)) (node (lf 133603213615283) (lf 7600833256674315042832) (lf 133603213615283) (lf 133603213615283)) (node (lf 134705007206611) (lf 138550143057966) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 1098959682066612244) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261038683667218452) (lf 878296495001272336) (lf 801731997163995174) (lf 1261038683667218452)) (node (lf 31339772813337) (lf 9298239956233342550032) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 9150666026733141884986) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018089) (lf 120955406614588) (lf 17249018089) (lf 17249018089))) (node (node (lf 6509830161) (lf 927848737165393964) (lf 909834881834975280) (lf 6509830161)) (node (lf 1459221259480481796) (lf 9150593950447406153752) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693637) (lf 111059801989194) (lf 7315693637) (lf 7315693637)) (node (lf 1153058960071049438) (lf 828739301277106188) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 6789140490831622602772) (lf 1204363)) (node (lf 98967590576290) (lf 954870335063883822) (lf 990907372917112880) (lf 98967590576290)) (node (lf 13356277897) (lf 12080021532) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 990868890211549196) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605194) (lf 3506491) (lf 1062930883168141332) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 981902379597906006) (lf 8117477227315245695044) (lf 59927477723149)) (node (lf 16175079633) (lf 9150422824656682041388) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 3195245) (lf 9002812838871671652388) (lf 15944596496403)) (node (lf 64324987412501) (lf 7822230214356251344912) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650899) (lf 123157382692916) (lf 16577650899) (lf 16577650899)) (node (lf 134706483601589) (lf 909818393321357350) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6107389979) (lf 13087473688) (lf 9003001991155533185062) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 9150359763266782461976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295956) (lf 123159932829786) (lf 138553499295956) (lf 138553499295956)) (node (lf 2072701) (lf 1044956068956667996) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 8117315071340380995604) (lf 13221568645)) (node (lf 3288653861) (lf 878304194132918326) (lf 8117450195821876772914) (lf 3288653861)) (node (lf 1044949476048404616) (lf 13825064988) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315742795) (lf 882795693293994020) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723147) (lf 3227975) (lf 8560199058696801173524) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 6346364587667236257808) (lf 8117513257211776352326) (lf 91277957943850287122137102)) (node (lf 133605361361107) (lf 9298113870836938735660) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991998988336) (lf 666609719791747084) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 954846693886673028) (lf 3277173) (lf 7674728330355460833316) (lf 954846693886673028)) (node (lf 134702322573461) (lf 8855274904083629555728) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040033) (lf 9150422830154240180278) (lf 2040033) (lf 2040033)) (node (lf 16712130803) (lf 1062942979675488298) (lf 16712130803) (lf 16712130803))) (node (node (lf 85835946946058649289785356) (lf 107214597963804) (lf 1044928579018129450) (lf 85835946946058649289785356)) (node (lf 33538661785629) (lf 9150404799263056248856) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305041) (lf 8855446074954330406990) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180253) (lf 9002677717688710758412) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 891794094777827348) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 963877535123947578) (lf 9002893914660080746552) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 1008926169741606940) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930661) (lf 108858027065392) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44532435656717) (lf 3195219) (lf 747687701318516772) (lf 44532435656717)) (node (lf 7583703085) (lf 819734300642738192) (lf 9003056058540317540434) (lf 7583703085)) (node (lf 64327135158293) (lf 100067235512366) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 747678911131074580) (lf 1990771) (lf 1990771))) (node (node (lf 14429659287) (lf 3539325) (lf 8707908128071660404772) (lf 14429659287)) (node (lf 101717107957927) (lf 8265105194513416765456) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 9298239977124063477814) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259417144) (lf 936846588155396146) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319055) (lf 136352529055772) (lf 1044936275599491120) (lf 1319055)) (node (lf 1597507) (lf 8265069170114444247064) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 9150666047623862812768) (lf 1990891) (lf 1990891)) (node (lf 1007711) (lf 7674611223571009454092) (lf 1007711) (lf 1007711)))) (node (node (node (lf 5033517067) (lf 3457327) (lf 8560090972305744085012) (lf 5033517067)) (node (lf 59926672416811) (lf 16643981347) (lf 1062958370958917692) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 9297942734051098345516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554573168812) (lf 936856481008582724) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1812111379) (lf 3293533) (lf 882795691481890852) (lf 1812111379)) (node (lf 133602945163411) (lf 8264916043329066860560) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832804037) (lf 8265105211006091182126) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867123) (lf 801730902752641060) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893333) (lf 13087408144) (lf 7674674288259443916838) (lf 10268893333)) (node (lf 66524279136281) (lf 810731499300290584) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 117661569302606) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 909834885995774020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319057) (lf 1008913530458210348) (lf 1044942872669356080) (lf 1319057)) (node (lf 116561454579844) (lf 9298275989428408090648) (lf 116561454579844) (lf 116561454579844)) (node (lf 6778560549) (lf 120955406639196) (lf 6778560549) (lf 6778560549)) (node (lf 8658067553) (lf 891789696731414540) (lf 8658067553) (lf 8658067553)))))))
set_option maxRecDepth 524288 in
private def p38135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4059544f841a1854059800d047551360cd81c2a88f137c95652af89ce137c95748f7835203140f448ed9006169ca2384a911ea23dc4b18959120623b42dc81c90a31512e401857d287251260f8890f038621564568854a88f067c3c484a90aa151160fc8196a8871e441d545bd8b4616f2a20c6970d2a17aaa1fc15d06d150f60f8857d0b46200c2dc87592877241c4a4c94b129150e62d181f10afa16e2a1bcf791dae06dc7795433a86650dc0dd81bd1d7d50de77881b71da950d630a8638a8673ba476681b91eed50c602c803b00e550be86a92b509ba4b6aa16c3e1006a04bc9ec83f8899b1be4266519d901219d43e55193a082467426e9192a857480c83684dd2441133608c84cca853312c2be8da8a84f0fb432a85eaa84b010c15380b29faf40fc7eb81b72309508e2ed801d0475508601e805900e5507e29a84c8a83b190403c85d504ba245c43cc8ab10f1506e78d8edf036e3b0aa0cc04b07fd505e08784cea82b005400e8072a8275024a055411807604fca07c01900e550360d383aea817016411d54098c3a18643fb540784c20eaa175c20b05d5501614a829f1f89500e1f7810f099950063c883aca6eb20249ba43d9901a0f629ffc3ef0999482e905921308be487294ed29d2542117c95553fd841e185411b53fb83f60f6298ec0b907a21a24402848b27021b0443dd31d10f54fe605c82bea7ef1e441d753f58caa024413953f38ff61c143da53f1a7e23f847ee827f200d3f86974827b1fc14fc67ed8fe705123fc297fc29325fd4fbe16593ed8d461a7c2f543f587c20fd29f5c20900f2097a438c28b10e13b2e7a280e11d954fa6023813ca7cf36846d785711b4d4f967948f57048e3e929f1c03107f54f86104807f04bd0fee2fb83fa90e317dc32083e1041201e4018825f10e20fea45bc901116d4f7e0258222a6734ce4097483d920220f2112c04304494f762808730a7b70f840dc934526d24f6645c883f915620fa9ebc04b01654c2e30f930aa7ab04ac0e153d38c2a4e4a9e8c81726e14f3e40687cea79b205c9e5c20307b54f2634483d305b602e415e492f92ae256449753c7819203e29e2c80d07b54f0e2d18805091616ea9e0c1ff07b54eb6106834727594efe1f085f707ed4ef62fa87ab0cd54eee4428836a7734e4c40387f6a76f080411047698ed21de43fb53b580fe09729d9c26304ca1162442c95111094ec665486611b554ebe1068341275b011c11153aba75617f42fc92baa75745142fa9146a75317d42fb92aaa74f0464268435b87a20d6a9d2c3eb00be035420c53a386be4c2a17fc02902c20bfc1b653a185424e7e02180b2a73b021c22a539b891612145a2539992c621ea9cbc905272b256442753938f1a1e2c2f55391980a4e3e2b98ca6a71b07fc110c0c901f502ce1068220815f02bc00780b28473083c11c538b810e115a985c20f26154e26408838f07b94e1e3b98638a70b0fac0ff80fb00be032c20c40fd83fe03f29c1c68905b21b029c0c68904520afa23ec5b101aa11f29bfc08708b14df63c984bf0acd242e486890aa6f707fc07d537980824c8401453778f12067c1cf53758d2a1fda9b9c5ad0f361fda9b8c20307b94dbe064936d83fe03da9b5c6e90bd61d0439653578baa4d5c3355369863e139c0808130a6cf1a6c36c53658a8e4d8e3cf859ca6c31e443fb48639242218a9afc17526bb23ac4b18840a6b7206c45753598baa4d5e48e895112214d563d484e50e254d4e102802f053a08629a8c6410516199a9a7c3f7269b19ac9a5c8b31243250c49053478f561c4a438d34710e1208e411893f0e254d263a7816906d92316462934792a222ba9a2c5fb006a139c1fd53438d961b143fb53418dee1e6c184533f89be040c098533d8bfa0ccc10c533b83e207642dc885712c6240a99cc865107724ac41d533782a21cdc99ac1790ebe4cce423890d12994cc62848140a65f1a6436c532d8d360b3a995c3d1029e1ce41ae93278ebe1dde44789631289051e3c785668283051c00881408ecf021405446dd8ece1ddc3fb466d87da4c9a334c66d0b9619a236bc6d70fd61b72994c63f0cd54c9e32a809108ad4c96850834321054c8e3cc83aaa643042c08481e8843b08341a0821c88fb1a9423e47d38b621a9424047d18fa21f9c3e952fd84260cfc97e531f8b6211f2461c90111854c4e9898870a63b258c49648bb92a2231240dc81b1175143e1f4850ea63725444385319917a231a471c82311c524663028408903b207448c48899046222245ec81d11794c5e3359315918a4c4e4a8891c8a1f143c1ff486b92a221aa988c88710e7250c439530f841a0892986c0eb106324240b3c9351061058e0b18167005105860b281610051056e2d680cb018e00a426085670aca194422b415982b60564014530b80ca08ea984c89912c62552983c26305994c169818fdb053a46d2981c291051e09e47f053019f8a443414590f0a5ff0a5c13e91c0a5fb04343778306a5f71fb43f583eb07da120297cc5ef0eae1c3297bc20f0bb20bf411e52f1a5e20c94190910ea5eb29cc2548a70a5e743f418e91c6a5e343ec19791e2a4a3494435a86af23dd49468f886b72531474697891d10d6e4942978c6b50d5e473a977c7ed25db017403081e8a5d701141ff52e9853e0a541448fdaa5cf0a2414a829b21e1) (ReplayFast.packedGroup 6 0xf3c2bf87ff03e2168c481890511324e5449583a1073e070c0e287b70f6a4cec03c86410dc60404333891d2636221442f825d05d61cec3478910a9c33f2c7ef82791fd5537e02080aaa9bb031c07d54db84c20b32a6cc7b710ab21544af54d7819603eaa6ac19f0aa5534e02c8238a9a352942dd54cf8c2a08e2a66c15102f1531e2fc829d26a6218c33554b983e2531a3ebd4b90d7d1b0e0d5879b0ad11af636187d70d79532e0f885baa993032416654c7a78653169cb81c4a9870324a5954c183360712a5fc087016152f63c78568a97700f411154b9a96a16f22a8c19d0f0a12a42a854b78d0e1b02a5ac90b126d52ce34d82cca9631a9416654af8d220afaa56c4e71dc520d607488350d8152ae47188b4a9531e142a854a78d0e1ae2a52c7b7294724ac48254a1a786527e41880e8a93b120c2dd549b916e216a43cc87910b952660238222a92f05440ba54959222240aa49c8251205524620c843ea90b026475f405780aa015c0f4530d89164c349e1493983b2245241ac835127151be34c847ea83f02a4a0ec01700e5504e2fd946ea80b1a6436953f9817603a29edc03d261d4f4e87f85fb221d4ed63ff93b38afe523a9c0c4db20b94dd67638f5705163cb29b4c9330d7d4d5634d82caa69f2284487533d82321be4184533b8f6a17d43db415b818a056a995c20928394c761f7941e9fc3168c99d496b87c24d3a4b4c20f290923b639b88ec92cf083ca09496585263f824b1c2e3263916e640185b892c317d49aa495985b24e024abc37f265523de2d688f692a71e349ba4951853650124a5c3d327f1250e10793d287f70f841fd493f806a4f6a49ac6432769246640a86d8921b0fb49d9490187c62462467c033267922b601a9368857b0f4c15e425f8412097a12ec20904b9112e1f2844a8b77168c2dd440587c610121aec3d106b908b6103822c857f0f4c15f444787ca111a1acc3d106b10d5e1e8835685830f4c16042bb87a60aea10cc20504310bb610582ec87ef0f841fb43f387c20fca25ac3e70969101e1f1840688130f8c204440b87c6102a258c3e7096112e61f384b889670f9c25945538b4a154a235c5a908d5215e4568856914322b44504897915a225a441c8ad110521be456886e909322b44244835915a20d20ecc90d03b1214e4868852915724344674833921a20ca423c90d108d068645581a0915322ac4544869915621a2415c8ab10552236455888c8017240400548ff920223fa46cc90111b124ce49a893290ff24d443f48e79296239a477c94b11dd24ae4ac89569137256444d491192c62442412c963104923d64b188f491d7258c47548cd92c6233244cc9631131223e4b1888e925324ac49f48fd925623f2452c92b114923ee4a188fa91ab250c46a48c992862322414c94310511a4e4a9869291a7254c469485f92a2217a40cc951103123764a888dc8fcb25ac3f2491792ca1f9248ac9690fc9244e4b387e4922325843f2469392521a4a2eac9130ba9217e48885d490bb245c2ea485b922a17520ecc85d03b1215e42f81d89097216c0ec482590ae07620d0c84b0341002e412800a90432084005481f903e002a40cc8190015213e0f885a30b7624144ac884f0336070c4ab87870f6a240c4b18899063e0e7a286c0490a1a0ffa1d1c3cf07450e7e1e7839e87430f3c1d045518b4a154228cc5a70a31146e2d3851a88db16a4236444587ca1112224c3e50891110e1f28442896f0f9c25b548f8b4616e22dac5a30b6916de2d185b6828f16b40a3540b841e502a975c3e925d550661f49418a84f0844a13541787de505a9fdc39127f54e8e30f93a2844b083411253c383ee4f0a9f0c64327c14f1e0ff93c6a73b0fb49ce53a78df24e9a9bfc3ed26fd4d161f09344a6a717e49a9534184264d029bbc3cf26ed4e2e1f6938aa6fb16b49be421d808e0872111c20d0445087e106821e890316c4240426d842209b2138c21104e109be108826ea8c30fb497545638b5a158a1ffc3e907fd116e1f6845a88ab0fb422a445387da114a23dc5b108f511e62d8847888ff16c423f44c987de132211dc20f047508de1078236847b083c11e4273842209ca181c21306050c1e109830689a30fbc26844cb87de132a11ac20f046914962d785248617084c185430584260c12184c213061109d6108827488330fac20c445787da115a22cc3ed08b1133e1f784ce8ad716b42b545678b5a159a2b2c5ad0ac915a62d685688b8f16ac2e3542387d651829fac21127e917a62f49422a7bf08349ef450f8092143aa46c03b281e04f2a45c69b0db54eee08082eb277604c2a44c175290f241c421c94b1085448e89184e72255521611a823b0c320b32a41c10f0289520616480d1019201ca42cc85903b151fe01a83f8a8fb04c49ec83f8a8f718e4a3cc5d90e5521b64a5886c91e32434478489192962242a3bc69b0da951d60fc80faa8e706dc76c5471846a0034111546f8e2251b61fc946b916e25028c9c101285940f681e9192a8d3140c0a0546783f60f6aa32c83d1281518e33785eaa8c3019430f8418a8bf084c3c8878b0615517606880cd0051516e9cb943887f30f841fc5459802a02caa2bc5db003a08e2a2ac15d06d93fb683391ed036e3fb28c6c4d30a8913361f784cca07b515481e84e72319515626f84db2071514e064932ca8a3)) (q (ReplayFast.packedGroup 6 0xf52a51d4a30f7152761c9881107b94bbe97795db2b7a0964049949d2a06312cac581f51ad255860cd83bd2ac153661de94d8a93b0534af692ef2bb607d40ff80c92b7a0214aef8259012656e4af7949d04e6175c32595f5078a57ccaf555f598ce57ce16f91e10712502c7ab549dabde56e40a692ef2bb607d42d981ff019256f4aef953107aa0e24ac68085293a319c16f95f1816219fc01c8f56a93b1ffc0428093078a332401c867f1ef533262f481ff07b608440648cc90332068c0e28029272a0164482949d271957be9778cacab73053497795db2b7236b2ab0d56129fd57b60ff837307a957ae6338d770afe53fc0cd9560abd357a4128824b22bd57a6886824f24514bbe0ff92ef07a955d67a28f71049a3c02977d5db03ea07fc06495df044e09641b983892bd255d40ff80c92bbe0b14a6d92eeabd307d40a795e7ab265752af2c84702f155d6aba8d39077a30aaaf1c9071212252449995e30ebd55d661587ff0afe523c481889929fe34e2977c1ff07b61fb43f3951d019256f4aef838906e6576c3ff81f5044e54c4af2800d007208ec9c685d70c2a120c2de8907112257546a581f50ffe16f44848933120e252442185b302da18b4977859f2aea166aaf2d5d72b794bbe3b0875f25de578e3f086b8a5df1eac3d49294999317a43f687e725de07a411d8cc92b91576eaf195da912f16f4aea8897121d578e0ff87f907b5576e0ff80c92bbe089caed95e187120f52178c16100520bc41b655df859e57763f583daabb703240ff83db0fd60b3caee930b2b622044a8e95311b62576c6c384851b5d57760ff83db102254c4aee55db83ea16f448388912bb5577624181f50b7a241c4488db12bb757546a755d9847600340585379810a08449bc55d7810a02c26adc9571ab553160f8819d0ae65314a4755cb86fe572aaeac37f029e1ce41ae55d3aba60a7414b910aaba73fbc1488fcca02f457c914828f202d4ec69d88da6aa8b13dc2b54cc9842209acaa283ac981f18b44ab4c09981233242b98c0e981315c42bf8c08a96f18b4a5b55d182d214925c6c5711719573e0fa8178ab9b1cdc3ad55cb829e56eaae4c5d704e5044e08b811303d1571e260859aab8b0544add5575aaea06ac0f4814902f155d69fa8273003e023447b95750ad5570e5ed857f170557063308bd6ab7f2e2c5ff83c5173d56f69b78439278d56ee40194f783ea53daadcc6611959548e66681ff0f3e0f14a8e8ddf0cc2548aadbc00d002e02c2a9cc0d30d3254e2adac7950f3217aaad9c4851b092d665ac8ddf16ea121c6e14b5996b2122c2448dc096b32dc42428b58ab631a9406a847eab5f43f47f38283234d55be0ab956eab5b0ceca8c55ab810a56a63258270a9ab1e24a6a55a796a236a42458dacab4b1bbc3965561aac20712a92c1ef091615f4a9255a3817607bc243950d106320c407355a182ae1cf40ec889506b553b60fb94ed01d1524e01c80a890a3168c0a894930b7906fe0cd83cf03de21440df80db2b3f567c425485190a2567e4218170aae71a94ab9559d88421202acdc1cf02e1566609281ed0385565e3c287b6ab2b0b6c35f559382f256464238894ab1f55840e1558d9b52562e2bf8c4aab130c249a086f90acd561e2bd81f52b0956060ab9580ab0b523cac1d4a30f6956062d383cf0e7a0b9c1ad957f912e1f92abec4d10a2153463ff94d0aaf70b3c1178396aaf35174167557787de0fb42b25575897605aaab9c0d5059d55c60ea80e8aadf1cf41ad556d88fa4fd4a58556b803204f2aafd55f02f155a6385812b21a9559e0ab873d127155960d281e8aac7079498f556190a6227aa6cc19b0f0e53640e2555f9086212aa52c18d02814da633082e109161ffc9e194a512121f749b4484f8afe213aaaec2e3293d556e1e78899104a0e7c0a482e506d955660f2856890ef20f443b54b181aa52c2aabc09d2aab20ac45c400b801621daaa9c81d1161554640b85c6aa9f1e6413483ae80af00ec02b8028aa9b103423c554ba946523aaa4c1e501f5551e33a86d8aa5707c4093952b287155160888028aa87031407c554183560eb2a9fc5df0e5954f60a6867eaa7702d4412482184ce2082a9cc41108fd54de1c693d0aa13202433a9366aa07542413083db03b6077ca81553583be0f6a444c8eb120616f2410c2fb0051053640a93c0829705340a582eb11122082a7ec19b29f954ce0d181e8a9fb0ef4a7e553183fe4f12a97c17929e353c4074552d8b7a54aea43817aaa531fa43f787ceaa4f20ac4935525aa0e4f0aa91c67f23e154863a387f688d71a44235551f8f2a0eb4379c6f30fed547640a83daaa371a4415e5519808e4c3aa8bc7eb059d54563298274aa271e641d7551184c2536c0f293f6aa1f07bca86868f877a1a3aa86c57f0ffe16eaa85c80d28cd542613087e70fd60ebc0f294daaa0f24240b382e32a0b02e40745503a9b654063f883aea9ff066ca7ec787074153ee325826e9fbf0a3c7ef54f9902a1b6aa7bc5bd29eb521c0bc54a5900a52949e154f385920b3c34f8272a9e3210c41754ef90d222e2a76c8310b794f269e494eba73220b2a74c16106dd11b6061846ca9cf15fc0e854b98f3615aa0e8c1f109160b8404c93c3297224240e8816701cd539605380a50051538e2b585690976167a39dc73d02ae146a347c7870336) (q (ReplayFast.packedGroup 6 0x17f419984df0dc2040c7c64dfd807e012c78884312cf63e9a430c5d90475154e3248456836710c401f802b001e59fc26f81b3009600fc7878f0d0aa61abc2158f088aa7363c21586d68367137c3708103066617f40d98fa526a6218443288dd125212dc4b087130a8e4d8c7cf41b38bfa0ccc26f86e1020606cc2a98fa11bfa3e36430886511ba24a425b93650e2537f610288cf051e3d5a3aac2710e23175c11c45538666081426f86e1020606e499f88371076237443284b7119e151c2a482831f1a3cfc234c65508b106ce2fe833309be1b8408183e726a64ce4b3a886110ce219425a84b7117620f449485a702a2151c99f89610e261c440d981af0f3e1e9c3d087570eaa05e42ce88411bfa23d448888250aa611a4b3b567f807e012cb3ecfa71e2259ee1268f58acf318fc3578666acef01ec31f8446aceb0ccc10288e511c62374434893b119e1c4c38886270cba1752b39c64105164faab38c35f047559be3c887caacdb0d7c1835339a6724d4aae8c74f2ba159ae01b8218a62f01ec31f9317088d59a613381a70751599e00f80b0accb52ac1fc56638aaa505ab30c2ed115a0ef4389565f922225143af565d820e1b9c25b5609ac122452b2dc00905d95966324867cacaf1dd439656558eea1cc2b29c92912452176176888d10b9594644288a2ac9f51b4389564d8bbe1ca2b25c59d0a6e166ab24c6410ccd591e00b80acac8b004400f80aaac870fe49a58666ac8315ac2cd563f8c8219ac1de93e0a68f137c3709346ac7b152422448f390ae23cc5cb55f1873657c298cd319088d218e3d78862ac77177c13a48c385620aa4325827490b7230c42d563990462302b1bc5d70cf958d600680b2ac67224442556318bae19dab17c7292c5b177c33b562b82a25734b14d33302e9589e16d958310f6252ab12c6492715588e3e38728ac431554264519389ce464ab0fc5df0e55587618283030bb2006411e561b810a09d2b0cc0790139585e45b83f6ac2b19540488274ac27190442f56118c86111ab07d3ff2c1b00441ff560b91c62302b04c5a901860762b03c64926fd218e2fc821910c64ca2b02c0170155580e15580b0ac03181420255ff8aaa4dfaafec07f0c861122afdc895108e05d2afcc6ed0e5157de08c86f9061557d63248676abe7248433255f18006001412f931105d957be09794650e2157b63588666abd71bbc182496b8bee25aaaefc39b0c824faaaedc51d280557663738107096957060878142ab7f00fc1ff55b98dc61c42acac6ed282d561602c8234ab071a24aca5551879e1e1c48846f78422083c16546f38dee1bcaa91c7870f6d4c1e014945d260d53fe38d93eca9b7077c98f446b818611aaa53c7e90fe61b52977c73702a2146a970c5710f0a1ffc0f8950d0786560a96ec1fb07a94b6639b8151100607d40ba88411086211c4758907129a146c2de875f0802120c311843ea59f06ac3cd85669bc71ffcac24d73818a031c014406d80da01a40144d7183361e1c1cf4d6d840655426adc74d06e134f639e8cc982ae0d7262fc3c504b653fa486c1ff01922434aee82cc978b15fc0e24b9782a21cdc28c490d83fe5274a9880c904b2577c113814d172e2434a8193cd07b60f543fc839107122f146ef8de118c235c45fa8c5f1aad2f166d48bc5188e35946a48bd518bf0ef4a7f95d5181f224444e4bc59ab62fe2486c90d172e0534a9893cd276124360a68b97121a4f346d3490d972e07fca4e80c92b7a577c108953119920a949e683db07aa1f9c3f683890bd24c2c5e2805928165764a7293790c2a24346d481130c5a4b7494c92e121ae4b3c2a481bb18bd2f16a9895bd172e3324a8193cd03fe0f6c3fc83d507220324aef8389054a5274113938d1ef62f1460783bd17f2356c6f14bc589062f1469e8d732baa18b424c88931ada24cca534c0f98662e1c6078c62999307fc664839107a933269e692ef172e07fca4e8cc9199a0b7ca918c62999356f40ff80850192577c0a68cc925de1ff4ac5838925b22e5c11395310cfe18b491482df12ae3252977c1ff07aa33245cb81ff293a0324aef82272a620e249e683db1bc61fe46adc62d1ab533265cb953119924f345fc4cc983fe57846648b97279a2e1a664cb9703fe527406495bd010a577c96c93cd17ee2e6c31682df078a47ba5cbc1ff2b160e44a4e92ef2a622e5c66494db17b619845ca54dbab7207c4ac5839103fe527497795bd04b2024ca9895032b86536c5ed556185ca1bf41a854dbaac22f0a664d5b903e2562c1c881ff293a4bbc0a682592b7a024ca988bfd0afe3324a819561178d3326ac5839103fe52740a692ef2a622ff4ae08b9c972f56e40f8958b07120e440ff949d25de053406495bd010a577c16280932a622e5c5fd8bfd100615fca6c8bc729b64b645ce83c5199200e4021867f2be23e94126913a972f56e40f881ff019256f4aef958b07124c2c2f48391293a4bbc2d9814d012654c440283db0fce1fb45cb95032b8656fc316943525c30a94970859b1f4a576610880c901e60164ad894e50cda044c0d2856aab7f2ffca6c8bc8972f07fc06495bd010a577cac5838926160e44a4e92ef029a54c496c867f172e18b4adf8b9f05be47c296cc6152bb12e5e91482df172e03cc7d24b97a5b256c42428b96ab73562c1c881ff293a4bbc5c1558b83fe) (ReplayFast.packedGroup 6 0x42b486990d8a1931adc35a90d6a18f432435890c6aecb4d6433257638ff61c143ad49398e72053c49c5761900607d42de5647801a591abafc2e315fd5d761718af8aeb70b641718aecaeb3053ca7b575786ca08eabaad7570d6a5d52babd15f0d6e455abaac6b122a94ede25093b6aea702fc49d575185c62afaba7c08505915d36a4485bcae9716f40949488a6bf0b8c581451ba6be146aba4c53f19955d1e990813cae8b079c07b574383fe0f72ba0c6a5094952563c49494ae7f049496c4cbf991232fc3828cbcae7b0b8c3168b02980f04a4603573b88e219b2b9cc2e315b12fce39c875e8147241c39c8bf2813f028c001809e996b121c65a5737a87616f2b9ac2e316091ae635c875f126325244985733921224cc35c57318fd60f5ab97c70b0e123352b96c1db03ca03dab95c0f329255ca6238938aae4f00d427386e328255c960a894f6ae471b8c08082ecae435c8414a82931f9d5c867e4829722755c7e31f896aae3b0cd41d656e582025b92b8dc1db07b55c3e0468270ad930b14137415b83ca056ab13c3e72d914c1e37b9306aa5b07d4a96485183ea2142abdc0d12af54cae145932a85ff179417f534786624d1a6fec7fb1bf9574e3449626a02f574c80b4bc583e22f12ac3c7ff2b0d55a62c09568909f0edc427568585ae5c3a4d2c1f1134920c60fb8830a8ff17fcb4244b58be251fa102c20509695c6601883f8a65317dc99456798bda59e2aefc2892bbd539e1e294e68aa315dc2a85471841a51c22dcc5a30b7125661e98958ae2f200c4ab57138bfe5c4ab84c28b2e115c5640a83dc9df71a6477d4d71877a35c2aedc4f32bb554360f8950ca7c70f849f14935841224d2467c205119d56ae15295aaab2b13f4aca5539892e54e29fdc80d27f55c4e01b83f6ae23076c0f280f8a32b18143039194ae1f0b444ba5019a1de406427390e4ae1b17fc2719684ae1755d412582511e195c2603c864104b95c1e2aa8458ae0b00ec0c58142ae07183c30887f6ae031bbc19c872c86b71ce41ad56ff810a020416656fd803e004407a80aaadf71fcc3f886fb2881017e02f81e8a1a7138427390d2a487490c18d83332491490e865831d20f142de921831d063642da921d0750666490ab7cd6f924a60ccc83f56f9863a0c6c86c56f78de60c222d8c5b1019607a24d3c20f07d6187c9c949a58ae6523a470c9a5134e17aa2c4c58911f62382b7acb8b02523152b79cd0701722dc2b78c69d0bd520c616d80b9091620c49e156ef8dde1ca2b76c08f0aba1162b42c0372d095bae0428272aacb066c1da880303e215cca478907120624144a48899272a1d849bb831f038516b62d695649e0f204478356e983e2070ab73c8032b995836b0684caadcb1b8c1754889900607d44448b96adc70ce418356e185c603a2b6fc6ef0e555b761a1821eadb723ac4a254c58686088a2a7c8032989026e2a4809b0a9d595e1a19656adb304340a256d7806a0fe4457888502020bacaea942c8cc722cc4908662adab0cf4a5d56d38bbe19f2b68c20904f60ad449a56cf810a09c2b66c35f06095b2e2818596a61b07dc9865613841217b4b0956c9820e1b9c42e5553aaa60fdab63c01f02795b161af8234ad8722e44159618abdb1904af656c1820e0bb2b5fc45f2d3155561fc955501415a7eb4f88b0ad7b117c48e88bb2ced5aee3cf8598ad7300eca078142ad6f1ce448856b58c9609cab59c4ff0b2d5ac624380bb29d95abe0868308ad5b01241ff56ab917622bc1fb56a98062028441588b907ed5a9e32586788d7f52d435f56a58be65a8e0178218ad431524b2e569f903a18bab4ec6ef021a0cfc184566b8bfe59aab4dc6ef2cad5a66029860d08115a5e0fa96959006523cb49d43b0ebd5a460a881f50ffe5a3ea44948ea66f0e1c99b568d8c7e238447188c9116a112400183faad17208c45a56899a3e307c2b98d1cad0f13bcadf568587f253bcb355683871a0f72b40c0910caa116a28bc6ef0611145628b851508ce119449c54658a021f2a060c48517ad02fe05f80c110312fce4a4875e97df51943894b85970a5a045f7857f17e55a062b9857917f1546e061951aacff4e9c288567bacea16ea6a3c7391a8d59d6a5a86c08fdb1fb40f083daac8704349f4563d821e132a9d3c3ef274d568632484528f731ffc3dc53658f3606ac1d753618c7e4cfe2fb96429e6b50eca474f0783f60e541ee4efb892e11fa6fec5a30af61c0c2dc8b8da8761d6a5c2cb85171a2e1a6f5c80926c100fe1fe803e90731854b38454f80f658f225ac29d119d06ce0d9831d063e3b720d9cee506663bfa04dc5d3096d00fe04d804b007e012476e84311de6093477140df865e0a6410c409b807e012c024802b001e040c0d98dfd0dc2137c79a8ded1bd64d94783807b2cea3c0c198933f106e20e446e8829096a12dc215854f1e123464050809b06a60d4413b828701ba037c1b982e51df65684325827305de3512b3ac04b007e3cd40db8f02a6cb137c37081030c9211642a384b711ca20fc781933f866206dc99f4f8d8f1e158a79ac4df0dc2040c01f802b040a0ccc2fe8f8d26ca4cfc41b883b107a23744328941096e233c389827705061e7c33e864b0c923cec2a48f34a6cb3e34022803f009250ca7c6c205007e3e329b1c64b0cf53e367c688cf051e4ce614c8f469f1b)))) (q (q (ReplayFast.packedGroup 6 0x605e1b987612fb62b6463c8803171e54ac63ad81718e960b63fd81f1302560ae1059626a7ab066c1da93d4b053521ca47582783ea37f2c12c57f2ef5608e020813cb043191433c581f841e084c1b5581d8c9e5b3ac0cd43b0eb9604e1e19812aef707b4a478907120a210c9ca977b02e9604e2bf87052fd76064a4757c992aa1ed2307c60f0c715f0e2c0958f9ae20ef40cd958eaf0f5df4bc357bd8c8a19eab78c6a12de15e1e3b086a92eb55d7e17b83acaebb1fec381875aaea30dcc9e8574b8afa049c2db973da90e05caa1ec169287a5742b9ac015004602c2a44c1290e125fe2a1ec6f906e14d7e25f85629997010409f4cc38fe21fac3e54cb584260fbc37c85ea932726444c985ea9417281c50585ea93ff27f44ff85ea980f0bcc1b64b018e7a055c3f887f311de22445804b9983ea049ca449438971b0bf41d6417b825218b4400870902f52dee6038b91173204ac5bd4b018a3255bc25382e50df51d863f593c10d361d84580854119952c063f581fb07ba0e441c683730d363c1c3528cb5160214f4bae4b0199a2200c6618b01191a2e3464b4cc399a20b8cb9e97c315e21c2439c943d2e712e360fb8b8c8ec34f34661475d8ec21f543ae4cc3998614ec661869b26be332a661c69b0d46330c31c87eb2b8b1df41eb497792ee25d42f5535f8d364d7c35281f5196a3344bfa89071292200c1c385292b8a0b8cb9e8afb19a71cdc3af4cc399a61a6c9af8ccb2eba07d43528cb52ea21a7c35187eb0fe65cd4299974b1402280c6618c0d0bd60544093857d0e2e604cbf5574b8d4a1a6c65a869f0d460b8c4bb8afb12ea17ac0a887172e955cd634d975d0d4a332c65a935f19a2200c1c3975f070e07d4bfa89071292200c3f887eb2e7a1d8437e87ca99a71a6c9af8ccb2eba1a9465a87eb2e6a14ccbc38cc319a60544be497feaf0f1a9434d8cb50fd60b8c57d81512f0e5d2e40281f50fd61fccbe5877f2f860dccba557878eea0f5ab9ac69b26be332cbae81f50d4a32d466888032fea241c4a483872e6a5d7ea958c0cae6b5cd4b9e9786aea31a6c34f867aab8b57146614cb5996a0b8cbde535faea22e72665d75f199533469af8cd0aebb5d7465d581b85ba0b4458b5819920e24144a4892b0eb61f6c9f9581785ae2be2bf9d7f315e960560448270b0270dcc3bf58119b621c24692580f8ad6078c292580d83ea053cbf5580b8f6a21540e158098e16348ac03c53b19d9552eaa59522b00b13b42b55803829e5ffac00c24d047e3c9abffc7ff29ed5ff6785824d1f3d43a68749155047e466249cc19b127143a6126824721d14e1621f852927094c0e2948ca49f9f4c0c7e757fb893e1b5abfcd6290eb55fde678848719d55f8e09297e2afeb200c2de57f3890e3282bf8c90711ce13a2bf7c01f0032035abf6cca90a5a3292bf5d4890b6d5fa60b4837092af08a44ab57e1afc22bd2bf3c5692fcb15ac276859eafc70f0c0e357e185ae31c2befc2dd05a22c1a63ccaff05ae31e23dcc1ed0ff615fcaa587b8971f2afc16b8b8eafbb2bbc16b8c6cafb72c0c16b8c7c95b32b64600c2d7180131fe58282d718fd528e401870529455e5e0389796afb31faca33575185be5d42bebc1570a31528e2bf950d0786528abead74f29e55f4e16e8b76afa35f4cbe88c26afa704940938d2cafa304a462957cfa0620a3c7df4c07af9e301c60157cf824a049c64457cd829e210c0bc57cb8fd61fcc1c9877eaf930dcc1eb57c78fd60e241eb57c5890e360aa24d4490b755f0e1718aeeaf830b745a74cb5996a2c02bdfcc0d05ba2ba2bdec48515ed5ed616f935eadf34e5ca4750b7adf242dcbda9160a487490c8ac9027063e4462bb7c62d2f5906ce0d9976eaf770b745ba57b9aa6219fabdbc05b08f55ed618f833322395ece0b681252de95ec63ff857b291d5ebe9ae8178af5b1214b99c1f52e655eae0a7837f2bca2fcabd4c2ef28013e4e7c9824d1e115e9e0f18370af4b053c1ad54c183e20ee4a6057a38ad2158c0d293fe912f200c44b49479256251a44bc1f5112d5e8640285bcaf3f20142da50b7adf240b2812d0b72049415682a827920611ae640086b8aeff5dfc420579d8b1e15a2bcdd32102d55e6639c837f0ebd5cce40297330b795e5e065849928e95e5620686a6af2704540f453358e72053c99a5791829e2014a7b578f890a572a936c7af0f5649b2205c60d08155e360d581a3099d5e2e4019768af1305a41b757878e061d82bc2c31b248d5e0e1738af2af031fc43f587cea64f4c9c69e577f911e0d720d9c21503663bdc18d8f66aefb1fac9e041c9829e05c20bdc761129a211c0bbc17b039205dabbdc1cf0385071e2bf950d272e071abbcc705024a4282b9cc2df2e715d6e58a975b16020b5c63d484f8ffe213abb8d423274a0b2269acd29164a121c69a50eb84a20914875514b80c208ea7b8cf71048e3c6288bc2451df13f3ebb88fcea04b452c812831f222d2c5616f8b14aeef455c14b8fcaaeeb019411c57739df2091c786575780c25d5a7e7d0f704fa3f3aba7c0cd2e9d5dc614b827f1f855dbe0d98f10aedb05440a78d52971b1ce43848b8d0b795dae39c8dfcaed31d6caf2d5e512992c5616e82d116294aa60fa8739029e200c2de8907108622444a4835b02ea0c7c3ad50c98d624aa2863d0c9218d5d9e173835aa1af) (q (ReplayFast.packedGroup 6 0x1fcc63d43598e720d629c0d38120c961dea5a86bcb0eb0d7443f82ba8faf20143eb46bf8d7e16da498c9310d7561ce391877eb0e30c2c1a8586f84c20aaaac6c71d27d94d3ea86934f29f9373eac694291b9d5f760d297dcb0db16ecad9d5b31b5961ae25f859eaf2b185cbca586989fe5062b9bc8032e6e5b9ac33c64d08e2114a1cfc7f50c9e09d4c1c808903d10d6e1ad81cf073d6196381857b1bc533be2938ceeb0c7084410682a8b0c3076c1ee585fa67a5742aadd55b120557960a895e52b994ece3fd93b2b0bb0e14bed4c1d983a53f2c2dc40d0a49224e05d80b919f121fe43f8892b0b300e40555857810a0aaa42ac3c310a961561e18d74b0a707741ed54d98cb25362c28c32d2195613e4a29762b09b0494c1e584b8c8a19dac24c7392ec55fd60fb97f4b08f1fc43f582a70f955e4ebc98028af771fc4bdd9440981b200c6065845ac8a608a67fc119099d102e1778cff0759014e029840a96bb1c143848b5cb087076c2e3584185560f6c04281db2fa560fe0098021015558160069604ad831b8cb60580f8fe21fccc0742c181860b02c1ec2e72b1d552e2bf954aaf271fd40889792b0730234bdf583783ea5e2ac0dd58d1b61604e924831522b15fae8999235063a4a3abefc10f027d2c461e78b1086af053c1ab577b824a5dea946c61708314a2e94686b125155f76bee856aadeb032c23d4be797ce5bd2beec5690982167abe9c7f1075a5efabe7c38530595f1e39b87391aa55efe3278274af672014bbd574583ba5d12918c317246148be92d9083063e48ba5f3d7b302562f9abddc71d233941060ee9040af6b0abcbc3c3ad04e9071e0f881c6ae9315e46cf41598fe21fd43f58158adf3193422b55878b361442aa4c083010207a249cc7eb28ce24e2a4ac64f04e1512e173956e82b3502411e413382b204cc01450db82ae28a282ac30906e134260ed954899ff078c1b64939aefa24e267ec7270f9933a6007827099c7007c09f4cdb8a0213b4b7d4af383ea0e145794c7986fe512a63ac1270b021ffcbbd4aed83ba2bb2637c7870776561a49cc76105a231d449c8ac105ba1d8260ed3092a4524e663a87611272606a603c12503da1fec382983a92734f3449c4b118b4652544d248558f0a15e40ce885492731d84168893895e71c1440197ea945315cc0ce8fe0927331d449c95310ec20b7458649398fd64f0449c83732e6124e663a87611452301c60e87610d0207b4bad8699162260dc5798b131a1233e46718ce90ff61e1c2d480bb07a224e2584c57f2df22f12579c80303da0b7458c8af316112c4667881ed1621307660e8c070ec130760f697c7183a342466d87fb0e0a0494b15852919fd3076be381ed0ec22c4640197df30260b7458c4a2998ea1d845148b11182e2b6c60e8c13183207dcbb54b11962231e4684944b19c528a663a87611452301e16e8ada945331bc63a87610fd61fcc0f68cfd1622049c82a983707120f74c0f81dd180e0db4a2082e514265f0c51450558e62050463a8761043e5f7c38490db20aa56acbe74b1185ba2c4267ecd0519fa31e640181f50afa31e4093943917320a4c48281cf272a0702a44c38529115ce639b81512c5358a43af544b8ff6512a86dc1410e6240c414890daad271984692544b83da049c381983aa5ff4bfc9f84c97898a574263ccb99039e31e263dc71d0df531d63f593c118e931e6093944a98eb1d8434d97c118df0b7c3b04c0dafea1cdcb494b9d8ada14425c7d7392f7d2beebda97ba95b30b7cbe9476195b2150c3b0814d173925de1148d3c8ec32b643b089770a7e31e24bbc761171e2b6460689770a7631d24bbc7eb07ae2b643b08c6f029e07d41b983932fba04a40ba8841111e23ac1b98b9d12ee179c2f28ad90ec21dd42998afb0e7a55bcc1c8518981b1d845ce89770d2e2b643f587f3071e609437786370efd2e7656c8543173a14ec56c4b9daf0e2e7465d983d0ec25e1c63d8ad90fd65d0c1b98393071e323464b82292e92053c09481f502ea2104421888f120e0d743ea8c0cb07b1d84bad47778eee2fca637cc6f05ae2bc2099c133032d5f664a4875c98ef07dc24385bc98e74d942cb4ad9afb22b62606d4391819279e05c8c7293cb17642ef86a692ef1a5434b89770ec2279c4f24afb95f60b5c63b4855838621549f94ad9a79a2b62c1dc14f0e725fe24f2c6970d2a1d844bb89e5288160e625382e52df560d62c8937caca359441e558338fe21fac3e6554185ee5502c18d39f016600f407e582586da0dac0b28238b02f0eacb87d70f07592b66bbe8ad8afb71ffc0929824a083079c07d4c7f82a2567a57bd031047e4102579c57f2f9a241ca474aed83ce03e256cc76115b25f6a0dfc3b5037d2b663b08c790fd60f5cc0b8761306a60c456c81f506e6168c3b0975b2fba1a641c4983718fe2bb45788af315ee60f41e9814f0336030c4254c7f8ec25d6c0fa8803307631fcc199838b06f1facb8d9836b07b5f34578583b900607d42bf9839a91e241c16b97cd18dd279e16b89e693cb0b5c4f258378d2a1fc41d683af04260bdc1388023288160d63b08b8eb0631d8456c81f506e6200cc0b981330620dcc3b0975b024a07d4c19948f120e210c0bb58338fe21fac2b687cd0e3627d44f89440b0631d8463f58178fd6605c1eb580b8b02602ac17c4210a49) (ReplayFast.packedGroup 6 0x36e2c9bc5a70b4614dc6cb5935916a0fcac99c4271bf564c675e934507e6136cc9853058b52169498259319c3a3824aed8e16b22713842c1541789f2505ab31c4f92cc5160e2d285a30b0552ae26d83f9295658062d285a70dc212c27e7cfcf1cd93aee04380289ccf16942d384db0dc2399c1fd45838f52160a74bc4e109ce3a447168e898316627a733d4ab096138960408087263d10d62d485a50c7e110a20fce071c4a3a2420f84351d75107e73388d1103638947448ebd083e3a5a75ec5a90b4e5802733ce67087a3aea733c5a30b523af2712ce251c7600d473383f70be2644a733c5a90b4622c4469848d1cce644e75d843d1c0d4c1603d84449d7b1234733c6b71ccd38967128e890866381a72cc10f0051393628396ac9c4b399c7128e4d0b52168cb898e591162234c171848e9cb316a42d199129c4b64c471280471cce02cc2d485a304ee0a841538e591d7a190435a85f70cce4c142465931808e399c07080310b52168c24788db11a620ac45893bf1d7a02cc13b82a32c323962175c6e705d564be40683d6b25b0a8cad4592b900a16ea235c0c308d564a624584891a4d21e61048878b24f585498f59258b1e35b25f9c22917e60954437894eb24719c42f559218916572a99bc1f3266d11a60488468b22b204c34c85c703be11fa976d2ed0479445688a8333063a41ca88ad023063e445254ec69b265a64541654a9b8de60c1251aca35153a2aec3848a3c946b602454d870514690346068823ab23f005c066823b265960263819808b23b1bd437887f6b2371d1c3fb86f50a4964666c98d190e0a3642c8bc5530cda03341665915819a09cac89d713321a1232c88c6150475643e0f681ef15914c263fd878729fa4c243da590d91aa22ca375c6eb0dd21fdac85c7850aea1ec2a57c0c3295d6426348822912954d76093817526ba146239fc7410e7e17aac83c6730bd5518e40794630e7e1c5c3bf590589361a6440986dab2072044ba146358c6a4e4ac39c80d072661cac7dc80531f5640620695b0b1ff18b440080b9270621ec4ac58fd9002122cc7d89071212252449987590fc21b02c7dc1f7091616f2c66c22906b9632e2fd88ad0dc62fba8c0d8cb319a093c12490de8c37186c3fb49478dee00a4a2e8059059d22ae11f824b230111ae348846b11560afa3d9c9470f65065e0ae8196b1f31bb426458f7a3f2485c2719062b1eb1a2448852dfa5be4ae2c79d8bd23fa489c2739066b1e3138c8fd58ef8bae19e2c65d1df319643eac76c5750e0650bac75d1fd243e137483358e98fe21f9c36a58e78c664e4ac72c78f1695638eb0d82aab1c3024c15758df8fe21f9c36c58dd8c624e4ac6dc56d0b7122ae4558880b1b3203c36d58d78bae191c3b48638acf720140f8967ab1ab06e40de905aa9df0faca7758d3858a626a9a3c4e728fd4666122825123313f3e2fa934691db15bc47642859f9e0a12a06c2672819629e2ff98a6aeef1964bbb58d1867a5b7ab21c33b2c855e763c7979caf4b0dfcbd2543d8e9e50f2aa0c79b2a8111b6348846cad93193cb6457898e9e5e22bbac61f2ee95ca632697288a2b16a428a58cf85c64fe242ec20b10b958fe144963e8297053c0a5587fb0fe5e82c66d1730482442ac65c24322d153be30b85ea9f8f47848eb8fe521f617dc7e394ef26a53f1e1fb971300623f1ac64d34b07e54c16469891ea60310f436b4285a6020a1498282831fe1631e6508ca9090a32aac62c64d08a562ee87498ba830306040f458c3975208a45de58c1a20a51fc8fc58bfa7322562c4dc05927a551b62c188fb91f622caa15cc2d0452305a805c4df201543767e0828721b94b7e96f84dd21b140a6814915ba2b640c2814c4db09ce40a238ac5fb006a139ca368714a703626c9c0942a9fa73fbc1218fd2b17b62f483684e120b962f627284e3240562ee8829219048645ba35cc7390c5a1ae2c4cc619046d21e6321887912691afe40286beaee75dccc4c58b989ea5062c5bd5d10a8962d627783fe850b4c041429304b1673e9478782431e5162b6c568f0aac2301fcb08566ba9de59aa7e8c29905023f42c58c2811d8962be7928f0b04863e7ac56cf111e0a3b0476e893f1dfd32ee0ff83d8996332ec65c8485196160066c78d8d090a35f2bb9d8012ee545862fd9160a10b421484784db211162aeb3594ef2e2562a61a9835f06a1629e2fb85f122bd62962f985f90bfe4ada9e9c619047149a627997dea4bf4f4c2fe85ff2405497692e84e709ba49a292ed25f09be49727c1c6e10dc63d82777cf831dd63bbc26d8ef69f073e0c27384dd1f393e0e7c584df1f05456e26e915ab1471abc7ab58a18a4a1512c4fc04109f25f7ac4ccf5531323bf2c4ecf55049e3bf2c4dd42b09be139c8fd56678022599ac4cc2431e29625e3708712b12b3de478182431e35624e4628446b1233d5c77e82851e59623e3f887eb0f96623638e9440b1171a749bf96f4b1130b14a4a579384265e4ac43c019099d621601a84e7282533fe37c8cfeb10300cc77557778bee4eaa808d777052240441479776a5cf441414e8feaa36b620497391b505024432c41d1a7051647c2974c28725d246d2c40d1a723e20a1487e587f900a59d26c5c5731b1561f609381ed30770dfcc1d587b802600840585879a19a136c85556e9833a15ccb744c7b8fe2))) (q (ReplayFast.packedGroup 6 0x14d42998bd51b52372e1c397688927179c394444587da124a20fc6370db506960d2802880af16a42d285a70b46120c02b841f088a37446de8dcb0a3a38f623c847b1c731faca9a4dcb8906015c20f85a90b4a168c2228dbd0b4e3744ca8879788f211ec3f981e70a49111602b844509061e5c71c8dcb08f211ec3f881e50ad538e63cb8057090638e423c879707de107c2d18df7098a29d4b784e39888a372a6fbc5a70b46365a6eac78f0ad5374e09397c298af11e423d87f12ab12fa62b185650fe2558a460c1ab29711e5e2d485a31b02107e29f852d088a107c2d285a70a821e5c6e98e3d17d21c0c6ea880b18ae049c460837326e11e5e29b852d00ae107c2d384830f2e1e4e40587928f2f366c6ce87031b111e4e2c798432f39161e3c987970bd5015e71c852d1c72161c222841f0b46015c75a8e411d0a13846fb4e418b0e111402b8eb5083e168c7208eb109de36341ff84e5009238da720c5a30b0e111402b8eb51c72107c26b8df680af10c471c85a30b0e107c72080571ca137de2948d8c80af16a42d18d810b4a367c2278a751c72161c1f6841f0b42120c28e84c70ac212ec2628d8d2de237dc270847f1c6a077c02b8dfe9ca314a46c684db09c23aba720c41f0b0e3a0c2d185a51b3e39b43d68dab0f1e20343e64e398b4e168c6cb84830b0e35b26fbc4e709ca3a0a460c7e3039a075c3ec96288b93032c23f4587883e11142c385551bee10f46fd841f088a161c2aa8dcb1bee10f42188df50b922304471960109b637ca2e4c5a90b4e101420385c9000252ac6f94df79b9616a42d38e931d6238042198e850bf6136ca5596010002582c2034dcb884e109470048d78bf652aa2c3c5870b4a169c6ca458791ae161a6a8c7f308ea149246bc52d0a52107c22288d70aaa338c26d8eb1087a37ea67dd5310155338e2d18d8c92af004c012813e91b3003c67148d7883e11142aa88d711b214342188eb109be38da46cc4451d0a10f46f948d78aaa14b429485330b52168c6da84450fb2120c6e58535081a2f94ae895b11aa2255c67d45878a5a16942d18d9e891f20243e5448d8a3a13b42aa97070bbe1322222c48f091a107c2228df73295123620f84451bee1abc2d485a3091a394c73d448d888a1abcca688d9083e16a42d285a31c72123446888d7103623f475e8e911d161ea4a3085871c2e06f47374e39888a1abc20f85a90b46134c2778e3911a2123246cc41f088a37dc2f78e5f1cf613fc728941911b2390272fc4450d5e16a42d18e539d7a22fc46a848c9ca356fc9758de69c8f011404380aa9bef1abc2f7993f329a2344469881b11623af49a283f3277e138426d802b00623a246fb83f309b6391cc99808707da0fcc27093450a3a3944c9e8e351bfe0834087805b005139462d285a70aaa3652723c4db1d1e3a5c6fa4e3d8b4a169c2d1993b1b8d111624784449c73206c46e8ebd2c023a3a705c6470c92158a249c6490bd5123e24784d32b7e50646f6848f09a656fc1268dee891f169c2d1848f07fe14dc2948d96891f0ff42494445883e17bc2d285a71ca611147058031297e52ac1fb8ea11d6622bc247881b1d6e3af42aa8e950a3a3652705ce53088a107c70584db2c02237c70188bd1d7a109c74a4e0b9c463acc2478eb709da124c2738e39313e062c70144938b466514c9b448f8bde15b4270994107e51116247841f088a124c32485a90b46394401b80311c160a9c70786b7091a234440d8ebd1d11382e2f785a90b4638f470586b7091a234c45883f3327a136caff8e469ca3107c2f785a90b460fdc45788b11036234c75e848d0d6e397c2138dee888b17bc2d485a32a9a0a9c152844507ee22bc45888bb11a6654c24686b71ca111162d485a50b46000c01b84451c7a231c35b88d3091955362f794bf0b521694aa683f7000611144638e892b5b22f475e554d8b52168c45888d3091a1adc70754bf80625aac98244938bde52fc70c8031092664341fb54bf84ee0a9ca5f8e431ce21384197947e8927124c73054bf84ee17bc04982a71c8639c401b832f295651fc2738df69d3756b4717448f883e16a42d385a309065fb474d848f091a0364354867b2f7a18ec2ef8649015e52fc04c8c3f2a9a310aa5fc5ef0b52169470c8443118e22ec45e88af32613a6e2f785a90b4a2344469881b117622c475e83f7268a0fcc01580030062138426d84451bee52fc744ce17084e379a6fbce191d3a3a6c6fb8e891c5d394e7438e531c2a652c73d8ebd117e235472e84938b52168c35b80e10925394e72982a73285394eca3867b0cfa202435486230b52168c24180af01b2124c46888bb291656ac72999531cfa52fccaac0391be5654e2d485a500fe190c22559478b5216942d1863b0c92192c73e8e5300fe112c46388d3015e0364ca359518b5216942d385a31ba210346de594f8bae19eaca6c5a90b4610d4246891f91a6231a48dc019027d236e086814291b316a42d186af053a123446d88d311b221a448f891b26a6199c33485cf0e0a18baca3d94709255fb62d385a32fd9652e2138df2b2934c5c3859352b28f1adc72e59458a5a3632ca1ce3f049a3972ca0c8af1162206c4698ebd327e3adc7598e9509c21474c9b593f8b52168c357848cb27b5c4c1f984e11c9164de2d399371b1164ee29b8dd0b27316a42d385a30a6e) (q (ReplayFast.packedGroup 6 0x273c2bd89d6b377098415759b982561c2cc0559b7877a548acdac3e907d610fc2a194aab3671a941f583ed01aa1202cd8c69908f166be1f583ef029e0544cd747d381aa1f4acd7ca452ba22a5abe4c38f07ad4e261c7874506da07749c446318bb218c492555cd833607c440189a5120e240c482894911324e549bb81c306220c7cae645518f0a15443fd870311ea5f22cd6c6f5099166ae1c4990cb3534c2cab959a78b02311acd2d9a5065e650acd2d9a520620c6480e59a5862e0cc488f59a38fee157ca1f59a18f8a1efc3fb599f877a3072cbfd13929a3091c871543fb23a133a920c38d287d43aec1094baa1c331c416c8caa9fb315fc0f894d0915722ac87590e09f833f0411f997e9f833f641268fc0a22b4454920599d8c8a191c3fb599b829e0dfcae75999aa6254f2cbbd97d07b554ce34d997699a30b0ca9996b495f72bec66859978fd20f72ccad3ed0bd6192c1665993afa22e240958bb2b323191432594c8b31f1ffc2bf8c1cb31b474492358a7aae65be4c53598b83be1fac16658a78cda0b2ac52c0ab056111460678450a28b6294c5391450bda450a38bc7170bd566260ef82cca193662435b90c8b3134a9c35a92b6a517122c4275251a4a24a2acc3c7e7075d66163a1874f072d59be406966eb30709c413686530759555e01883f6a3430d0ca5d515f8062555a876d15f048e0934876515fa2be08fc8d05981b19219a2cb8c5550b3560861c892dcab8f571c2cf5197afba166a8c8c2cf265a60828a6c64b32e1447618b911ca1cb4534872824722854536126823f2321439e873824d047e465a873d14d048e439acafc5df32bd65fe1238fccb2fb077c167597b806a0fdacbcc03d00e5449e06580c508ad438645590e1048e449acbbc8090db522ae12688aaa2ff091c8bf5857b0ae0ac2cbac2b32ee903fe0d880ff026165ce3f487f30db5596e1cd965b04bd65c6b5a826f01120b3a228c451263d59aeb8982df2cd565beb7f8946904f00c403c809d104e20ac98d88b904ba172c1fb596d806a138ca3e596b890e2f82a45c815291565a624398baaf5f0544bd792eea5d31a649464ff181920b3a497c64b054a5baa35dc92f0d7525969f8896525d125464a8828d2e4125464a8910d05323fc2cb3c7610da95fa63a797e8b2cb474c18d906ca48349048a359638aaa33facb0c4990b91065e0fd8196b2bf09949f7595d86860cf49a4594b89ee652a388c45932b21c42cadc6510ab61162cacc46929621152cabc08b08e61152ca9c55d0b2d654611d93fd00ba0b32ca6c54708d1652e37699478aaa133aca2c31d065e0ccc8385943b2860c6c196923cb287428418a9080ac67053cb1997a4838b066c1de81c4b0bf617c9a459418bbe1cbac9fc4e12e3154862aa95948b5f16bca90593da65a64ee0ef951c978b53f40cd934f113e120c42980f901262f12c70c2590cb26382af7c6f306154716269814131e5396637081032bdd037e2fe80de839746948e2839b23a903ae01d8e5881cb03940e580eab26f0f440a78856b2672f54060c0c1179964c6408839307ad64660578ec6a1b7200c86d590d902a0f5ac6ac4872a195d7e3ca975eb1271e449e7495ba7e65f644ad5877863e443ac27d8ef0c71610e40893c0b02320441ed57edb1324ff436d57c3891661dc9e1579d876e0d6abcdc2e3045202e4344894b29d603a2bc4c3892f1109061208f448feb1fc43fa87eb2e064e1ab3ac2db0d12497640298fb091659d2842d25d21095da62eb85df06126092ba8c381070e348ab55d91930126042b14ccff2ba1267e4cf899d00510bae08382eaac17192422c5563af3607a2aacc4930695490610a911524820c6c85752e58bee17c42fd92e4a2c317c48b0554d8cee52e62eb86389b97117c6e554ab8bb618e2a30c5dd0c714dc62f18676a497510436a4ebb805a06dc0504eaf8c8219aa744d8d51f5a06ec7f34e839882364c2bf8d8c9cf7011c0594e5f854602ca720c20900f220626e5d8932e252b1e5628ac705ce2b0a6ddc10309be36ce37084b69b37366c84084db20f5366e27384dd24950d6e1bc82e70e721e1c1ad984e9aa3205436a435b911e22641ad4c4f8afe07c46f14bdd83ba0f7238cc12903ea05d22c6c7190bd511de35187f68353510436d40578b52015c23b85a51cf6169c2968db680af015c2418d6d1cf5015e73d847700ae1bf43f185a9039a075c3ec85a70b1a14b429f8541189e36cc5ee8e891b7506960d481a497d300e475d447788ee169c2d18be91b2e015c3b68da90fc607340eb87d91b952fa640b84768b4354c42cf44779d06366c02b84770a02338a23bc5a51d06168c23b8e411b3614a46e444779c82120c23b8be90a3a315a23bce410b42079423b8e5f0fde147c2b345a19c82120c2d087f1081a11fa2d0ce831b36168c6c68e410b42120c25d856703c635443fb852308fd3a5e2c385eb089a15a2749c3870eb53a0e2968e41b26e366e7208e831cf6150473d8d9b1c82015c37e87e3039a075c3ec85a717a23a2609397512ff13a161c493d09d07169c6214e7b9c8237da737d3fb0a8939b60d5879b0759366e2d38d9b0b4639046cb4d9b9c82169c29f8d9a9cbf079c2d084830fee1034292855f08f1394e48e96489ca30dcc1ee4dcb8a6a1bf46e58bd49c83015c37e87e3039a075c3ec85a30a5a) (ReplayFast.packedGroup 6 0x544c789cd137e26ec0fd838d2e2a088c4ed84890386540c184815c8387276c4f1856d0bc226d433c83c1042e19849b491570b7e275a0dfc0dd101a263c4df81fb2d0503760b680dd282a277c0df838f137d06fe00a822302da009c4dd813d07023b9c780832d1ed103764bf81f30ada0fac1f789bf2ba226ec4e8838502a205e442189070b724f344eb40db86ee25fc2b699b30bca009c00a83eb07de07bc0f085e92a060ba40b680db01ba0c2409e81bf0d1a290c5158a3f0b5202ec1db8125079e066c3c381c3109a214c412895d029205449f98a4714a61d0c292468d8bca009c184816d33660fac1f795d1271250543958015044605b4013813d0bca0c240f781b3146628bc51b8d230b5202ec1e7819b02a20e1caaf41bf82da179400a8a3d14ae4e24a0a822311290376a8199b307d60fbc9e680dd152a29ac52b8ab501760f3c0cd95d13356121c5538ab9100a214206ec16d336603741de81bf148666aca0a8a9105c63d1a0dfc0dd03360f3c9e681ef0b5202ec0df8a4d33c266ac4128aaf105a1224b7041bf877a1e1c0f784871fb254349a78659120a09649ca82af0126071206ed3cd2a0607bccd98a5b147e298c05d99ab090e2994aae950c81b70ba42f4950312fe07bc2b699b3003a176c1f683ef06aa0f440a781bf279a1a3406d8a5b14c616a405d84872a1a240c4128199033a29842b587e70fe20f6c11d997c81b7053c1e881ef0ada66cc0cd83bd11422a343ff8fe11612036c06e91eb08723d1a450c3bd0336053c1e8835503de00742ed85a9017664dc41281d912be213444f81c529fa024c12c82af0cb208eca9193550ffa1ffc557468d83de2a545358ab50b5202ec0cd8487326e243c9e1976115722aec1adc393321906fe01385e506aa0c2c0b6835b152a29ac2d481be86b729640f7856d309a28c2174c5e92a0625fccd982e901762a5452d89a130423c1c3468a332f3a2a4a174d9b306b617a4a81897f03de15b4174868d136226644cd8787077a066ca0a88a1279a66ac1c483d7135626b43f4955b278522862f28027002a0c2409e899704464e2444ac72b03651a362f2802730420c24520815d83f60e340ae999706d90ba6cd9835b2a060fb41f782e9033206740cd8a61133615ac3f3946686b7168c2d385a9151a26842988a8885d3540c0f799b31142243c4a789ff30423c1c17481570d1a27dc78393cd077a22541ad8a3331aa28e244acab131aa2a4a174c94f07a220940ec884d112a227c174868d94d628bc533837930910ba61748a3d15760de4bb342e992be0f44cd982b307be1e1c1de81c529fa35c417382e91466348c3fd8739336e4cec3f2868d265527fe4d089b1279a63544d548a187a20d54a8181ef0bca00742f085db07d60fbc45088570292055c11d89f713fe266c47094fd0a4a09643f982ca93ff60847838535146e297cbce8aa493ef26c429a8aa68bd327d40118015015225fccd98099279a17a44fb8ab48bd302640118015015217a454a89f7878a0b747f345e981320b74ad18a8485c326a4460899a83c30ddc4bf8023002a4f34c5280a903c264bc2f4809913ee50544ff8aaf05c23b1a4fbc38d27f627da4ffc97f03c24f34c9785e928b200742ed941513fe0e4c1c494ab04765dca4ffd9b303c2673ca2c809903de15b400e85db13ee0e3ca5599d30b762414484939502ce53044ff99c12ce25dca4ffc1ef14ca633c52d49f7901a1794013801d0046176c183823b338254d4a7945e992fe4f340f099b30bb617842f289ff140607bc2b682e3339e27dc50180bb29410786c86880d07b61a6c0ef81e1338e4cb43fb83670bd162964068023002a64bc1ed81df33ba19d499685e90712088cc5259ddb3ba0ddacf0c3eb07de053c0a899df949a574455059ddaa16540c9e6897f0ada66cc0f78027003a008c00a83eb07de29f45368a7714b2267c40284850b5202ec9e183cf033621444878a71326e676eae88a40b3b3245439c873712f657444c145b5900616d21bbc37712fd675e2f4953526595f2640897c8b3ab0dccc9759d3b3a62ac44028ab6b3a720044018aaeb3a35e744cc576f8d0e5dbac59d8b3315e1ebcc4a43778046005405583769da33b4455a4c07947e266c5338a2f180e29aace7c48709162a42ce6c9bf2ba22742ce5c7e707b5663e1de998e9da315cc55645499daa3b4c2a48ed0b1633b34c588ec0b39320043169336b38f008c2f087f10f2209cc16659bf87da0fbc7c6437786ee1964cd985e114da272ccdf867d150a540c9e68a5914ee1e1c1de84871fb166fe4e581ef06ee009c00a880d337e28c49fd9415286604fc39387cd0f222964ce389f505ba02641dc8fe6b38f66cc53686590cea4f3453e8a7705c6122434387d6b37f272c0138015061a542ca0a813d28650dde4e5837714fa0b8ccdf945913ea2544ce259bfb36629b44e5837714fa1224a8199c914b22a14cdf93cd14ed66fe2d9857f337d0dde4b783df0d524f3440a936714ee120cce382772a062964ce483771509672600a992f0fa2531415859c7a8b227d44a882dd338b02647f3593bb27652cace1c487269d0ddea86884f0d1d06fe51e82e713c6009c00a89b1027a053c0928377037e415ace0c80d2e365002cdfc3bd094a4a22cded9bd0af215fc55459bd93ae15c44e949cf939e16042bf8a98939f))))) (q (q (q (ReplayFast.packedGroup 6 0x25243f480c32dce1d6c39c87b910e314a452347b987d60fbcae883890816297a0b7c3eb07de2844ae88a2081871fa41b9837f02de030c509840b1421030e3f483d31fc202d406192fb14b6102c52147b193be26dc4e989db0fb60f4c3c298f481cf1bf430483ef07da158c3ff80e703ea523c48389490f62277c3ed8e928f634f04a0a811d00460054055943281cf1ffc07345158ffe1bf42d987810fce1ee4abb88350a2a1ec4073c9a9131e26544d281f1036e24240b393c112e20b5cad188310172039c4d08a3d13591ec637e87810a2a1f9c3ff85a303ea523c4838903120a24244a4892b02ce1ec432c8871036e266c51393c113120b5c530c0b901c5266e3ff86fd03ea523c482892b0f62196448389490dfa0e1c3ae86232782515ca0a98b306860f5a438c7f10f02277c4db83d30fb624443ac86890c4635444ed47db87d60fbc39b873933991ee63f887810fde1ffc2d183eb07da0fbc0cc81e303ca149424087b90afe263c4ef89b713a227340fa83d302a21cdc30547b983b61f9c00e85db07ba0d0c1c4823d27825474a0a9387315d1e0e06d89b68c171a44b04460987d20fb41f785150f021e143c185631556274c4d487b9023e49d494192912d1a12da0e0c50109a614240e04515989e378c0fa898e83831ffc2d983eb07da0fbc0e09095212638a484c909b0afe66f44c795770ac607d40cc81e303ca1fbc3c087f10a4a12044e88515139907063ff86fd0b66168c18683e907d60fb41f78a67106a433485590bd216a07041cc860b131e274c0fa8785291e240c482892b0f62182414a90668c170fac85a83ed217a0fa485583ef219a1ffc37e85a303e20f14a478907120624144a4892b0c121ec43ed878515561d6c1c389a88c1338cc18687a50c7e17dca3f902b067a41f410596270c12182c48841c187d216cc41a90ab0ffe1bf401185e11576266c4e18a6103ea06744d280db120a09d49ca892b20a207044388ab895772aec2d9883507d242ac01185e101b609d4828839b20fa6344a3f902a94cf1ffc1f583ed07de2304abb856303b6078c3f787e70a4a299c1de898f13be2c244e84a678ffe299c4cd8a5f16131cdc0a881f51ca25fe255dc3c50776270a4bbc37512ed27de37389f683fb07f400a881707ba0e441114ab98f621e1c3c28a60954b0f4c511c0db14452a4e55488c114c5299654699b31445297616d80db132a3c1c513413982720e441a44a45816a11ea51ec483080528d6013801d004600544cf4a3381b62842517ca6711822aaa501ca2b2ba228da4ffc0370bfe5994b50436b8e8a0daa4fbc10713c70e6c176931127c126d622f9557118a59da4d8d68b07e5265e49a931b1ca512e62d385a50971257e460859c92bb122ca8348a18d121a1c50d99b314d922562338aa890f31fbc3e5485394ae5744553485191564602426c3d107a628420dfc3eb07da06fa233c3ed07de3752201c3eb07da66c21bbc1f709161afa0dfc4992de905761f583ed0d32126c23c40db81b606fc06499b3004e00541f583ef03fe24341bb950302ba04f40a693cd07b60f543f5881106e6532412c8467080627344ef898f13c6276c4eb8485109a1c140fa95d12e6e2742201c1ff07b61faca648259121a1794408872b0ff24f340a6950310a2100c55a8ab12ef226aa428c3c3076a29aa201d503080629ac533985d1335100e0f8890d0bca1cac0ff80c933660fa41f7819b178a2a5455d89b1157212142018125173a5122233c9bb147a28bc51c83bd1789100e51a85e50e56540c1f583ef080629ac52e899b0ff604ac1c281ed2c56301cae88a5e8807179401395030612100c23399d11361119e0cd81ed024a42041738a4514ae1e1c3fd99b88807066c1e785e5004e540c18499b3056600541f583ed07de5744111902508060e140f68125218238ec4288a95154e119c63f4851824a07b41c2819b0f0e1feccdc962b152d100e1f4911507d6409413b85e50bc20f7c2ed83ed07de26c44d08bcf11c216040958d9b22b6100c98490d121821b9c2ff8878909b270c4f1979d137d05762f2890d004e0ddca818309019200742ed815d04765df41674835b37a3b444f145bb8e0a482a1bbd7352b7906fea9880da81bb163ccdf40db86ee036c0df80dc83876514ca141bf92fe070c4ed99b3139a12240df89bb0bca0d540138307003a176c00a822304760b8c1ba85bb230245a48ee90fb087609022ddc9db05c620d4783950b0b7520d600a82231376009c2ed9415027a5dcc9c381b28b77278c4ed89bb0bca277ca55872b0c5a1c1491541c386aa00742ed823b327906fe1aa897f336600742ed81c3037e4f344e689e313ae121c3ff823b265a16ec0ef898f07225c522ddc37b2eb106fe1aa81c312fe15b4cd981bf139a278c4ed87fd0b751a3640883d68bd307ccb7041c3a7f617a40e1898e8bd32034ceb41c392fe15b4cd981c285d3200417441c3901a17a41ed40dd81b60ddc4bf856d01ba070c346880d137e66cc1c499ab0bd20f72346c9bf3356276ccd989cd106a16ee24480bb03e60b8c074868d02ce24242dd48358ffa278a346c2e913ae14fc4ef45e983e6080c4e689d713b602ecce788052aba16ea174c0bb09121a1c171862d1069070e1bb80db01ba036c0dfd821131d03764bf80dd037e070a0f0c3670475070ecd985e5004e) (q (ReplayFast.packedGroup 6 0x2b605689ca8c17030c2a2455186fe609a233c5a90c1502b62f280c3015a1ca4541802707d200541f78973109a16744c28787077a29cc537846731da154409f853114e126160568a8492e72a142c08a6e909b4f3405680c307d60fbc2cf884d2aee1fbc3f381e30a4a030ca33854488cf2a0c0618a77150a29bc0f89864815b02b423381db278925b65078229145524062968a7091db125453640ada79a02b244ac7370e72676c53840ad94e622540a68a771506030c44a80db14de23b401183990bc209d44808015015a51644fa945700460e642f0827507d60fbc50d8a7104b65744520822922ce25167e890dc9203008c00a95310cea02ac15748a18ade29ba44ad9d3079e2a0c06183eb07de54c45378a7714fa2284539897f11da168c2b78789278629c4ae889032d6e2902426c3ed07de167c2b147db83ee541a3c1c3e907de4a8c27392d28a2b432c26d90a6895f0fac1f683ef2176430c22f90b28187030c54144ad83ea5d32061c5290185118e2f884b50c0a526a061c0c314e111860fd951c818714f4061419f876a15ccae641998d1259ea061ca35018606644ed8a728333030c4e9819908c61f6c0a8819f108267540bc419f901a036c3ed872702a2169c28989db004e007401183e907de223c0cf89d7154a26140ce87b91049067e2d5859304064f4428887cd07121e4442681ad08c2558c0cf953a88c754c40614199818605440fa8199037e118c4d7817888c707d440181510b4e210442188eb120e2e5c97785b92ec226942a684af139a118c42541b1a90e16e20ccc9d3112a030c0fa8151033204740d8973d2ec106c60d8898712e506c60fa880302a206c44d2419983ea200c39381510b4e0fa41f785110ada16e4483890f11de4bbc0cc819d095a145424183eb07da02d4231847b14d906664838891120625cc2578199104a02ec05c89cd336626da0ccc199033e270ca0097a905ca5e944df44af87a61e0a256c1f507d21c9c1f785110ada16e448388ef172e12bc256890f100605442d3819d120214565149937079e0f4c06d8a130a2a2842480c1f507d21c9c1f785110ada16e448388ef25de1e7c26989df12da0e1c02881f502a21cdc26983df128a5cdc60681230bde2404ba9871293bf07d42dc890711de4bbc028879f01766754b9b8c0d120317bcb1c890093b71644cdf49d3912a28c24d7c373197518263048970912b225451a499b886e1b624a2c3e907de200c0fa97f902ea1bf44218511120e636a44ac0c3128a22524c3c4830916121c4c389da928b04944e54895aa621f6c1868015004e04f40a883850b4e0fa41f781751086211c483894d279a22542dc96e70ada1bf42884895aa621f6c4a28aa5130a1ee4acf8199033a22524a2c80d2796275a3edc1ed03e625ca061ca850a7a030a170c38d25b905761f683ef122255443c28a928187280c1e989d30bca17842ed89df018626bc4cd87fb2ec625143ed89ab0a4e23842d3815d12225544170415d8d121a444d6815d13411f6ec16898e8187030c4e989df0bca1cac5108a83144e07d43fd802707d200541f7813d0fb61444bb1856d1e69289e510853713ad28862f280c30e56274c4ef83c32fb6280c1599457144e0054013813d024a088c5104a278a6e2ac2510c70515ee41b24efc3ed07de0dcc51089af27a22ac44ef87ff03ea0f0c2bf8125291e24149ca96e9039228ba510c3730e0a0e149e889ab131e0f0c627878705c31e141704a0381b6286a4e9c0c3146127461f583ef0e6e1ce4501499b8bca17842ed83eb07de1cdc39c88e12ba226624c4c2ef0691261e20189cc818714f4061495d87d60fbc39b873933bd21c62d385a5153d214e4d081511511030e061853714ed1ee605d80b914c90b861f683ef05c1118606d8a13071228fc0b7c2292ba9030e51a8a8508c215fc3ff81f1291e241449593951206226406180230bc20fb41f7816f01b6286c53988c114b209d40e299b718be024c32c82af13e91ec60ed998683930ef4a26416f8b660fa41f7854702de0474ac3417387d60fbc52195d1151105be0ce857f0ffe07c4a47890f0b46036c0b78a270f62262405c895d326e2adccd58a5282df15fc3ff81f1291e036c0ce8785120e210c0e4816f02e6053c1bf817482e7213450880b91fc20544438416f8ffe15fc0f8948f01b61e140e4890710860fac1f783552ba266ac0b7815102e505be551895d02dd07263ff948f120e210c3dc87b1130e6434cd58373039225ea3dcc7ff291e242c2d183eb07de1ec44bc83d30d1267623d8c1ff0ffe523c483884307d60fbc9e087e907aa0dcc1c481752d2205240a78525148d18260df89a088c3009c00e8023002a267c54181f5150a1ffc2d985a307d60fb41f786091082210c47589072ec2523c241856d0fb666f446095770ac6315c4e181e30fde2734aa8852508c24bbc4e846098c120e1c1f583ef2ba2573c0a88a708c13666c520451585de0e241a641c1918229aa0d8c90710860e1c0ba40c381862a12073c80307d60fbc3ad96e70e72214a061c0db038214042d983ed07de14542b1883507de0fb42b184d30ffe1bf42d1860901ce1fa440a80c3135e26a44c78995135a1e144d283bd07a61a2448189110e6e1ce43dc8998818720541f783ed0ac61ffc2d181f5291e240c3d883bd03622a0c0fa948f120e) (ReplayFast.packedGroup 6 0x2b412d81cf02ae29420e7c14d015a18dc00e85db047625ec0a980ad002a036c4bc8f07045250541038f1882af07040e7853f02ad096e06c825b039e505212dc01d0186176c11d8153015a0b841ef863706f2096c7b843df85c202b42a1853f0382054c0abcaa3155e26b439e81572b9e036c4208a25111e63321bcc0ad0a8614fc0e0815307d20fac31b843f0906125c1bc87b9154226ac0ab81f32a5d0de60a981f701b60de450e8853134202e4a7895ce86f3036c0fb93f9105a4e64c848a1a85c302b42a1853f0382030c0a983e907d629441708a47149a266431b815103ee573c21f88450906125c0b393f914850b8616b8a3284b702b43be8015040f5dcc1c98222818702b41c780c283fb15f49ea419d83ee02b43a983eb07da2014c7d8a5d091624240ce81671342291407441cf8a8602b20e0c5330159067605d8487293e31da0b9c09904b63f6a0aec2411e290556a75894a82a70dcc06140e78e8a0dba06ec7ff291d030e34680ad939602b452c80270186039c0b68015027e054c0fa8a83100603741f483eb07da0fbc4608a6f0b2e049c2be90cd2156151426d95d1307629020a9c0dd14ed039e06e80ad1506030c013801d00460f7c1f4801507da0fbc52c8a6f12de29dc0e7899f1182228429a8a7102e61cdc073897f03ee16e448388ef11ce14644e585970156054c0aa92ad202600c404c8095103e206441488af25220fdc75d85fb09d1039e00e8015004e008c4cf80710a6a05cc06180dd14ee073c45083ef07da02b452c88c10b2e3e5a06ec52d02ba05cc06e8a6d0a82272c0618a6f004e00740118015133e04fc09384ae81bb039c0ae81cf139606740b98a7101ba21c45418027003a008c00a83eb07da66ccb7a847b143625fc05a83d303de15044cf815111e505760ae817381861544537415d939616fc0618a6f039e15dc013801d004600541f78541133e04fc09390cc81cf2a140e7837901ce100c54187030ff605cc2d481c10bca030c39483eb07de15d43c2990b136e0574103895508ca182a073c0e7080615d40e740e783fa0b842f280c30e5207042018a830e06039c10389b702e6057423287fb0b520fac1f787b512aa182e44a8910840f3ae42df8eaa82bb0fac96185bf2579039e2018a830e061fec07381730b5202b41f683ef14c62a944ae88c115521e143da895502ba1a4451141fd81ce29dc2f280c30e52100c54187030c16009c00e83e90bb60fbc06d823d27a2081c1c881fd031a0c1c81e99a512d9081e2f280c30e5207044db863f080602b401383e9002a0fac1f787590b7e4aac95e92d32752466c26e82070c1a432c0a18337061a589c9244759880617940618729015a009c1f4801507d60fbc95a92c325b650bc8cf85f702860cdc103860d061a589c927460b86f23a141f583ef2ba2100c54187030bca030c394802707d20054a9b8835028616fca17437981ce29da170c785039d039e06d837905c22a0c0e0840301ce15ec2da8907129216cc3ac975d13a20e24305475986f20b8454181c10806039c2bd85b5120e25243cb88030b661794061872906e6182c3ac945704923cac21c919a8c170fac1f795d1015a2a0c06187330e6e274452f82ef28aa15121bcca830382100c073857b0b6a241c4a48a410e720df4bae42e19506070420180e70af616d448389490f2e02b41f683ef05c20de451f88c114964b844df43798e720de4bae42e18b660fac1f795d105c2182a073c7971506070420183ef07da02b453588c1155a15bc2da89071292039c2d985e501861ca41f5837d14ae574455384a90b324b6a3cbca8313be100a0b9c4031506277c4768a7702e62a120e7c0ad07da0fbc52c88c114e505ce54181c1080615ec2da817333661e5c24b81bf143629f43ed897e82e723b420181c1015a2a0c1f683ef152a296c54687fb1182168c2bd85b51516241c481890512161e14477894911ea24acc85890102e61cdc2548519039e52a2480c7fb07a21ce43ac89152eba1aac1b9990d152123b6476879787d60fb41f788350f2e29b241ac4031506277c20181c10bca030c39483ef25a615464ed92f48807030c53741c1818629bc4af8a8313be270c2f280c30e5226940e083ef08064b6a0e0c0ad01860fb41f78835139e0702201c483138624042f280c30e5227d422f89a5015a2a0c01383e9002a0fb41f784d5285e04fc2018a5b11821542201c3e907de50bc0c58403336926962f280c30e52009c1f4801507de280c50784d5134a50ba507c027002a0fbc96d84e3134a4342501c0c3004e00541f784e109b6139c4d290cc93eb0fac1f789f509c2136c95f49f587d60fbc96084d52585274e245897e8aa315442548a8a8aa32a5454681731512154429a89a0938702b41f683ef13a62a0c4ef84830bca030c39483e907d60fb41f7929d256229cc2548a6d0f2e29c24afc0ad01860fb41f7895f14b124062f280c30e522a0c1f483ed1202277c9504901815a0fb41f789d30bca030c39483ef07da27d496589c314e612a448049c38bca030c39483ed13ea0fbc96584d50b2a270a2a8c7390aa127d654189df8e062a124edc0ad07da0fbc4e9c8c114b1270e1f483ed07de4a7c96484db259926de1f692c70b7e4b324d7c791233926962a0813e930f20343e54985900218b43af49738fde1f32426d58b0155))) (q (ReplayFast.packedGroup 6 0x119433c820d041e0dac0138895149226f452a89eb0af20f1416c87fd0cc2461c89d824307750dae2f1801b029a119433c88710c120b44344801b08ca0f4c109820f2fd220644298a0d132227b44fc87fd0f0e169c1b58a070e6e244c4a4862d070e334a1b5c213041e0daa429c2d10bc6006c0a684650cf2214a168c5e30036053423286790c1208341088a0105a246d244ac213041e08441d583a90fde5e9a429c609041a084442948718c1208341088a4f13d6214e16a91b48fb71c148f9475983ee122ca8398fa8d7708a4316971687771aecacb401b80464f343ed8609041a178c1089685003619e48da8a0d12ea28040fb848b2a0e54344d9401ba79a1f6c30483d30426006c1078211002620541dd8a0d12ea0f743ff80b903ee05b4039875910a627ac114814f1e2e3c4c1cd89ed004e27ec51489b290a7179c10985e3041e1774bf489f90f2e282c1b5c38f06d51e5e0a887ff070e1cdcbc595cf0f5a60a23acc609042608341078f1b1e061d6411482430c6e27ac50397e9266e27e21ddc3bb0f2d2066109820f24810eee00d801310a61d8c3b6813900e608340108211002602a440c98b1077620d2429c60904260834010820f0422004c1d583a901521fbc0f1894506e2214c1148a5490a718241e2822913790f7630485e7042608342f1820f0bba28344c981fb1e0e04e41ee8a070e5627a41c6870513d608a48be9189062a43ba41ac9c1013225f240fc7ff0b792066506898b041a008410880130152278404c98b08fb72acc40c87db078a275240cc7970fb7008c4fe47b98036004ca3380731e8d1e5e13b8021002602a42ed47858c5a1b0209cc213041a0e449fd81392ab11e0e39387d08edb084c10683931e0e0d241a5872512ad0ece3b683b313da0efc4e043b387660ed44d9476d93d228b41dc89b88ec71d8c4f48a2d077628ea3b1c763076e0f044f64763941a0ecc5344759841a083cbb947458fd6077c1ee460baec2241c4a496e702a20c7c2564609942e083c10886f71c720b222edc20d0422176c2f085e59f9209f487945e184f20a3c7ee45db841a0844ad745c7824a05da2bac6372809154694b9137063a48da28cc20d04221194c1f82a8895f5e946078d7089531c9c9fd895688cb08341089531029a4dc41554403863e444a1f7c3a903b6672c1d540278356009a036c39507221cc2034c01503f20fbc034806d29ca550a1f7c01501fa51d406394e487db07c49d943eb8fde1fa4c3083ac87d3049c0948c1e87bf1ce40a78843112225240ba97a50eb60474ab043b1ab6636a21bcc61528150b861d683a90ca65b3a12dccd32db64bba103c7630eda1fda0e7c08729bd070636386cf0dd506fe695848b163d06762458af482a71d0431040e7901e1df436d40dba5e647ca061cf831ece1b9c7ce40ad9d123fb2013c21304221e6c1d84023b07e618a00ec56b0aca1e3c2cf4015815a14ec2a1853f003a054c0138015004626ac51c8a990726610c4eb813f282a049c773402381b602b429d85430a7e030c0738bcf335e287cc2182d91302122c01140e781b602b42a180c301ce2654c21898f2a4a25c2073c0ad0a76150c0a9802707d200541f7819d072604fc8429903015a1dc406d94570a8607041f483eb282a10fc24180e6833b030c40281c1003a054c51b8151173226ea0a4c5fb07f1039e0618153015a2014bac94f702920544523838f01cd008e061815303e605e4422884302ce241c07497a10f710076103830d015a009c00a81c1003a15b429d853f0a86050c0e7819d15422a5c011812904b506760e78015015a00740ce8543004e0c3429d81430a7e0fbc1f688c1040e054c1f48151037e298c54c812904b60b84842817710820e3c447944b14990b860618153015a17943ba87710e5e1f1c84586af2119096e0a980ad07d20fbc86190870eea14520dfc1cf015a070400e85430a7615b410380c3004606fca43979e839f02b42a18a34837f054cae7419d815a14fc0e08207061a054c056802707d200541f583ef033a2a84554853b0a862a640a189ab025212a42579089151a1df40df9415087d0676056853b003a15b40e08207061a030c0a980ad0bca009c2f085db002a0fbc2a181430046073c0ce89a311c226a430484a9095e498c3ba87828047030c1f583ed090a122c304825b00462604b7a8a8684b72a240df89828047030c402815303ea0544094968e803b070400e8207015a14ec1f783ed0ac61f9cabb81db0b8e66fc1f58c5711820c3406185e5004e00540a2872f0046096c2428a87139a55a454a425b8bca0c343978015004e051454c8ab52ad2275a011c5e5061a1cbc00a8027028a0c241119242803b081c18680ad0bca009c2f085db002a0074011853f0a86050c170825b15422a5c4708a9f0ade04a486242e18186274c53b425b802a009c18680ad0a86050c29f820704b62a640e789a284b7030c0a982e109522aa44d4880504b50b861f483ef25464b4427190c2803b02b401185430039008e29d80ac803b081c1f583ed2dea02b429f80c3004e0074011801514ee267c5368485039d081e056853f040e29da12dc151025212b2103c483061a054c056802707d200541f7853b0a8610e40a181cf13463bbc3ba8f6b1ede137477341cf818620140a994f72a5a04a4cd74157901e51da061c0c302a6) (q (ReplayFast.packedGroup 6 0x29f640197992666666a53bc62d070e1d72539c787077a313a538c333268d283e22b84550ca2159a3f6c7ed141d017e3f6805e8c371fb430d41818fda06020e0c7ed0381081e3f6820694df1fb454d4a6d8fda3342535c7ed333929a63f699a294cf1fb4a1f4a658fda668236ec7ed0db9298e3f695ee88ef1fb423b4a5f8fda646a52ec7ed2ded296e3f6954894b31fb4c8e46eb8fda1baa52bc7ed25d929563f698d694a71fb4b814a518fda37aa379c7ed0de5262e3f6898a82271fb40894a4f8fda547a4a9c7ed12a5259e3f689668ed31fb43b449798fda25e2526c7ed2685292e3f693208fef1fb43fb41e98fda07a2524c3732e166272523c7ed2e8d141e28394188ba3176437894d306e1111e2e985d1088e001c2044a458ba61c4a521c6af26a111ae114846a948336145a884871b5128fea7a85b8947b183442f4a0b8dc2282a51dc2a1044928be2fd8a2e947317643964a339466088a51bc01f04e528d6006956a9467003411c4a318a065c12517c31f2325026e45d88dd013504f601d813c945b003411d4a2b866e0d7c1cb4a29806a04c49ec83f4944f1c4c2e993bc944b0c7cc654a23886253e2510c1510959287e0fa83852e6d28762b88dab1b3e15e46234571943631342b88c44943715cc2bf8da48adf15bc2be8d8a8adf31142b78c40942f177c33d4a01940234da2d5c5ab10161e4430d4a139012551a205c73d2fad0fae1c483eb08160db43f38bdc831f0e4c65d4181801e005c0468073031e0602508c1f5024a15fcacd9598933f202433a899f0db1283e40a991c941b1b8c2fa87ab0c821c4c49d931b110a596a505c5ff006e136cb274a078bf613843d4968b07f5280e3b996de940330942bc8d3293ff0ccc83749fd900a1b024fdc1291dc527e675793152bf927d68369057063a406a031c703024e3bda02fc06300bd27c640294ca93db203467e49eb8122195413849e9ac0e116432887ce93c31fb4a044403880644f24efc89106ad2776069802893b70e4cc9749d9ab6e03da4ebd78d2801275624581f72941216e42d840893a7040c25b49d1829e12b24e7c78f0f9527362c08daa85831a4416049cba71623024e3c7f30fd61dfa30dc6170c35130e26186ef0235005600a99948e2f005438b49c3802a641a318c0150c61270600a9578937f0054ac649bd802a657a075c01501d5163600a858c937700545f449b9802a3a5a2c3c0150b0d26de00a924a834b00540d241a9802a06a24a3c015128d18d600a8634936b0054c6e49b3802a518a39fc0150e7d26b600a94e893570054c7349a9802a648a4d2c0152f25268e00a988c93430054c47499f802a5eea410c015104104ce00a813293330054b784995802a336a4c9c0152df5264600a94fe931f0054983498d802a35ca178c01505e1262e00a9378930700549f64981802a56d24bfc01529c925f600a944092f700549f74943802a250a4bcc015277125d600a936a92e300549c94161802a05820adc01502b5058e00a81628053005401445eb802a17aa4b7c96f04f23f7a4b7d0f504fa3f2a4b6c01500de65bc07c495f8f5219a24aed87721f1255e8d9824322c915d6407857490bb0404371885c92ab1fc436d446583e211920fec1f103f9251626a89fe922b17dc4da4241847e0902489c2d73211179e04297d285ff179c17f40df805e037a488c5fb327d24062ff916091e720549b34197871a065a34ec49b3229114634e845080af015c71848ed80ae398a470c0571cfd228602b8df8912b015c753487180ae3a92429c0571cd520d602b8e569033015c72247b980ae386a3b6c0571d511d8e02b8e988d0f015c751467980ae3ab22f1c0571d19176e00a82b30c12517228cc37b2f9912a60f8944888cb1ffcaa543df83da5d2a0a5c20b02950f76c4585c887770f0cbed43b383da5f8a0bdc38702f50e7634397ac85ff1d2417f436b83da4eca1a5d4b12ee10b561c292a885a7057477e42d181964c7a15bc1512abd04e67ed82811f89009e0ca807280475d841bf83df120d006e0ee837080274f3428c80230036009c00989fd02722034a9887b88273168c4d981f10426084400d944313da066c30483d3041a0ecc1cd839d27f61db44c88a07100604e41b9838913d61ce41ef9633056e244a09cc01b042608341a584a90691004e013802300360834010801302720a04143953101523f1209cd87b0bb5009e011813904f609e40134139803604e4a9889748273182406c96848047006c09c9531004627c209cc13904ee084c108801b28861824010801305a202a44be883505a63f6a09cc211041a04e41dc90f304ee0b54c3d85e085ab084409c83b9234d0b46a98801a827304e413b82130422006ca218609029a276434482d505a20ecc9fd876d19760e244c689dd06e626f4114814f0e7261d2168c609029a276416a8211234d04e613b8021002602a44e383b90bb5009e304820d041e084487e90f3056a438a012c0571ce5006e3048213004a083c10880130036053423282d1004e214c50682290ffa0dac1d589b30f021f9c09c83dd13d205b41e18125027a40da1b5c2d1003611944298a0d0ffa18240138229029a084c10789ed0f0e04e43b189e905ce45da09cc60904521a241e9820f0eda04e4a308a07132218b439c95d51c9e55fa013c60905a21a242f1801b029a) (ReplayFast.packedGroup 6 0x9fc879808500b200a40ac82c322661ad413b85ed032203640788113084e44d4ad8912f07ce18141469131173a18fc547849111a2206c45d844710bd0a36042865527ea272c22d4191830209e40548190847b09dca4940a984f244cc0c08159002609dc0549139085256c4897962522622e7411e90e315761a6c146999129862604497423dad7e22fc46a82dd05be1242054c62329a208f434d86db0fce0b8405494c285c31a6c146d6ff292508f6558803903f7016403992dd2a160e34c77823a8303060413c81fb04f20a4c146418183024f1c0ac418184f210bc1498ec104f25c842f085e50c9605640098277047a1a6c365863305c226042f5940b0586016413986f30e92003c0c0945500e508f613c823d2e411786217829304f23b0421c842f05263f0413c85e502b20b1421782931f9a3f2ca7c86b72f810b86009869b265a1b2c54e863303ca0b82217c279051b3c0c21e82791e0609e4b9085e50c96056413b828d225a10bc148c67b2a6619f2146c279227217947e48ab70be21adc07095571162234c248845d084e19b45ce4279851a0a442f0827912850a3e4d283ac84f305643bc8291051a09e42f091c1051e401c0428277149e49e402280b0949f3dec2ff82c50192021401c805901e2251c4c58113213e4a4c26e824b151649623bcc291051a09e42f091c1051e401c13b8778928708fc8c34779810a524c7bd45e182b2004c13b85e10c962bdc34d8943125e31dc3658a4f265a07943bc4a4f8d9a1b2c497869b0c96004c30a89810bd6293c68480ae98ef17844a18085051a09dc63b972b189d31de0ac948b15ed2b3692d8333210502a6042892f002600e402c802903460eb40888a6d01e202a24a1c15915ee64f457b85e10c960a3c146801304ee2b3430a85eb0cfa250c526874906f23b32559c80903821eec5594c5f8e3e0d4a62bc3010bd52a6e54d928e989f09347bc4c1d810a24bc16280c9002600e4078896d034629b40b0811122965004c774c0f8e7e25e2603c80d32ed2fa63e086ea962b12042524b0987aa64bc0ef919095ef178432582770cf52aee1bc86152f9218e22f0c5e1327605622f0c15904ee1784558d9910cf517861468b8d0bc11de652785eb0c22294433e423d84ee4d8c2f24159847a053411e815915ee2ac413b81ff07b61de455d9721162a09ec14a8b0921ed2c5657b8abb2e422ac40ac823d03fe0f6c3bc8277227609fc8798b09a9725b3a55dc23d156b54c455a423d95ee08f45c69720847b09dc0ac8b150c6e24e457b823d171a179211ed51d03b6192c55d8bdd2299064613b913b04fe08f4879415983222bdc0ac8b09178b0a547874b0983222bdc781419195ee0564b908277032209ec14a8b0921ed064657b81592e4209dc89d827f21e60644cbf4b9da262117c8974159973a05622f2c5e504f60a4c7e14b9d84ee66620fdc4391d8105665c681fb02b20a4c57b8ec083f7056457b8ab103f60a4c13d82771f8656a4044818082b32e3457b82771f9209f487995a90c96005c046826f162a0564363827715ee09f4879864b04de56a40448017156206045e2989482b32bdca7c815932fd2bde5588af717d20a4413c828d04ee301c5ce91c1303a5b3c2eb86530ed218e40a68b8c980f2ac457b8be904ee301cad5981d2d9e175c3298769123218e2603cab115ee2fa41488279051a09dc8e08b8d03fe0534a9883db31de1de431c4be9851e0a4414682770bc2401cad4864b011a09bc5ee96a72a622c525eec0130c66205436282e0973b2e740574bc5847218745289636973b128cbdc4af785220a345668af7171a0534a988b9d2b563dea5cec29104f20a3413b867f23812e3613b80ae95ef0a4413b8af72b562c260c890ec95ef09e4146824d237d07ee01c8277162a54740fd941e959b0a3c146824d20092b0e0ff80f89577185400995a90c96005c046826f0bd64bdc3ca83ac847b00e43b341918072016411e4183830606440f44ab9865644f211ed6cf010a175c11e826c956f10e48994ab584ee19fa559c9e10bd5056600987f112fa2e340ac42e1949e17aa11ec013005208f40d182fb05c12ac6ac58aafb21a2c52550c7a90f5e47ca4aecaa112b92ab602a97b695572aac5568ac302562af2556c12702522b72555cacd163e04945714aa9a0224b9c90d4aa7834a159a552d1051fd60a648f54aa38fd21fcc36c4aa18666659254fc4032f6925bea70809312de441414191ac95370ccc84b4a998de60c1a431c03310c52a5e3d78668952b161c2b4409b820606e4016809b106e04c2549d33d0d864e9a546c32d065e41b242cc0f92e22046c4c64403866a0ac20d3c1a7034600a21f5c22906fa4c9a0e1c1c308064082177c2ef07d509ae13581a72a020b323dbc06100ba07a20d7c48515a101462fd80310dc60f8c08084e7268a28bc18f88ad115e22d40f69413035e221449496e505da1c4c0a787870ff61edc60e892b1c82014442c4a8ba2762a3418d923b06be2a2a546c03507f222bc4428a8b06aa0d7c175923a95170de494c8a8b15192a463ba8396951b44ec12691f09517065402c823529762434a104a89863e5b92456c4e7115a4f640a44a878076291a542ca85150e434427090a8950f135426b90ae950b61e486a4a838f221f324c0c61506f21b2c4c085eb0e921fda06ac0d51df5)))) (q (q (ReplayFast.packedGroup 6 0x1d2e3a58620971f1d2c5c74eb98ad215ac27693fe936324044d84ead8d36626a755d1a523ba45a48ed864323b13aa67be8f731dd25c9c7ad4ea780261c5c3e54133841a5114099951899d3175c67480b2927f24fc028426dae1e09b248fc5d90e51124622f8491123e5842321c64300fe117c98c96be9d4b194c13745e1802600a2136c5e104d925964b280a931064fc2751c0a9312104ce0fc813328893a6682d833323e53a5eb8393809d271bac3798350954b02a4552413981523a4c09c8299050e43c209cc0a902713a4e05495ae9d1b19bc4b88d729d0b02a44a890fd1fce0a748f84dcb8c86372a73fc809035139e60549374851702a48d291e105163f9273bc035203539ce6918baf2b76347a735c74906d9398e0a795fb2ba9395e3f686eb0a212c86590870516c9394e3a483709a8735246a18d4f1a7230acce18b2a8caf195c2f54e51811a09ca727d86b0b35391652993869c8301aca6e4e3b90021d7a6f0c8030ff637822ffc5fb0bfe5ddc8b141378dd61caa099c137026538e684392631ff2498404d926489a3044c2684e33abee1442718c8090da938a652d80b0934b005c4d24855824a215270dc5f1285937e652c93fe99a31a6466849558fce25526f5ccf719ea33c4a518c149bc715c46784dd58dd61cb26e2c7b70469369627794189b1703d407781e89ae71d243fb4d3785960b3402e8c769a67017411d4159802e0562694d12b22220c7c80f4cd199a210fa67ec59f0b3613b44604cdb809a00a2668c53325192a2e2688a8a98ff1a6c1598609101e1cfc3fb4c7793c208ea1f6c3ed0a32241a60ecc1d228213948a34c1d89c6139c8ae4bef89c62a125e2ca8509ce50ba5dcc6470f2a17aa0acc00d02b116be2d7874b0bd52e762ef8272971f104c31044bd8d360acc3048c0e82d71bec08984bd02d52e36294834b087d1d9e0218766961313c4b2b4afb89ba139c80a4af782264ffa56ccfb31f7e136c7dc47498e9a1d242f54abb95d62d045b8934f16f12ade0d28568956b1ce45dc4ab1900e0acc304876508ee1c5a557c6510fed2a763b2876f0fed2a3ebaa966b21912a2e288854494db45341654a4f8c9617aa4d2c01f02d526069cd8b229287044c288492f96622b4c44b8b6e91ab2de45b883bb15d5234ebe89993179d23463b5877b0fed0a4e14990008ef32fbc09846ff8cfa1e2c2f54293a5124a0484b809b250d0a3639f877e830305fc0c481e8815302a413b8181043d09ee1c9958a83030a3405482770526060414680a904ee02cca28800f04f50a461ea83d703be545a0c0c27701520604146829105275144149429196120cd41c98939059e0b2ccbb81e50522453213dd92d04f519763e687ef052f18844b8429594d6299433e427d8bbe0c1a13dc27b04f90a4e14a8f7b052e3b3213dc27b05263b1213cc27920011796047855284fb3cc413e8ecc89471d445354181815209dc0c0944f043e0e24be4990d2869111e009880913561f2a14ac29505263b62148c7e7075909e60708f7483030604054827704f22abc059821f001a0e2411a427985220604054827704f2643434d951d1aa2077c05982cd043e003c32583352d6a670433e4279815209dc5c78447325e4b741ea83d715b250840ef87eb078a0b34b53827909460f1414b8f7a894709448024447815209dc22392ff09462b6440683db03b6087c4068343066a50043e5865304e6178600780b2894702a413b821f094602a413b821d27ae0d0c19a839307122bec98585e1052e427c93c8e771cf24a6c91d927f037201422f0d005200e3ff47d890091fea3ffc32e83e109ce1bfc1058462894702a414a8293078a2b64a8594211db1111e059821f001a003c19a8393071224e411d98ef101a67041ed96b53311078630e81e0885f004c40489a10da910a629d941887cf64bc33f4379abee57e41a6427984f20a541498ffa852306045c6428f94d617aa0c0c0a904ee0a3c0c042799fee0a5c92c418184ee09e40c084a3051a07fca98829101ee19fc06280c70eaa4bfa170c59b0b3e161cc0242df8a52147416ec01d0b2d0a46054827728a10a3e21b9830851b02a413fc277273d09e60c0843904ee02a49cf936e830302a413b9451030108f61c4958a830302a413b93d7030207eebba843e8303032456180a904ee5144054827727ae09dc21f861f030253241a585331271060613b80a90086575a0acc019128d02a613b8181015e053405482791e0605640548279178906fe21295b082b32ad40ac4191837e34b20accb8d030102a60c0815904ee00e4054819126aa514c3b3419185c2530c07980f126021a6cb7f8039128e004c4978a6d034605840888379075a1f9c36d40a9830209dc0c8818100720564009827701525d3c147818102b202a4ba7823c815302a414a8181007209e40ac801304ee01640fd80c901e2109cad8827f010a307401491572292044c146914f08be0a4421e975485232434a988d290782371213fc15903f602a414a827b04f209dc87b999115760a420fdc181007209dc3b380a9052a09ec0c0803904f209dc0fd90f6815302a40c08277032303cc05740a981524c040c08279015244ec13f90f3010a00e40ac801304ee0b740c8828f819203c403597d5059e00a40d187f1051d0b7613c82dd087a44e216ec1810072004c13c80a92276) (q (ReplayFast.packedGroup 6 0x46d672d8b2b15922d44ae58b4c9cb70b5c1718cf2927f01441c4919132f201549e6833506824684a1090e30026196421e8433084e10e48da880d127e45b472d847f155a1fc48a4c99918f6582c2aa87cc9cb7154c8c99148927f23b47f38e5b23ce416c8f991c7127e47928dad84b2bea11fc8a48f97232645b67f59063036e45b28c9d5a7227a18b46c184871b4d464615493cd02722bd46488ca9195632b4c908b94a3133f948d28433087a475c8ef85f100625b0caab4827a4e6400441391baa30f312461f8485188d4606cc8917faa6219da8bed2b909ca4aca8bbcc490c5a312a8b9d0fd315647928b8c0510cfd45b68fc91cb243a22b4831516ba19a62ac8fa91f722da47e432191a8a2cf36443168d8ea2cb04e46025163a3fe62ac88542c384620b0a8b0c59f31e5456e02c9585019225a28abc2310bd5453e316914aa29348248b991492431452e8ff947f221545268d9864324214506008940ea27b2d3c3168b50a277192c33b42c38586005289bd7750c3e0d2a89accab0c5a32b2028c43900a144c631f8fc8a25f44bc196831520fd44be91c831b213939ce834910b0636473a6c3c35f0de6361a68dce731a3605445d747658eca29ac2c6512d865e62aa521c5ed1485283618c8a0c870b200c1c2401580260052756c1ed1d592706b498c84897b19bc25e48ad806a22b22e8c6f90ba11bde37b89c0937f004c4df511b8152659a512c4e71449444e05491b492f7004c4bd508b8f2a422a6f0c8011bc11d9e1508766a22307c49da510385465a9a135c6ef2dc50336066826a950720345414a038672280a87bc66f21b7004c2f54bf38b4e559a305c37d17e50e161c2860a88cf0f4c23350c99002578a7e9c3c33371396626f8e589d5b05449ae4a55900252da4cbc5f7132d28a61e890da9343191452a482184262082178d81f05e1255e00989a0927313c4afc4283a8fe28a408090f880a301440a690e3292610f40289451029a438ca7c86990d363ab4a4a96f91272109c29f82828ec302a43b0428392ae02a41414939a79a0534871843d29f21a64b7c805112721a6ca4a8ead28a2255c213828292af32a457a996919410a0e4b790c91fa60a0c4ab50f59ff63daa80ac0a92fc13fee5c28387303501460a690e330b201426c3c013135225f4310405180a2053440786370db64c0429d86991d5a64341b986750a7e1dd4be594bb2d72167cc5d90151b0e121c5648b1d15c20eec5a9485d8bde0e6c42e4e75a316466cc42903a80a364349808675029a438c32c8013087a10cc2138955102a53e40d486990d363ab4b7c90f529760a8c19a834123420e249e6951d2116264c0f581db1c9e15a487b8e750ade21c4028900305ae2b245958ae116a62d4463c8b469ceb14a4c9c8e7500a2400c16b8ffb1699400e67b8c15077a339a7fdcac916a62d443cb8b489ceb378c7fd82d71699014693a927d246e4a5c8018e7500a2426a87bcf6b015a15bc7fd8c46a1eb053421e94f90d36004c40a81a912aa6434871951d1186076cbaf83ad05fa0e5a864d10121be43248814fe186663f8483444659a4a345468f8465183d43ce16b97f69b9743ec7f291d723b247748d291db00f2372a878c32d065e423a877c01b2a39438e007941c98af00e4a0f41a38346315a86ecd8d1afa121c5a350d59fca47748eb91d923c224548ed50d1abee09a465a50cda202440c86f91052193190c878500980264022860c2ab03b65d7cb0d4cd999b20b5c58f50bda40643fc199905ca1774a3c93984e7212d21560f688549e070cbc18c911a989f3d1c6278f029cd70db4c0f816086d339ac1078368a16b15ac2b484f50b3d42be6c68bcf18820eec6c950abaca619925f7c4d917de4ac284fc2690555426600b8238a12b08c49965093849a499a4d6d81f1359315e0098c57075d423639c9696a1170bdc1d5508997aa2f0c5ed934f1705421e52f89a88eff203c3bf5085801e230a7b8cf711e894206933917f23b9414633682a887d71ce43fd83eaa07b48ac887824322e940ae7ff8cfd2a292f965c38bf9176255a45f250258fa2273e4e78596a02b36ac68f8d8d2ad2311a809c5870df5315e1348c570759130e39884c30e5538ce7198350a0235854baf942692870694014859b128540264be8656936b004c4da87732339213e6258db1109e35a2803c08d04e940167ef8f52978b50bc5e2944715093ff62d98ffc9fff5f942cd4ffd9d0615ec2be8c4c9b0f345c5e68d87077630fa7fdc56d26be15c27fcd5d52b22666a7fbd6d3035116be2d787f68c63203c318495d823a257278cc3bd08c93c060ae8f0084831a6cc4c415d82ba09041258f189feb26d436e4455811e11527f6c7b704713f8612190329fbf3c9411f8f0a994b32b46548b95111232927eec7912d693f6e4018709303250e27e8c78f0fed1f5667f85d1099d146e0a881f51732049c3ea851a9f9b3c0cc558f729f973da47bc824f1e053f262fb98c90ccd156e2ad85949f87561421386209f63278411b46d38fce1fc43694f97a34e47ac8b591e70c8647a217dc23505f600a204dc4d901353e0e3cd8eb89edf058401481e9022a0dc27b5d171242e46c49078643240d3cd62f895530c5d3c5e819916d310a45d2773c229295d15be2b78d9f1b1a15dc6234a49949255d2394c6eb0e513b462f8969f07e5) (ReplayFast.packedGroup 6 0x2c742458d1e8ecb1dbc3b249f592ba27d2413c8272431460e86b90d309c64b8a146c807051945c60ef83d4a1e7629c53c4b0f961e43cc5a751578caa09d486ace6d08d1404673699c10b35403e8938ac2928f66a4ad84349a512403c95290c525ae481492241598b5e151202dd2a309ae4aaa027d22b23de28348d9402f88660564ac5804f007a00bc213843902b24f4402890e3284201cc86a868d00aa0f5c14887eb0691013e01780a9087210f402d830d00a20ac45478caa805f109c21c843d02b24f44c97805b061a0144017820d007a455c34683d72b160f5415787e90fce1fac8719141009e50840ed81df135a251c23f8fc320223ffc54a8ffb242e464c911515782b2562c017803d2c6a01ca86ac9ad0fd20f5a017c30d00b60564213843d087200bc3a982b122e13f761d28fc7ac760c2a75cc26522ad290ea5893f50fa500be7e38eb9228a290c86a8fdd1fd200bc87f4fdd806e3f7286ad18307ee22c440e824f0c5e18148804fd5a692658cae84a439d723f5435795e8809f109c21c8433087a47847f291d723ba477c86a91d91f8e00c49df8605007a22bc45980731036248402784091486117433691a4a3172fdc1bd8d58a307093c87f4a259fde41a491591cf23fe06dc3d58a24a2f32d346c084891b4d452e269941882b30e4c0ac419d995606746544fd59552464254fd1b52c2929e62348e6d2c29216689a8b95180a452c093906882b310cc21c815886f30b6467a415980b6004c1bc927308060abc1588341279a0e248d0803d00a2056448695312e222bb40ff8ac327824704ac285b110b203143f3866d2b8e2a7c1d697dd297229e47ea82c3858649427eacd4b1b5a2f5c53e8da694f3091c8bb8fd71bc60b649f34159a79a016c15882af04b2109c186805121c65084cbc8fd522f205643078a78a2f3498472d9179165529e602a93cd0152004ca8195b102b2492cc5391f50fe61fac3f88cc307b61bec6a181eb03b6393c54a8a7905c62d448bcd1bb159129e653d8a791b5e31246d38d6727ce1a3c06e4fd5884e498c12391832336462c8bc8fd5240a40ea939c379015201441c493cd226a32b45ca8ca914fa32421bcc43306f147064c68ac28def18b465e43798026016c02891c108060ac401e91a106820e249e6843906f210e449f843d0dee109c9e6805b05620abc028926332f1499e3f987f10df62662931c0550026464cad88aad08fe11a4b0a9541133148160db88aca40347cc82d84e723c94706a289171887a016c186805122e10de6a98971115da07fc56185b110b20de44c651b59cda5a028b8ce8522e1465688698ab240145c689a8eb8a20727ac14250f595ea0b8c65540bb8176275275cd01722c53aae2ec863890bb478c82c84e723ad016e02d885d0d192a966c68b470916363a4b3d5313095099e10881192bee099c014485d8726016a413d1ad240a48748e59063232a47ac1f1885c81f32a948c8405b80b6562c02d953100a2553421c80f885870b6480140f98586514402d93c10fce0144a989103066a0fbc9e68341007a0834486838903fe0364b888aed01f221642d8898d12ce10cc13b86592bea571cbee898918be0b64801882698bf0b6435b90031bc64a524c4cda71b5e312478c8d6692cf26340288378927f45b48f546f7a4c647ba1bcd5c7015a30ac6248c4b170630fcbc78c468587016c0ff890d05864f043f3843900265c4407c80c511860eb417a806f13190b0e02d953122e1016e21e8427127e0f540ee81db07ae1f9c3f4992f27a2438c028805b282249d401e9421220626b41d7837880b7016c49f83d503be0f5c3f587e927a245048718051058600f4a1086f7135a259c24191b492cf109c1a4c47f23810b0e213893f24ce0f5c3f587e92282438c00982a912ce192c1a48c5f0bd60b0c31088c31312561202dc93f07aa07740ed83d70fce1fa4c9793d121c60144939803d284265e488189ad00b60ebc755941106f30de4c504eab887249cccbc805b127e0f5ca108051325e440c1ea81db0fce4f448a085290cee57d42ef8fff1d7243d4755527586a65bbc1a45273a4ce0aa4325893f229364bc8a442c3aa060a44161830a92cf499c154893f07ae1fa4871803b286226b44b3526780a224fc1f34d0d9a1a0b641718b18a4c73fbc83481b724cd34365bb82d71a193326be3948f120e210c448894924c61d7c5de8beb048e3322933d1ff239e48ac4569068a4cb523c483884310da094cc619263aeda573a930d26105b20b8c58b52619a160b5c5ba4b0f85b20b8c58784851625492e35186210fd265da920c99908fd47d64c182cea3d33fa4016905ca3234414c5591f89fbb00c47e24e5f901a54d249fc389127e259e4b3803d1cbd259e02893cd0c96438c8f49149101a0f6c0ef89671fba120c252957323693f7633d8fdd0c72183c52982cf0f22230a7eed1f53175259e40690e312ce46447ee51f5ab4e3f040708b2b15922d3489e8a7ca3d310e402893630c9609dc8a49191101a0f6c0ef81db061a10f421984273176458c8c995b108fe11ec3509010a32320348a094312b0a634c4b3950314c61eec1a8514980a219da49fc38921c6004c0289191007a5084cbc91a1066a4f34a408055127e016c8da8483238211fc55687eb0fe24524c2551c1a36a569cc9991931cb62cac8ddca7d1699))) (q (ReplayFast.packedGroup 6 0x2ab471e422b84560a2c204842710a200f403980552e6211fa428c22b051610242138e6b2b6201bc8a090e327a200bc0288b0f10a22044928805929a61c449a089e09cd756c422e91d71fca477c8ec80310be20fdc457881b2d3245a4c4d917108fd0a2e11593d100de00bc02888ab0cda64cc06c990315865d4406291890aa60a2a6e5d0d7230645f2397c6ef0e5d2ab62048aac961f46ec3b74aed8aa601ba3a2c05903c2534cc4d96310ba320347e8422b80de08ac2e8874515852abe4f286ea928f193455745d1845614fc576838f00a217444a387d495db4504115802f00a2372a115c22b279a00bca5d806f15da5c440ff85b115860314587422b80a208ac21385d1155b56c43eace5b169e0b6458645d1a79a2ab2115c43d0455130e9c3880d0f76294a115ce3d045610260658ac284574f3401784271c7a52348a095b108660e5c0378051045615140b4874f0a4a17443ea8aa50e5a092a115c02f2976109c71e95b1005e0e5c1b9806f00a208ac00995a70812130c80b82b10339130e3168da709862f5a204c6490cee203438d87bb133235ca115c4330232134c22e842724be569c3b790bd13ea46941fc835f0c5a189c4578fe119e6206c88090df0456102271ed3cd005e52ec5568ac3018a01bc587c0510cda154c14282ad318d2ab602888ab9da245e2125c24b31e5211e13b91028e8b1d1489347d5ab621f5429247458c9a1944468424b8aaa4e0209ec555099504668f4803500623eb2075c24b160d01be037813d278e014421e80eb005e424ca5d81188d670bec5eb439d99ae0b646904119b1760464158406f80de00bca5d42fb9b4e36bc1dd8c4882334f1ca6995312c6101be09e839d2e861f9c3f48cbb32064f4456180c5087a03ac21393c700de01ac5769711086600bc455820f29a60becac291c10bb2617c73581190e561514b57856b0a224f442cd439da79a04f4028843d01d6109cb7a93c7086600bc05498c72a620ac4b1894d30e8a1dd40bbd61f0ced04f621e80eb027a05dc1ce942123310e7621e824b01d505de09e843d01d605dc5839421210105de9e6802f2976109c71e8177027a4504028843d01d600bcc5d9431155a0e5c1af98bb108e0e7417186b30cb21ac45648b4d2a5a5e14baa4aad8eea0e3c921940b0bb259b21cec84705c62b245a68b45100a0e74bac913d071e2caa423d0f51b4e2d3c72d9503108e1dd41c783032485211e5eb83971b5a0d7cbfa9243120e1bf426197d882ef014421e80eb005e45d209ec051087a03ac213802f02ee0dcc9e8813d161e09441c1838116b206bc29d80e105c65ae44698fbc82ef014421e80eb084e05dc9e8813d1da2211a0bbc051087a03ac0bb803d00e62ab476893cd108d3b469cd97c5169d2c3e565847d1301245615890f4908f369c1718b4c82ef4f34028802f087a03ac2138e3d22ea4504219884702ee1d4c29d85330eea0e3c3a2940b0bb21804b3693ff216e445435b824d20523b42423c4332d7250c4284874482ef0e5c48a86fd16b243d48c99933161e1d74a81894d0a2e211c0bb912f223a44e248ac74506be464c85b4745a1ce03847e040eb81d60dcc3a292192b16093c8829421049245ba3a2c0eb06e6109c09e93d1005e01443a299032ea264ca3a2c0eb06e6109c09e93d1005e01444c08381326504f623d874508f103ae017843301d648647f591f9241a47742f8803107ee01ec45c882b027a03649e38ac3013a031413b93db155256a44b7413d805e52ec21980f9805e441407c813d072e14ec3ba96b9042e29c209ed105317650c41af90630636472a075c433084e04f40758915279a109c0ff96f5005e0144c999531302216ee68b83b10c5a369c6c18daf0b76130e40181f50c5a1bf4af28d990a52459ca95917681d704f4ac593cd027a07fcc08802f072e130c08e802f297604f456180c5278e01bc03584272dea014400980eb2ba21514284850332660ec468b815b2a6258c47f794d30e0a40f27f7cde11b5615c48af44c3805e52ec09e8051158601bc5769711084e5bd41d88d17002626347f7953109853fbeb7a91a50c5a360c90587052a6236ba68bcd171a42121468f4dcb886614ec29987752e0a52ec9394915a3fe3fbc9089209122a48a209ec427086600bc02894bb027a4f448ef90fb1fca476c8ec8dcb23ae17ccaab845f115e206cb4c91692862634c82c847921c2260209ec02f297645042198051027a14fc29d85330eea5c149394d358662443a4c0cd353252260209ed155228200bc09e5155a79a00bc21380511c7a1dbcc99919324224824834845f024a30fa125c2510496455288cc319065e44628afc17703ea60a2873c0a921ca439c7e0890100f6457caab5273954a498c3b751a5a34a442a931d381099a27d28b1ce7322c54496ca0867694e347e4882921d14e2418a870c32d23a90bee107958505f60db2849c0a921c13a66009897899bb3a6487e4b07a1264492565cacb05ae0b8c66e4acb964a0b6458341af95a606bc565513fa04e4564c42913e83cf11ec23c95b103be079c1cf50f5815243d28bacd2105c62c727f0c76f04863f848ba52518ede0dd41c09389176d492e642838117294816831833324392a76329864f153946ee1c195a6a36b52e433d4bad86fa2eb28d2d069066648aa8cdcac917ae122c5ea476f9a42) (q (ReplayFast.packedGroup 6 0x28dc5314afb8b0e15aa56ccad915f6402c80650718d222c42837c51f0fed3e0e9b295410cda06ac73682f51f0540f624b9404a0533ff4cd38daaa02f405c195831320e1405e85083112479403eafb879b19fd113622685969fdf00d4774427984f23f860708ecc9fa320244ab86d89f873d1c1228f1a9f83043452e4f978a462bb27b7c51f14d13db64be86d89e0349b493887ad24d5279e9fc89e701d13b468f991f10f5247b2765c09121e539ce018933e9cd7190499f408b8116116271ed34b07ed351eba88baf07062f6269ac5030b3d34b640196b09a575fcc6544d1786320cc483742d183ee07c455e406f80de0b42687c7371a8d198e2fb8663277d332601481e303ca019a62fd6050471315e38d85ea97df296c0554bc58086088a01fcec7007e3d425cfcc4101322d1a53ec37d176d26ee97889bb14fa47ca1bac38306ea3262347c68f22210b4e6509761296a29520aec2d31e02057488b4b939d963db2161c2c3173e0df45c94bad94a617aa5c7c74906dd2c3e2e88468960f0dec6a646158c2a6542576c7f70c361d420d6c017035a1eda566cf571dfa0a7476342e983e60ba2561c37d17751f5e34487d6955b5d445cf838317212a6e3449732951f0324c0a4a87959a448253ec32921f9292e088830893774bc48ea406faea20e0c03749a5876a0f0c6bd498b933211e24c4c5010b3d25b66318aeb0916319a268c59b09a214424a2ca5d06e1250e1979850922b2a6c8994859afee2c3232bd2a53156454a328cd6929aa368a2ddd8ab22a2136c8ac43dda5a2470c96289f7248904ae09581291705070ecd281c2850318b412d41918f821eec6b940f188fa508a017c43d005d01ce0d2856a809f06bc245996a805f01cc027802f01e26042035c1910ca1013e219804f00d60e5c14042d1922a348a0b5c45d2d3101ae027802f007205ac168842700e60534079806b01e203b40528a87002625fc0b08113022216b40f48aad07ba54c4ac593cd06e615144a194bb2c3e19dc2dd86b3218e5d5418d824d331916ee68b8d1a85a305ac13b804f005e00e4039814d01e601ac07880ed014a2a1ca9880132b164f349e0897f02c20dcc3f487eb022216b47b7871105a2109ca5d865722c616ecc994827a0b647cc18f91c68caf418c8c891eb065a44121d8cd35203505ae0b5958b128905ae0b5802f128a599c01780ed01e203cc3b0896d050505ae027802f128a03c40768a87002600bc027894500d60894a98953d2cce00bc01c80f1029a00a40428a5b10b2444c1b091351ce5013e039958b009e00bc03980ed01e201ac0a68039066e0d140098389121a54c41ed898b149656143f487e70fd625fc01489bb027e296c4d2816b0cfe2e3c32b42c3870e0dec64c404f809e0a06ac58072809f00bc03980f3009e03b4078806b061a00e41b98281104e02941c493c1121a54c49e687f90fd21f9c3f580132b0a3f0c4bf81131586151426982c323421c7c2f5863b015243948768a8f1f910b0e009897f0222044c05283511286144415083af0ada053443182c31b5a2f5c1d88da692cf00d4a3e4863982a0b64624482780e6013c4868282876307b46644283829a424a140c02f00e603cc027842701da03c4035814d0cb2509414082a5002625fc089811112ce46042e4962507124f048ad9531279a0fbc8bf87e7232e382cc5d8c5f13110a06ccc8072809f01ccac580732a62243401780ed01e201ac079830d00720e24ac28a7d04ee02949e693c100261fa43f387eb12fe044c0888ac30502013c8d082ab21e6465c8b9919510c64634141404f94fa09dc017807301e203b4035801312fe04440799531121a0e24ac293cd27821f9c3f5811300721fa40528ac305024e041a882a1009e085437d87f906e6053418691670a22109c7e1856d0b9217ac31d882707622bb4c99404fa452013c8e74aeda2ee18b40f692651b4d0a06009897f029a0c34a1282a52c6257d4168919708320a02561c163084e149253ec073005e01aca988389279a54f456191a10026599c01780f100d6053401c80291c5226942908529270235145e78d911b1a459c53e4ac3805e0c34b338013005e053401c8029010a2162556c4272ba12166889885895530dec6b04a85971e25c2431d0ff20ba47dc43191fc850762ac80d910903760a0a039c02f0072581403949cf915662ea4a2cc57005d0a068b58f971ed6433414091a9235646bc4a291a28287292c0a14947978a2a142728bee922b0e1c5d646518ca22f3a428d05d09aa41923a2d7070bbe651a328cd2b1a1e5e446964115a0d248ac18f91ce8223045408881e8805f10e4017422b8c5a4324bb040f9928e1162037c375177d0146196831b238d00be219802f297608ac028806f278e03e41589092881319343288769297101be204942121c603e40378051314e1f52204c0f90456014448a422b84560dcc0378649229108ae0378649201e00bca5d80f90456102421e8b06881310f407c90e3005e52ec115806f00a21024b05874521d1102621390e32b62154a07cc40901f24f1c06c822b23f201bc01794bb1fd600c48828851105622e4b8948519fd62aa4158961913d646b2204c0f9158603142048aec81f308ac07c91dd005e52ec882843d049e486207cc02f297608ac21e80f88517273c2cf422b886610f4115842700a2) (ReplayFast.packedGroup 6 0x2b1e5628acf158e55ba5d8c4831a352d6e53282969673560c6704b01958a1cec56744c592f6129424180f1101a0f6c0ed81eb0ce6004c32c8373028210844d387f113321a8423898330ada165c2b584a7196a1314ce085450ea65f245808b391b1a27ee5ad915d13f62f525adcae7165e2d7c7568ad096732ec468c4b018dbe1a042db8907176631ec5e78b39160244047a34b3995c62ce45558b5b076a5eca63dc5b7120e239c340814118f62c047a386bf11a644b42744b0185c60b5c6808b0119c931ee0a08aab18f613a2896c31920ad31ee77483191dc92ece56586bf11a62eca4d3c80d07b6077c0ee8013222e269c2a297c9181e113c0a949a7901a314c2928f6f0ba2269a4bdc4a501e220341ed81df03ba004cc98838912f644b44cc9833313213b463d915f866a5dca896c80d07b607740ef80f132620e244bd84210a520c3424181eb06e6445c12182a9275e0cd42278523225a1d2c14b512d89a61e7c32c856d09da030c58b4f1790061d6a58bcb171e2e4984880912c9e2f3c5c866515d85c60b5c6824f178b6e246c514cd3119e636646d08d4b017228a258bd15d0d7242b478b8b1704522cca35ccb1316de1a2435c515da4c242b458982d916dd42b62da89071236210c5b094cd15a52c3e5738abd2b962b7a227c237046a187400b85d12c15090e88b8243089e11a24bdc4a5101a19cc00984210a8a314c292897b222e174453489a7803e582a4bdc013133260ccc4c86f92159090e587911681e320341ed81df03b6090c15294b105921294b12843f22ba03c2121c80d07b6077c0ed8013048625ec21f8529134e508c8af82c8934f52c423e840f04c66564c1a89c292f71294352842122aa148e2e8844f8b221d2a121c44f101a0f6c0ef81db0ce6004c0a0897b087e269c455824305460b3416487f10a46508a121c43f002609dc154866d122a45742a280f10ea647d436f8242a2bb104c16f8f02934f6404352840f181e15124bdc80d0ce6004c25286a5084245542e8876b18a61512227d50300260e248ae844f094a10fc29489a712f6457e1519772889f52c4ab982a32616455422785911c6545761c4880d32620f6c0ef81db0ce6004c8ae84a5087e269c2a2997705921474c19866d05b9457640695730d4a4c2c8aa854518a61742167d3a5059d456e771831b1e8545661268f0498bf58c462f5157a3f6480c26b91fc81e303c421f5155a96211a43e944d9b1d61364c784cff806a3b72500c5711401036e06d8cff21f20c6488740d3ac62129488b80d30471454e88798ab2405269e4d39423218e148e9d18522889f084419b813b026a140c27989dd30661d2c240912108d2113c014823322ad45463ba962ea18f1eec3e0871d218d45260f29116a27f0d7cb0e5139862e014487c44d183ca076c29484d08ecb58b4b1887652249344ec1198450212042c6c54aaf8f822abc3964bb3976660346895135841a58c4afa82e1152944ce23d847901a64f4a865c24d315925ee89b897aa177138c2709324a12f425c83c83312491425e18b8319219525ee4bd85d906952c7e85d928f246a425c18f8b1ea25b209c8f9905b0e2a4792890c9c312e21bea88ec0ad1a614466b3485fca22f56742525115ac864fa40848370a2073b8c7a48f43115a3d62880cec71e923d0c7ac80310632504a879c59b1ea5176e2ed82cc8ecb1d9439550ed9b5e31241de8d669ab333fc6ac4f81a27251fc93b4a219e1251fc7c0405daeea08d4c4c805d0901274662683b7187112264ee8480835f06bc5ef848917e9008e87280231ac227445ff857f1715008e87681f514425d84011891b1aa543b616885bd181a246c5f550e987860ed46b54b798afe2de2873d52d21cb37843ff88051bc9277606789dc88cb351423250e19b2a4332683c9152d5e341a86fd6890cad435ec198f030ba2103c23c90cf88fe033cb0541fba86a07ea6d1c3b51acd36562b98bd31b2a4b646d150cd969a369c5ea8d97339236a2864d67f06a125ce3f586208e971fa44b94417882e1d2a863c9e1138542f60f9979a9a0f341cbf5508194ca31eca774ef99e563c748968ef89ac330d46b083bd1a7d3c368408f0c9a1f1a243168d0ea16f35a462583bd1b61343e6878931900224c471d46b9965e1ae45b845238a46147420986fb138542b63e287bf0ce616fc21084a50a8a165c85b8c530df642b285bc4c50a3e42b64e189990c41409e52986389e07004c77fc9710f990a5e00982968bfb05841b842978f9a1fc414b45f3920217f42f992b8950b1fc45424cff862a0cbc7b346f594b2500a1d4d36519fe0eac1d486f52f1939d63169382923718b486445bb801a246a02dc6570b76016a62acaa5182d154662a85509ab33c4418c8efe9a8b349460f83bd1a2926463398991032134c68bb8c1515c23124b3a8c469a231c6c3dd861b138531966d88d4f17b636bc5a999211b5526864d08676987731941db8c3a9a0f4464c094c559e06457418a924e98a71fbc3f985ae953733b46c68d8f22ce2a6a1c5c38b005d305e6768b471a8a3644c7f8d8e92b331546298c2d182e63fc57149439ab2341cb798958848744fc73a98ab04864a9a48ac94312292ec66888d3117623094756c73d1d59250e4a191590662409a840d8ab1f0d403671e8666a0174b7c95790cf09b642b251bc653074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4009865906e6120c2528775084203c42ec86a113c2188420b91f50322269c88b87330e4e14242788441028e581c0da8279015a0b548ae838485ab120c0da82d51b2a15cc0928bd284f3310c6258b83143e311a0dacd1f0fae2c72078c6731386315c37686e93141008e32c80f12c5a09e415186773096191c46880232a060fbc9b295132c86166c268978d128e2a9454d8bce804703c433b8023087e06d4294840d0a3a22ac2cf8e0b069715bc7c841b584f203c4011843f309619dc32388d10a8a4ebcafa962d2c620d2c1c48223001a004420c81b5263d0d2e151963106964ebcc2586770c8e2344afa82a7002619641cb821b0a3622ac20884510052465c88e90cd18ca34c472d8f19166d146e32c90cd18ca34c478c8ce71ad234e459b98ff1acd131e87489d084f3008c21f82792a060c26bba977284f3008c21f80f12c5a09dc184838904f214a4206851d115605042cf8947098d09e6bb98309071e008c2a284d3071210fc078962d04ee0dcc1af9137054a131c3b795a701b6070c08e94690aa2146c6ac82788a374334ae192d916422b945b28a731675131e6838f9331810c2601180d3887e4c2cbb9402381e2008c1c4838f01a60a8c9d786772bea612c18491492a250c26b1884a5054652c4111800d04720044b1683092fd2088c008962d0cee191cc2595f50a8a445c0dac1e5226a3ffcabe40d380461294078962d2c62034ca8181b5081a14a4ae8977306be08e47369886836b034ca81802301e258b4b189773071e0e241af82391cda404400c8a351515034ebb980f12c62034c11c8c5f002e230a069c02306be03c41c78389094a004c13b94b10d4a55ec152826301a6103429495d122aa05042638cda81a71294a588259090619641b980d3036a0b8c7a380db1a8906d63598d451f99067e2a885c681a7067c0e1811d1a6a154486690e72b85008e252848301e258b4b1880230a6614a41cb81b5054e0a8c9d783350cee57d4c2594b10c8e034c88b81e529c63ffc2b786170d0202b4c798958836b14cc1cb892f0a52129428d85bb11b208eca6f81b4804703c401183970ef61dac535867693f7251c8574023804627ec151833507dd27ee0789631004624bea81891b846e5dca47ac59b21911a9eafa9116804764c407896312c5a129424180130cb20dcc011851b054e0a8c19a95f5309652c4069911703ca44d4170911d0d4e15c48ae86b88d4f185c340c2471f3d185e8c7919f22f640fc7eb88ac8a370d44185801f0032591411d81b5aae6230a011d9310a8a134c252848301e258c41b9811d1a6a0d0401182370a35008e18682770cb252c4ab98259044e171c30b802303de07dc0f98b8680470c3455d892f0c5a3e0401181b515cd185e18686170d023d1c63287ad22a51a061868fcd05c643b230bcabb1bc224bc48d85bd2199171e7c2947f1e15146e1a097728487090c7d1909b063241f223ac2a300262ee41f781a3060d090e7d18331063e48da0cfcb2716462b74cc78b1a81e319cc0788243087e23d430b86a708224f4c514824311ea60cc078843f0ce65e542008617002653bc353841108ea4f4c56394690ada1fc434087f3101a0f6c0ed8373033e5f2429d85970ad6129c65a85c70ede146c4fd8aa48a372bb42458aa51892366428d8bd695db2d1c5648b490a362b822e3c5c7212e2b2c8b645c79e8e09e458f419f901a0f6c0ee81db03d619641b98545072e60d41b882fd219a171c3b7819f098a122c6d18d30833f569c0cf862d1a622cdcab28b4a958f60cc33980130fe664c42a284ed22be420247ac243087e03c440683db03ba19cc009977512f623d45768397158e303c153840f139d2bb6406838f0e9235cc1b8854514ca1e443c596af267a1442563c013072e14ec3b58c0f11a2529453285d10bb2103c3c8856f060a22ac1a448f5802619cc4068243087e03c4bba897b11ea28a6153977292f72a142d748f5871264c412180f106e64334c9885450a4623d44bd95a7091628a24bdd9310a8a148c21f880d07b607ac4bd8f911a6236540dc81bb200125ee2a284d3061a5dd43cf86590ada1efc2818aed0dbe1bcc58b48f5b26210fc200880d07b607ac4bd856d14ca23d439995a7100616e448388ef12922c043af92ef0c5a2d824bdc80d0cb23c0c2078b4515922d44bb78b4e91eb151432c856d0f7e140c57686f3215a49848b68f468faf348466b82db0fad131613c8f46848703c412182a72c0a13143c4d3d32ee5131640683db048603c40ef84c50a46581c88b44c58ce610844d34243894a120c078880d07b6076c0f580130cb20dcc4bd84c50a52090c3f9868113321a84c1998350ada13b429d9121072e0bf486685c78b6e1e242e392610d7e36b22e3c5b7121224cc4838843100623d45638b2d0b8e5c9462d4b3985ae306a596c80316822cb2563c91b0b6d23d648d819f95d22da45b0819f167d1e26691891b1a41090e262897b0a4620341ed81df222e090cb0582a90ca3003c111438596262d9c5978b5f16de2cf45b8878910021a24ac042d5890616dc4838903121222444a4889911ea24cc5d88ac70ca2200c78b8b6b05aa2ce41c292d9024a0cc4618937718512ce659c8d5296d7200c5968ba52b062d065f88b89033e2f1a596cbeb2b062e9a563cac7165a2daca6a8b40965b0b54596973f15bd) (q (ReplayFast.packedGroup 6 0x10acc3484ef1c160a4c1ee857127ce3d3c17186b883f706f4c2595f5279a0f540ef81fb090625b20fdc41b037a57d415383d503b6077c33b8647304200bc186984b279a07eca0c90b51582134c2cd8e4d09de38e47fd8f9083f7106c0de95f5054e0f540ed81df2c6258b400a9821005e612caa693cd0026263c88b82e103f644748cc8f70931f106c0de96312c5a0f540ef801507ae1fa40ee9821005e612cafa954d279a0cec1b68237222e3dc48cc8f4e883706f4aa693cd162a28a4afa86773096192c15496452c0a0114055898f0836020462f931f139d2c560de954d25ba2c3a0ded3cd037a64ba587c02f149113460c5802e82bb2924a1a815c852f134414b4acb864e0c8419490a0958f405c91744d189a241b419191f289a30c94195905a852f47548f1833120b106f60de8a2927be06f44068abb14520a5c3b784d103861efc813843309fe0ffc006801112025dca48ac11106050a5e0de880d1576004c5148ac7071a10ac219841d0862245414b8acb1e9d0a5e3398749052e299427f89830a8a325c2cb42979e0608c414b4ac7837a27dea858396837b4f341c48391061a2aec5148b1509a227dc15382a3066a06f4a0c49f7901a1f341c4839114520d44a2f9141158d13463a5880d0906435c45541bd89de134cc19880d07b6077c166874b0ba209dc21590d72b420a4c4fb926107ba06f42688b0e958f20343a598330ba21f34541867306a2517cafb801f2c8a10ac218845921ae22ac7c98ac722092c561c4880d0ce62aec0098a290f7e2c5cc5c84f506a256fc2668cb50b5e1a8c58a4b17901a0e443398013145213fc20e854518a6614c2924b158c1e6264bb94b018026007c00c82f92c8a0bd463b91f511852bb6ba48daa95cb004402498708c8749f494191bd0c86461256bc40f0d4211e2569c4312ee526f629d856f086610747c88479115512260099197091222aa068c6772c6258b44de80d10029130600f811b0982116202ed30b0fa6017223ec47d2eea44ca563d063242e48347f5920501364852244c9dd13324c7a20dc0130836122425249f795824c7c455921d2396483490a91ad063227da560c41b16292aee7268a289537004cb1695f5131622aa545c011120359b42ec9670873f0e7c24045f38be624048a385ef228529ce008830a94af4f342cf4a5393ba11fa515c1a515f5054e0a98e989453008c510c195005d1e56038802e860f0fbc1d78795060d068ebaf940d0346332250fc4f72bf1008e9e68022941748748fc8a0b242923560708ece904323541e1882093a32b4c16c8ac092631cdc49849a796462c9c56e8f191635269620688aa92b3256455e49a19eea3d3c77c898d847e3c2232bc2fd2231079eb0a81e68047195c4d080228caf008c13b950b2a6220341ed81db03ba195c15382a52c8a4fdc3be898d286a18e4307861114ca10dc86b88ab134a0e5c52e8d5a934b5914186838914c60d44a6f88d909a6288232bc80d2a62008c4c6877d286a18e43078eab0c22294ccbb84370ba2299486b8d310cae4ebca1941bd837606f47db4657aa6234c445587912a1609dc461801f0cae341c86f465791560dcc18683890cae517c2b783510a520474870498d8f7639124b6d31f115525665758ae7211a2b7a011d3cd004524bec168b652e7e2b5a140c96d1bc20a0446a81f3125e122cbd78c58925f07ccbd78c5a91ab2e1c2458b8890432fe42458bfc8faf31745c58c6b18c60544bff477b82521a04850476591aa2b52359c9a518d60edc61e468198760ed4c2a451b986a2e2c635980318c513461718b3888eb091c795428195ca2af41408ae888a32f3c62895cb18590e1617b88c2869738cc36190c885ab63cc6e5824d183909e67a98f0d009b09347854023804654c49e096310fd601341c68279054e0a94a64891a84f3004c0119531009a0e441c6962d2c6219649b6972d0696031406585532ee611d429e913505c215bc7bb84c708c9013601193c10fce1fa4a98962d2c62610c13c804d054e0a8c9b7936d2e8a5cb406383af072e088c11c801120a90136011827930860b541cb97730046013415280132a621d9432c835f036b0fbc044c1c308c90136154804d26de4db40da864b0112031c4108274869707fc9b7972d14ad0b5613c80232a6258c416a81411a264e1216ac023308606d4167ca2b2ee506d69b781b484f30e240119531121a4f043f39843002619641b98279054e0a8c19a821b26da57d41f7898d232e5f74167852906963ddc6f1981b05aa4f9a1a5d0b721da400c16ac2d91a1d0b3e2b78f77216e43b4801862d05b2488a13cc389004654c4b18890d123506d69e087e705524db4b96864b01125e1a078c2392ee5008e01194670fd61f9c009950b07221d94b18838d1e0e14f40c6853501e210fc98582cf0b3e58b4afa97a30992251c62a40f18a6a14f4a8594670fce3c1c21084a5090657d42cf962d0fa65e8c98e8947182d008e009802301e206d433b87650c960ce499141b580261eec3e099c107b61bbc19c81db03ba077c4e193f713c2186c15182a50eea4cc4033804d10420e5a078c023002603c433b87652bea192c1a1838901a61294a58805d2ee503c601180130f8e1f041ed81db01e210fc68887750a8a103428e88ab028e0d2a078c0230f820f6c0ef81dd03b607ac3dd87c70ce6) (ReplayFast.packedGroup 6 0x19640cf813b05460fbca59892f08ca131c41382d71bd524be01789a70ef71d94570892f169904ee01782a9038619b4691877b0a22129ca19813a8ef733f4232419f8a7a00bc29b84d30a065264279824b08ae15941158a01033d154636786c70842361a20ac59b1c9e404a16acf91026b04d47a9422b943a15420c9c789045626f40c9951c84872f744a2422b84861e2416a89bd074e54740ef82a329665064a1293cd0b3e05040ee81db102a00bc1b98659002615145438955087e0ebc28e89fb0455090e3c486cd0d8e26f41d3951d03be0b5415194b3283250949e6859f0282004c33883970e92205401786590842361c1f7822b0486373c7418ffd0e121dec4d2422b8b3e08ac4d3943305ae304216ac9bd074e4f343c4951d03ba004c1cb82d5102a00bc2a28a8729f206a420a869b07fe107400693d328792a1e31984250d8a421a20ac81512aa53e421f861b0d36105407842d58f121b3436389bd074e4f342cf81412a3a077c0ee80130ce20e5c3a48815005e151421584211b0e297c0e189a9149e42547a982d519b126f6c868789874e008a388d21f09b6489a1d3c53b0d1a1df41d3868d0cea28a41ff800d1e0e00bc40394192f921c443f88c772ee51c4634683a70cea28a400986730e7e10741ff800f001a4f34403842b16b629942e8871113790e9e54386710c6e203c2a1802f074e50641ff842b001a255436d8c7f0f110e9e54386370a8600bca8e99312f92076c0ef83a70546509411194b3001a0044a38830715663344a7c4ab38606203c29f859f0a86050401785330d8e37e44a38e830c2e50cca1543a7950e18dc2a197c9005e034cc988a870ce2004c40786370a8654740ef97c9005e14fc39f86c70fee0e9c557c2a52c0a25a4bb943a78b3e00bc13b82a9155e3a0c1d3819e955f05040178947238a372c80790ca85ab372c16a8a9b849a3b72543c68d14524bacc9893df22760aa2527cd1f1a3215ec69243a7874e29ba523c8d929bd25d63968975155e1514376985a9437103c9204a118a16588a506c3bd1ac5225e33788969417286c57649e9841e431a4e7c08d1fb91a861448a0c8c9f43ac01744178d42105a318c5b321c917762ee863083f7193c0fd49b18422293a4d2c14117c9263e1e18a1090b70f8c42d496f90123a324b6c8151cad225e1078ab28f8b076c52347b1810e27a20b9c0a902e51e5e0fa87968e8f0f445f9446387c6118a35cc8071d4d15e66678cc70af2302a17cc98b08f60be44ee465da3fa419c45691cc88231044529457187ae662c1ea452387de0cd41eb87b107a912261eb83d50fd6536a227c2930b79106e406865c86130c2421f42f585ea4ce476342f5a1fa43fc887910921f21eb427086e313610b7e6448c21078a34ba163cc8f180615fc645424b801e5b1a115c0ad31e6308209dcc23184a22245bf413581c23b5202dc7470df614943f39852804708ac011867f27f64f341258e4d004646d473d82f5045619fc09a8545015e2364a08843f08361ae402d844f12de2a0cb5a405b942e3934a08843f2bb639ec186805b1c9a504421f867f101a5c6c16f405b80b6328a09ac24b1c9a008c73d82f5045619fc009813b026a13cc2819833058e43d4244830d0cfe1e7c2b842c78456008c33f824b0a0660cc2918a83015e14a42698e4d1cf6582c9fa90e302720c3416346b9934a15122b8ca0b2209122645589dd263d113e50b95db015e140cb6588d90a8a106c460840d2d6a22ac4b7441b91b21514206855285eb4f3401191b5049639ec252867f0456653c21c842105ea1f4c35c992e85eb108421c8023236a092c73d84a50cfe08ac238992f066e0e24140844f2ee50b1e2e3939121990a068aa8e6d1485092e9e68023236a1224115994f142e19fc009824b27ae514433d97bd12e21924140843f101a0e2416387cc8503397c88b424b80461224115994f142e19fc009824b26c625c440683890f9a13fc1ff8c7315c9092e1158023236a12241258389005e034a125c22b06a2008c8da8489329e285c33f848308721084252841b101a0e242b885450f8a1a948aa957314861f4c11382f51ede092c7778280849702bc1258ca3173e3b1a3e2c023329e08ac8da843909121ae61c4891a8ae314a43a883dd0fe21a94286cfb12ee5106e25284390456008c8da8489329e0e24a58891a87bb28dc3fb42c78f8a1efc7cb8a648457008c33f950b004608ac8da8489072e19fc0a08537291a28d4009994f101a106c50b94690a521d2c54182c72d5e0f6c0ee837107ba08e2244c02307cd106e2868efe87bb290c210956c858f1294a48422b804608aca85867e84574f3401191b5043e02bc32c82c70ede08ac9b181388457348c556822a85a30d7cbb9422b9722322c1158c8c858f070c068839706be00bcbb9429383ea0b42140c0a9179e32e46498897197907ee1639814837b036c64240d181a22b2c0de8ab9204106f619283232061034654390f122560cc480f406f8fd2314a011c1bd2c6258b4aa6841b054619dc32380d127be088ca5d8023001a00441ea83d725ba076c0ef87e9075e0054bb4823900de3dc2068c1bd083619dc32395f505460a9cb1693cd04ee004c1869821043600bc0fd837314522aec1c4833501a20a4c24188ab09122a6c206840128660a02149d41909a600bc33b95f50cb2))) (q (ReplayFast.packedGroup 6 0xf6a0b7c7bb0ce62ac43e0839713d226fccbb413781a6542c069992f00b61dd4009805b01a619cc09b816f0cea28a43e08389279a0f6c0ee850512e905be33a8a29072e0ce439399c125d642141ff413781a664bc02d80d30cea28a4282941881a704dc02d80d302ee14ec892415da5d650641544137826e034c02d99312c5d04de29e805b0e4a04dc069802f02de0a9c0ae416f80b6140429e802f02de14dc28485050e3e1c9406996312a9a26c45c694331a6105be29b813701a605ba0c9c7e912e505bec2591710d4d04de02d80d3145214148a840d3b21a016c06983452caa016c28480d380b6034c0b787730d961b1409b416f81a6016cb2a8a2100b61dd4069805b0e561ba40e080130a0a14a429e8397033e581423240d380b6004c06986330d961b1437589a881a728849e680d28277247cafc8afa81a7016c19c80d3027625541d681db2a3904ee02d8013038226a409d8775123d04ee02d80d3067239b41a1830d00b609dc28280e58b36090a069c05b06865474c988389102a076c1ac867100b61b1c24b872901a6004c27889890aca0a94bb940d3a716414202dc3a700b619d401140a3affa3d4a02dc05b0276028c017818b032a0d4a051c64f00b74f34009878901ca18cc4d486c50d9a04ec069942505460e9c32c8357211610c421286330c461854c868341066a028c23085450fda016a051d90d06e64d54009853d0a5254744b681eb03be15b420a8efb0e66028c262816f22da3cb45208193220635946d58bd51a920e6c2574193890e5a5c5e6416f85ae400a051c95902de29040518b5f16262cbc1f58b728147104c40180a3291d039609d80d305464f3429183570f1204ec069942505460e9c00983850a7a5474c8681df06e60d0419a94b301ca094ca198193090653e434c89932fee13bc1d141938a36064c16b8f4f0856440a0c9c1931831094e072878901a604eca12990d068250cc57040e58f12034c1518659074e04eca128357070a54740ef94b3321a0cd41a0837303d62054294853d042a004c2b698690b362654a7c8483092e10840b780e51b52094c60c83a385ae440a129c8931b2e33c46c08d651b563524348819b0f0e1fec3a340e5802616dc484816701ca146c0c982d72a09064e5be95cb18250396481939901ca36146a6891319e903964848167120e25244018253044e064c399875f048e03947a381b71dc5094e1298cdf2b962e92129c90710da0b5c129416f82de2d7c5b88b1315ce2cf45688b7316aa1cdc0a8819b0f0e1fec233416f8b6e241c448816f08260e8c1148b0b1e322c621d1c3a32baa34f4567441396523c6459a43a396c634f4599416f8a362b7c55e816f15b50e16a0c859f2a3a64341c881df06e60d04a5981b51d063ff4c79943318320b5c57341b58a8a50cc0da8483026a10fc571851d1ddd06d628d81b508a10d5e09d99ab0f1106d67d18ef109ce3e12069c13b0f12004c0da80d30c661b2c3628e931351034e06985290a6e04ec0da83510f12004c1ab82f712fa53e424b842b08250d5e09d81b506a61e241c4881506ae10ac1acd4f912aa1a6c28643578f1220540698529027606d41a8801306ae53e40cf81a90d36005cb02838486af1e240698537027606d41a983891c6615b41a8951d03be07ac40a85290a7a0b941b983a70cb2004c24186c70842298c3799645160226a415487ef0f02188412c82270aa20d5c6d58da90ff6667c6b243578b6e241c481889111320d641d18bcb1a82572c1ab43a383360e8a1acd4fd0ffe0d5c1ac8bb52e4a34ea1abcd3f06ae2f222a8c7d70aa231645c38c3302a2564c1ac45518b6a200c4838905112224ac1ac8c29186e30bc5c087972a45104e7c188f4854b19c436786c71d2626a43ce89e081a704ec0da835106a61e2433883a7002654741c48391279a20540ee854500de2a1c20982f70df20a9406944138ce201bc4d4897d082616bc807852481a71514afb85250842034a168c87f05810a9620e8524836b04ec3c48671074e004c08e8e4d2a3a64341c48391279a20540f581db03be0dcc19b8d35036a13cc4c982d10c661b342128bdd13523bec9be8551054a18542c3ca1d2009154613b82a904b2350c2a89977044e28747c882d51482398c5644551846e2684802885914822e141148e6285a304ec3c4990d066e004c4c9951d03be076c9e68389061a53e424b8aaf04ee0aa433685650487287413c41b58f12643409d839100262054a8e81dd074e4f342a28a871a6a0e24726830d04ee06d47418278836b09e46e78ffd17aa36ac6a48c79188d064e3fb86210b0d04ee0c98789074e004c29e802f321a0e5c09d81b527be10c427794f905a2264a0dac13b00261e2433881930a7a0e9cc8683970e9254740ef81dd03b620540178529036a0a94b0296452966067ca6786c5048506d633887490a7a00bc2948537036a119431986c5149a26a42c3859b12d9119640a843f29f206a40cf869b001a005c03282230cae230a0dad51d03b6205429e802f0a5214dc33886590a06526451a819f0c661b145ee8a4d0b0e3f041158464833f10fc97494f88277004c3c48671032614f41d3990d072e1d2429b86590d9a154409d82a7054a61140da413b80261e2433881930a7a0e9cc8683970e92547436685510856125c241837303be076c294853704ee) (q (ReplayFast.packedGroup 6 0x54749fe86950d3225f44ca81db26fa090c2f38453143a3daa0d1c015036610dc00981a3038323cc15889192a3a1a54860897c834700540d984370c66109429b853b0a7a068c40a932e83470cd410d93af0026267cc6f862309a60dcc479891907124ff434a899512fa264c0d184bf08a628740e082a104f2216432182d716a625641de8b3684f34a2496b92d5248a1a848e141c186920b5430b885904522caa0d9c537002a06cc0e0819f833e5dca0e0c0130381090e056910283830cd4c74919d1aa226544c981c11ea506ce00a86d7092e14dc29481b2845745647c341b383660aac33682b130ae537c1a882ab31d246746a883892c8a1a6c1a589cf205506ce19a834131d24674009819f036614440da81c19aa2287425f897c836b3e7c1238f24836726546a8419fb1d2354440a83890d363ec20b9c31520ad05be7d68ff3063e3f8a028d05b00a243f20b2cb4915922d344448b5082b3419c8e6831f244d054e2ab906e80d7283c2b24015802a1df400a8775002a150c017806a81cb138426a922080d701ac21f8015071e4c2c0b2801b043e5dca035c01502a6006c0b280e50a7610e429f876b100e0e3c10f80af02b22a0c0a0837302de471403581b3306629ba0b7c76114de067a0acc21f094a5dcc53286a53131054e12780e5802a006c009880f093e1b1c0b2821f02b219bc39f8979052a14ec21088d114a2054c2ec878f2d9a00bc0a0856f038603920acc165093e005400d853b101e1dac53586c70fee58dc10f802f071e05bcc8f815904e60f74808879b0ade08ac072416f871e087c01781c082cb0e4c00a4159a96634cc165401582ca0054a85802e802b0054a858164802b05bc0ac801b048605bc00a8089868a4cc200ac089087e05bc0b287c10f76056400d817307b64f3430d81df002a285c39640158f8e1c6c00a975b015e44720b9c089087e05bc0b287c10f76056400d80130e4e1c7430d85eb136219140b980af036905cebad83891a6d05be0ac802282cb093c0acc089002605640b7869b0d8a25f43778a21087e05ccbba816508c20e5a0b9c15902de006c3228013134619f20b2c7f32fd20dc40b292e882df0564044801b002605bc0b996d30e5505be0ac808902de202438e86db0c6643da0b7c2e1011253e20acca210036056410f816f0112004c0b9869b0d8a0c220b9c8090db618cc4b789f682b328840b78013054a18cc362896f21ee10944d586230cde202404483730036542c9e685af149a1bcc3e6951d02b209e439999c10ada077c10a944f229a29b477d817317aa2edc5d28bd9202a200c3054173815e05cc4ac9103015230020b9d015127e290442c9697169a35940b98ca8854b05bc40480890036004c21f95330db60c240598335001a0a920b7ca2102dd0a3e6478c8b18063c6464142799d261d44147416f86b2006c10f82790c66004c9e6951d03b60d5c33e864902de2a542c3435984f20b86212801304f218cc36586c506b20b84044801b0a5214b433e864b0c924d54009951d02de076c54a856f202a3daa170d75705c217ac2128a5e86b309e43658633003619f4b69838909450d5e13c86cb0d8a0b8417ac01b0cf90b863258a6b06ce1852163c65d244d0a964c9851d25d109e600d96d30112205400981a884a71d3423b424f803619fa121c4c3309d022600d80af011106f605485c6836b006c50b80230f8e595c0c8d363015a4592044c089032220341ed93cd03be006c50b801b0026653cbde8445222d067e05481b32196372c6444191886e10e42108089093e125c363819f0cde202400d80132a3a11840ef824f036a0e5c0c8896f0e9235cc84a8a510c423a9489f8139037906d6127951d03be118421b84390842022424f84970d8e067c33788090036004c1868389048604e412981b5066e056417a42538d8e225c19c99c1229906d600d81b52ee5093ea8e81df08c20224363801b002602a4121839712de425480a4243aa3a077c230843708721084044849f092e1b1c0cf866f10120dcc00d801307125dcc44b81b5023a05643a580a30ba215bc2948c051b2a32a20acc7bf0a0605620dac80906a23a4c87b861d13c20f74a2f801912d1067e33788090036004c059821f066a4ebc006800f06860e241c899c12a3a5ad40ef94b312d225ec20d85450b22299439990151e8e440c0cf83b9036a521459b41b5836e3b1a0cfcca918e232746508cad194e200c8384089803619fc0cf8439086e127c24b86cf0d8e0222072c25304f102260da801b2da61964a8e846103be090c3958397049e65dcc8b94b306be192c04486c304562874072825381523d4a044c27304960222127c3972da61cacb1b824f2ee608e41af8367002e0fbc5358270849f58dca7d81392ee608e489f8a3503860b1c13c4243aa3a077c00d96372da60e2400a81c1ac6e246a0dac01b002605beb1b867d0c9205ba0cfc01b0cfe10e421b849f092e1b3c0cf93af003619f410f86470166003c2a996372da60d0c1b9951d07120e4453581db0ea215a42948a1d0369067e00d80b3001e154cb1b8177802605bea8e81db05c105760068019082104de2d185a70b5236e2075c543005d034e0759219220a093c8ee405b85ae335a00dc0d3325e034ca8580d300b604dc00987bb0ce62ac433a8a290f8205bc0c8874913225c040ae82c50036) (ReplayFast.packedGroup 6 0x23c0c982df035b42dc31690ec832747bc8f38f7320b647cc8e391f1234e082c371864108c5023e047814d00c1023e26980f501de09dc0a68f7325ca3fbc1fc88af116622ec490811112d208dc6e28019035a175c2a3808f0696064c3168f7b2c923cc20c9d2852bfa46fa088cf79048e3c6a030d00305b243b202fc0a500260d44155811100c225fc4e78fc700be427cbaf819288d7194c13844678b261f421b0c2010196127407d408d86c202340f442ad9b02546c678420f9b6219846d64061841e044415582ad00c225fa232c5bf31e511563588f9e88a30534222ca292f71106e3d68aa12459104e91287ab244d0de62638d44803b147c00e41f98ee206120dec4e121890616755872c82672634790407183ca60e4c93406990161f2a026d2dd0a6a150403881330a7a07e4026842b0862004c1c8838d2a624e349bd93c127be167cbcb8e411a1201a43f38185046a5f742b798ae830b03148938a0f0bbe583a026c5430a8201c4099853d03f205340268013030a06f4a5c8391071a03f49c6937b27822f149fe80a71c82449c3f38ab70ade40120dec04d00e210fc1c8838d01fa4c2c5e29772830b150429e85a0809b0e440a68133145206f415581850562362c077818d03f20e34a98841306f2070c2a0853d149e167c21b8071009906f62098391178a126421b814d026628a42a1854100e214f40fc972d055e19b41c69531059e4f042cf87e70ad25aac2b7841a809b3d4c0268dcb037908ae1158f48883706d49134415a87638ea02ec46900b9104e29e953100d90b7e8d9922b239e47fc914906909ce1a82139c64106b104ce0388132833358a49a441338a86562c09981f9030a06640218e28833307e413980fb019608840c681330a7a053416f839108264bac2a0853521263aac3968199196229c2209c2731a1207e4110841283333aac3969263317a066216fc1f904e6342411082df08270e346e2977285bf07e407d8221029a52e48da98151d4509ce099827307220892139c541026606140fc8a5b071a0e4421b80ef031a14f4adb96671c52011429a97972ee625a411d89010cda175c2ec8a392a16313c1398af7038633f44a382de826703f421b81f901ee031c0629745082604cc5244413872203f421b821f03f20e34167977288236024b978c8e87d715dc6ed43a58bfe4eaa032c20f00ca00a2047c08f08ad06661f58d23180632346368c8b0c5a0662046c08d074a2e74525406f80de14921f5cc871916121464643dd8fd21fbca329528875b3e941238f28838307047ab43a7a5ca0e9c95c85f5256d0e9e2f685ef25750e8e3508f62870b3ea41988ef486f30e9448a43598bea19ac9a593448327064c2f54357abd24784937824d22510d2e1bc8dac8693157422a43098bf65a2a170cda914aa3602167d72d26de3712165c1b90b150ab60f48111139d09be6048578833f2de45b84165a3da489c91291cd0d4246c20acd229144a47ba078c0f1002a004c281815910121f244d598e882b303c427985030a6e14ec29e8529033e05940098015102a1b644c983970026005440a86d90dae25f417e810d005e23cca8e81db2b1205620b2c19f0a7a14ec07884f3086e10e400a80131aa20594a8c82cf1325059621b80151aa22054a3b94a7072e611451a82b127a64452078c0f102ca00540bb426d93561b4a0bbccc3123105960b280f1002a067c29d853d0dae23cc21e85370a52056650e859b02b258145e294cf200905661b982d502b1059600980f1002a067c29d853d102a637c55187f712fa0e5c29b86a906e612fc28886fb05fa059410f80af1d0a32bc1368c05195260b46564165802a0e5c5518013102a637c3fb897d0df60bf434a88f302ca2f14c714165802a205499798df15461fdc0b2866d2df219441564165802a1b5c319817682b31dec58e40f1802a2054078843731d21f2a078c165015e10dc00a8165087214ec29e8529092e127c241819f1aa21a5440a947722360dcc07884a709da329468d826f05962a4c3618a1d02b10b2eb7c8847001e4c3a137c26f1cf103c6288881528ee354434b98e92a3a076c7ff96f9001e005c98780f0834749ec919831f2121059621b80151aa21a5440a9477294e14ec29e819f00260e5c0b289b7056258149e998e305fa43ba0b2c19f178a005421b8d5119862054a3b853b0a7a14a424f8483033e0dcc1659867143a166c28884a71526059468d81a305ae0562165c015086e354466198e9093e0b2c9b281ab2e765f9a165c015086e35446618695102a51dcc74849f05965cec80397e68597005415741a3982a33d467b982d19e1067e40a819f0026068c27983371326005436c42938e6e2ad2121c2932d29068e16580150346067c29b843d0c662a8c36c8fd1002625f43b080af0d520b8420a824285c302bc186833505ee3a1413642cb833e005436b42a5b21e0a4c623426d995e30144f789f3193a1a3c654419f802a10dc1368439033d09b60d180af0712005421b98e9085e0cd41a08439092e127c24181a31aa2547434a87610d36076cc0b826d12ca0a942208f47200632442358ca0854b3ffc12142799e923c1411f8f1c83833cb47a38f590d423d0a0d9c0311d7d068e00a81a308724c020d1c015036610dc00981c10366068c21b8015084a14dc19a93af0026267c47989190712)))) (q (q (ReplayFast.packedGroup 6 0x1b1c2fa830d208e19041cd84210ef6428c854982b0c0a10dc80548c3a8321b1c3d586590fa219344a383a91186411c1cd8d6a9187138421c8ef08c9b1eac6c94409912e50641a183410d8e21e43d588750cb20cd4839864d118610243e88d9288130d041a18335112e506483988750d8e21e43d5864d1186415cb94887f208a190410483e1010e656c204877b20f5102619a834106861b1c43c87ab10ea17d4186820d0dc2625c449893b0d521ac442f907f0c0210243b48eab0bd5230e3638d9b09c21dec83e464d90fe4114a0c9073010e010c36385f5041a3abc48e8925103622dc4618d9b09c241f4aff8555091a175c326939d20ea294c22e95b100325a6411c90349187506483986c70bea0fca44bc4d310f221d41a183410d8e0cd4186887f118623d446c86a1112e414c35a8437209923661a0833506861b1c43c84d310fe230c47a8875208a41fc32088fb0862236247dc6b5086e41e2461c33510fe134c43c834306821b1c46188f59016415a46ccfc920e5230e19a834306821b1c43c8875061a1ac444b8a211dc9225e26987ab0bea1b8c389893d124219a2449c5f521561c4a43fc2a10caa4354b754879944221e21f1c3e3147921e61a08ee890eb0d040548a211dc521667b982891e65211e77a8f651f5222b47c4483186ca3712414d5cb19c90afe34482be8f0b20043c2480b8d42410a3a2c35f04d513d627a83ff001e00443a247f3b18e053469547ef8156615c05747ed8d1a57e23ebc33102021b8c4f146cf861a4f7a09fc5c50f86167a084c0410d9e04fc08581092c891b3e02086ce834f004c0d345ff842217fa3cec7e70fad03762bd80dc8937204c24d4575892e15d2329c0590ca50be60a6879c8427084c17c47d78fe228da3e7d3cd20211f361088eb885530534158879d05511f2636d81650da903760fa80dc8f8b3afc764831f1db5012602484fb29051dde3bb97a48f7f28a4ac5479daa6244ea3cdc6cd0035187eab9861f2b6104b60168ebb036e0024096477babfe15542ef9957099e5bf40894779a6fa26e2363c6c71ded188634786208d8f193c818843d21b20934836461b8c361b1a3b5c00f010e28aa2fecc05271e32a220dc7371621104e0e580ae86d33b4420d841283970a843bc878106820cec1b481ca87df140c46c43698ef60f542eb81dd06d1072e3c0833b06821de401793ad0ed60a841538093279a64c4c9783ef0ae20f541eb81db0fce17f40e587970f360e1c1be8b81177a2b145dd879d17451e6e3cd8bab15aa2fec5c58bf70f3b15fc418479b86f635847a347978f2e2aa45ff4797870e0df45e041cba3aa478c8f081cb0f562f2c6bc8b431a8235d4c908d7a8bfb34343cb85fd039e627cb204797a4c20e1c4e8837d05c62ef23c4d23b0f5248da3c0c77930891dee1eb85712c861fa4c124779831a4b723b5d90d031a0d04c2242e785ce3d6a09fc503027d17f6780925b24ae1ea492c43718bfa0dc405397448ea300c4aaa474d837665b23a5d1c920ba0c7c901474988f207ec23d4747899a4852288c42b0a211cce2fd87128e53192433d47258c824d64b2441a7834e4fda0fed45b03f91c46159823882b31fbc3f489e102b11bfe7b482511ef11be6b0282b08de714b462346e9a19e5682323c6470dfd1b3e026818902fe2fba366c42b09091b2e279940287170e2ca0546578cae447c8e986cb049a494a365c43d1ecd1b1e1fb80a11165195e32b94bb1ecd1a9e96e802e8caf195c7b342ff841a086c13182ff1d71195e32b84d106991a4600a801b27ad1a3e0a6801a8327064c51446738f5e3132338c55508d119762fb900c8caf28847b34653846a0e2ca5d40a180f221cc41489212ce602841de8eae88eb11d47d343b199ba2a341d84651829a10c400a46438f0e0ef47ec4621829a02ba30ed5df073621d445283ca836706cc1fb461b806a00c47df461781f2007c53346158bee1abccc0460b9a2e48c484745ff93065efa2f7ccc31c61171ec0c97608b6b1a24c3f45a1a3f2486c831920d006a5c7a2c9c7e910f1162ea98801a8b0f1f0c3de8723204d15e63e187bd0dd62eb22bbd89927fa1b522aec7d10f9e28e44b84551979e363c6be8d9105d22d1a291c8fb07f103968ab80e50e2104260848d8a8a373d947ad87ab1ecd143640487bb0cde1b145f48bac898f1abc80641998a520662078c14d01e1126e24d932e8987006c158413382663d3a25fc1d529d912be0a883872ffd128e37181010ef11276026802f01f506c60fa81b102e91216026802f01f911de27995c081df013407787c51b15118e142814d21260b4e026814d195a32ac5ca8ca9318e0b4a12fc64104bd0d2e0ff82df8f2a535a167c81528ed0b1e36a86950bba63a435c42838e066064bd841ad863e5c8a0c9c14d0029035e33a8a2880ab015406b4165885600520acc367046d023ec17854480bf54c402f808f121a07fc9eb8335029a0f6c3f3939f2e5a5c741418159035a3d1a047c05f071224340ff8061046a5dca030c0c713b1017e250805f08560e2400993c10fce20340ff936d05620b3c20182af018a031c10d8ecb00525f748cb8a1d036a50cc163405f86e603bc07a8389121a54c41ed842b00be0cd415083ef08420a8424c84a1011e167c03098f31d060592030c14d00c2167c7b98f7721763a0a047c14d09a6) (q (ReplayFast.packedGroup 6 0x1272081c103312e36cc3cf85472c9505e6276813d003e123205fc4e70dc61ccc3d095b90ff622145448739145e053c45681ed035a066c17583e11ef202fc0bc83a110821114b0940bf8e720f440a78101041600d41f0889d113e226c448894903b2245cb6b9799017e180c355863d05721a4a28ad6510359130614f863f00f64ef4a938eba893b291433142eb89ce0baa228cf771eb63d1c3d486e30152224a222c6032aa10e2e14f838a88831b8c9dd44278bee186a1f2cec9053e3d921f1d87f0fc25a5a1c5c7ab0bea289a0dec1bd0ba60d62184c101005a06dcaef887702610bae2fd81010dc659820d9cf7d1ee622b47ad416b88a200520b1c309029101fe242801a80cb0d04032807f02bb1a440a68445284a1b3203fca211de901961a183410d8e17d443a88790f5601940ae803100fe38f4334407f80fe01941a183410d8e0c3443c87ab036605740de803102c621d42fa896b07ee18ec32088b512521c3c0b5862d20a505ae1f88343068202440b586b120165c1c869416b9d2e63ca03fc07f0d520d0c1a086c700ca0c3443c87ab03660574018816310ea17d44b583f70c8222bc45a881b12521c3c3a98639286a184c21b904d207605ac858407f86860d04363806502ba00c42fa83f70d6a1aa4186834306821b1c43c87ab036601940ae803100fe21d42fa8335115e22d4459881b12520284387875314420bac1a081630c7250d43098ee120be40cc0b5c16b0cd90bae35a86af07e228920dec5f50e2651ac9f1415d86820cd403f8faf06861b1c43c8875061a05742048faa82bb0d0419a807f1f5e01941f881b302c60d0c36388790f5621d42348fad02ba2b6427085551f7505762a386c70bea19641868713127624f446e89212cba3ee42aa8fbb0fa209744af406582ba10ac0ae843300c905761a08a211dd501961a083430d8e21e419a8ee5037a3b840b1804b8caa5064025833506820834048866d08d229e4765861f0d4a0574ad881a500ca5d5c26041b380fe0d0c1a086c710f21eac43a85f5066a174c37186e11f5e41ec3358925116e06cc9f18da520e506ce1a183410d8e0cd437184d30366506483941b38ba621d41a183410d8e17d443c87ab066a01fc3718faf05d619aa0b1c07f06860d0436388790f5621d42fa833502c606cc2e986e30cd63ebc83982eb924a00c4b0b41b3868201fc1a186c710f21eac43a85f505d60e2c0d98fb52172555c45989210cd21ad483041b387160d041a186c710f21eac03f88750bea4ca449288b7144206ca1c5c34106861b1c43c87ab00fe058c17588750bea3ecc85290a7262e117c85184271dd50bae1a082eb14423bb2175c34102c60d0c36388790f5621d42fa833507ca18fc335891d05d641cc10593571dd61804213838b21460f8c81c42eb86860d0436388790f5621d431f82eb006225aa175c30d06860d04363887910ea01fc19a8faf088210dc7de416386860d0436388790f5621d418681630dc60bac31f86c70bea50642698713127a248433542eb861a0d0c1a086c710ea21e40b186e30f5641842fa941909a61c4c49e89210cd21ac435a90bf085a42e20ded14b0d41058e1a183410d8e21e43d588750bea0cd418690770c7e19ac491892902c61b8483d96871dc9058e2fa871309a656fc772407f86860d0436388790f5621d419a830d02c601fc24e98b925d64e8426981bd05d641dc83d863f0dc2224a24ec16306860d0436388790f5621d419a830d2742127483b9073208a415c994891d263624d4b6882b3206a194c772449d88122884770444187c21b8c10587ab0bea18fc9949357124624a4313870e88131eac2fa86411d5e247498d88850dc6596a03fc65906861f440b183410d8e21e43d58875066a0c3403f941909a64e840de82eb208a190421588931b5e1b5cc6f86df0c664022175c7ab0dc61a84449863f209506f647a86b10d6a06f43509079085a41fa0ded04d085a414a03fc6590fa21b1c3d585f5195e0a840de807f04ba63cc405425d85b20b8c67b890d16a501fe822907720ae190403f8eaf05b24c4c12e41bd8d8e1eac32c87d11b5e05345a981bd20e6411483b905705ae265a0dec6c70f5619643e88daf029a2d4c3348923125217d418686e30e26134cc7988c305ae23cc67b416380860d0c1a086c710f21eac32c8087112e50640b182eb0fa21934c7981bd0d6a36bc0a680aa837b06f485342eb912e058c17582018aaa4e7404380430156165c065820109390bae19a887f010e656c1d581630812225ca0c834306821b1c43c87ab10ea0c3417586410d420e6c9c086590882430c35a8d6b091e359a220c6c70bea1454b6086b52be6221a175d4190d8e1eac32c9047209e136c4c38d9282c70d0c1a086c708121b8c105833510fe225ca0c844110f21eac2fa830d06e6230c2b681630d421c4c823893b07c2221446e877b209e5b04175965d2bb2151ca6a939d26fe23e4237863b1122412442f860d1a79058e1a0834310f2225c19a887f0812230c36388d909b6058c3bd904e82c70d0c1a086c711b2136c1f0808710f2225c19a887f0812230c371820b2832010c106864111f657fc2aa85df32ae588426781632dfa045c0f448fb86860d0436388790f5621d42fa9065084242cc21b900b0c0a1ac4bb248d986820d0c43c8897066a21fc20488c32832) (ReplayFast.packedGroup 6 0x17c430381b7014204b475d809f03e6001c004807712ce0c5c7a186ef04d60d5411683150c7a0af4440883301d218543ba879f0e550c562f88e73098e4f242f442ed85da0c547ab4309853e4ef2176cf552ee60bb4771830900863b1c78a82491ee2000c9ef8f4909ce17c410f827706830a8c7a38f2d036e0cd603c8750862b3d54bb982ed1dc60c240218ec71e2a09247b8800327be3d2427393e3116a22cc49489211e8e0cc41c54309aee63c547aa824905723dc2176d7731e2a3d5412493af1ee10bae0c684768573000c11142b7862a5a8a144c413009a0502076c0ed06a10166ad889eb0e91009e144909d004e4084126905a804f3ba415b805904be009c8418289213a094482d42b7a0b640dc144824721390a2621e8ee884bf01340178ee88417000c9ef4201a05e406c358902c83f7615cc2c82b083b30134c2193c1072e1fa41b840c784ee031c112800322e103b6001834c818f09dc06480c5029a444c0fd8a8f08d6076413b91130192031c07680c50eaa5dca0ecc6dd297106ce34d9740835b0aa426141798f7a1f0c4f0415d92fa081a097c003043d035e9ef80d7043d040e4ee847a804f00f401340ff800653140088516817f1e04026964280fb000c9ef807d29763e2203ec00329763d5c5e28ed9017e01f49d78f7b01fe3ea41c284e7020604bc0ae8add01c20b5c1718f951822309c36486d132ed05760a680c9184e0b64608412f825e4db456e412f85ae0b8c608932d184d040e05f807d0006088c015800d2976644441c835508823d9207fc003297602fc03e822300221dcc0818f7b025e14040ae80ff1ec9057618b8c1e825f1dccb808f65062e3082081c4d309ba1cb43768f9a81ff145cc498a02818710dc47940bf800652ec9d78ef480fb000c9d794bb00fa3bd204dc003041a1dcc04d407d800652ec5e2807c813751ec3fa94b90af101f6a398f7a80cb14740bc404b8ec25324849402d8f5236ba001c10314420574032834300063ea47bd802d00963cfc1cd81ad111622dc9a298691f11012e0ae8a2100063dec032833506860d0403e804b108d01f60db93a11db1012ec34802d82ba28840018f7b06863ea403287d11f4206ec3d68c4c8007040c5108065066a0d0c1a0830d00063df42fa804b2832134c03e8f770f5200b49d08f311e8e190422886b50d623dd42168f78805b3b34a19802d094501f6c34804b868628840018f7d0bea040c3718df100ca0cd41a0830d06e63dcc0d98ea9268a28bc05888af117222d445881ed0f4e221441f8929151202fc31193348007040c510815d00ca0d0c1a0830d0096000c37185f50f5602c403e809b1d9e06dc14f820b0c3a13947998f850ce213047bf409b8f5662e43e89433189901f618680650006040c37187ab0162012c510807d03764e8404d94193172134c3508f3a8137026c7c240b1806a139c0b1409ba7423ccc42c86a10fae134c7bf877b040101f600187ab02062884032830d115a01f49d08f3310b20e6c28a407d9b4a012a001c04b00ca040c0808a2102ba0cd41a18341061a01f41b0809b283262e49d084d31eb23e8c7a080a903761ebc1e588a3114e4c6c41e825f000604c204dc0431f1600d42fb809b03763e8c05893a11e821904cbd896b115e22cc3cf931b124258fc7c7855503b265c2058c277051202c40428f4081373e2c2fb809b0152440a04dc30d32f622e445483c680fb3b6c0db829f013662e47c5842700fa3d0204dc7d10ce63e8a03ec5f732da5aa47d1807b0ce23e3a025c06502060404510833506860d0418680c30572012c7ce807d1db600b40db830902623d0441b883b11ba22d4b2e93e30a8e3e2c23498691f1e026c7d1407d94420d0c7028e0700ca040c080830d06e60d84176888d11ca5764175810105da221c439888b107a0a2432095f104be04bc09880ff00fa07b415b4361820628841a1839b05d74e847a0404b86820d0c51082b90206019418685f50f56082c02542b989a65064777404b8f5617d41a18a21066a030c0818065061a1a84389893b1282237445b934505723b3c7698ec530d210acb2e804b0a910ae60818a2102ba0d0c9d08f331e72506421898690856597429b8f3d0fa23cec36b8f370a8e1abc9f3420b805a06dc251410394420574032833506860c34081820b1eb6146c21886571eba00d427382eb02c64e7c2e9827712d5082e19a8a2102ba3d92081c335144205747b2820b30d20cd41a1865705721eac0818a2102ba01941a0830d1eba0bac1b0805f0ea61c521b0cf5d0cae1eac3b38f2f051209ca175c4e70f560f940de8ec885730cd45108f5a8417040c19a83430cae057403283410fa2082c3c4923709ca0ae2105c10302ba0d0c3e883350cae01941a082eb249a1eac10594191b26139c91f42eb866a0d0c32b815d0fa201941a084e50f5a0ae66c9820b89061444253853b0a6e14f42948db11b562f6c4448d9c82070d0c19a8a210206057432b8f65057248e491a878904150ae619a8a211ec60cd41a1865702ba28840818f650f563d7c105c15d06861f4435786d71b5d040e0818335144261a47ae41d980864e7404383610155040e19a83430cae0194273815d25ca28841869345115e22d446e892902063d842768f650dae195c9a288b51252139c972803503b2491c8e88d8e83b3195c28d8f5f0d5e))) (q (ReplayFast.packedGroup 6 0x36b434d94f9059e4f34a8184830cb236a46b486431895071e05180a9195a017c02d8111809a00bc625938d121a540c24181b51a46213c29b8da88147017c02d80a3009a00bc116853f0a76071c088890d028104462cf805b0222311c6208ffd1de224341f441118b3e04447788e831ffa27320e3c04d00b62f6c5c18bd5271a24349b79503090604ac1bc8093038d044602d890d022108b602f80a3009a00bc29f8131809a016c0548caf172a3014654938d121a4dbc2418c8501260eca051c0a300b604c47839503326206f41718daf17ae31246b38d2103e607660ec85810afe363c29c8da683b33c1c5eb8125307a563c0ec8d4a837b3c1c5a78b5315922b8459b8b1d0ffa643c3c3819b024a3f4c5a381bd307a563c59581d985ca4e220dec57f0a722d32098c0a300b6006c0ab40a381521d8465790f529f2120c60280a91e0e2e549e68ca92a1a241c4828843272a0d6c642924b131d017e00980a900be04c440486d50cea19bc656873f052a4f3478385d130e600bc2fe821f014504c602f805b0216201ca988f07005e43d4a8899312f9229bc0de82e31892359c69081311a9506f659b8b1d15c22cac098c3b505cd017e02d869b00be042e6d682e32a622d4202fc7610b16016c351869f0fe21ae202dc05f102a04c40ec8675325e016c08589b5058d016e09881d9325e0dcc9e6824700be19d411681bd1006091421786d700b6120c092952c848b04c40ec992f06e64f34123805f0cea08b40de8013029a188c1228cc30d2e1a6434a89570dfa315c02d85c71fb643720ecc1d900be05345a982d719ed091631181bd0262017c33a93cd325e284c12383730906171c37e8446845b017c0a6824483b309440ec805f029a06f41168ae107020eea116c1d9045a0f0c128857f037a2bcc085838105ae31d4c03425184a214fc1234251848e017c0ec830d0f3e11840a68d4702161fec382825115920976570990f024a06d4b158527169109460ec810b0e0a1fec02f8461061a351c123879f037a0b5c0f98c152bca33bc0da424780be053412341d983b2017c0a693cd048f2d3416b8cf083b3017c230814d0b66016ccd582a53262042c0de81d90a32241c1b5824595c208b616b8c1483b3017c0a68b2b05ae337a0dec05f08c205345d282d7159104c602f814d2029016e02f814d00b62c72085c05f029a2d4416b8cf480bf1f54431804d037a54c402f8131021608b41c082d903b108b667897cf308633d20ecd53105f5042e0858cf68263017ca98804d037a0e74c98958b06e60e24098825d1b5d04c609882d919e233d466f857f0c5a4232098c1ed1b5a352c1f68da680bf14dc02f410b85b236ba02fd09310c6017c02695313086562c15480030369017e431804d2a62424c05398432b164f049e687f90fce167c09881b50712000c085805f123e4e1c0e5c237000d017e026958b037a00bc001838906e64f340ff80ed05ca072c026802f046e4ff46e2963100be34220e5c0071fbe188ca1485810eee353a085c04d005e16ec665810b2fbe08d42b3856f1fbd06f65eb82d9174906d60a0812b025904c667682d91b1d04b6b5587310d8d04ae0888bcf02562eba088c125024e346206bc14104bd02fe74280ad1809027e7f481b723c901deb0a839e800f001c01792dd1442001e03b800704a23dc412381d90be2072c05f803101525dcc088809f27ca1ac49f18e7326c222bc45a88b31cd6174c78f88dd12522484789812d0cd211d43d793ad298a06d476f801132963c8cca689d2813f5dcc03b800704a23dc4001824703b217c40e580bf012602a4a4c821f0546506c19a8f12800f072c05f809303b20fc403b97731e4e09147b880030222001c1d69499043e28a41518ef3286e4d5479e82b518220cc418b84751ec6000c111801101ae09acbe496de800f04447938031012602a49f188af117221ac41f882b037a11d49d694c51de650dc0088ebb013e001c00482d705c604c473983170b9e3d8c116835504d506f605481bd275e3bca0dec3310f5606f20e5c1d900ee5dcc0e58f27048a3dc41398ef309ce137423a80a11f3109ce0018047275a11d426d82eb1f31072e0ec80772ee609441238f710006072c76f8047275a11d426d82eb1e45072e27384dd08ea028479140bf83b201dcbb980bf04e6094412381cb1ee23b0c2738043298a11d2139c1d9017e134c03b97731e4e3b5c12280431ee2000ca6284750512139c77941d980ee5dcc0ec8251048e3dc41058f1c83b301dcbb98f871e4e4f7c12280031ee102fe03b9773022209cc0e58f271dae3bcc1229425275a3dc49f28475000628ec05f83a31e79072e03b9773041a09441238f711d863b7c0019519039602fc05281d884e701dc0549773057a3c9c76b8245284a010c7b893e5298a000c23a8a3b0f5609cc79e42bd80ee02a4bb982510be2091c25a8f711d8622cc0019425124228ec9f295ed1e2504b63d593bd0cd2174c316870c81431bb45844077aee63c547aa82491ee2000c9ef8f4905da3d649d68ee300ee134c26e8f510dda595a03bcf552ee63c541248f7105da3d64a6280431d8e000c10f8277275a3b8c9ef8f490be201dc1a08f5680ef3d54bb98f1504923dc41768f59298a010c76393ad1dc63d1c00193df1e924f8c45c882b107e22bc43588b3043e09dca62802b0022) (q (ReplayFast.packedGroup 6 0x16fc6cf40df886e10e4700406584ba00c446b80011d664efc457881b00ca108474740659d7a3ac421d8dfa80030974123828905f20bb403280df000200c446b8149887237ea000c5a90b4e387426d88d72c02000446f8de7117a108c2038e1681bf0974123828905f20bb406f80650872379a06fc25d05120be4176824700ca037c324867b0b52168c24b849f1b01037e12e82f905da17eca5f82470512019406f82c904a5037e12e82f905da17eca5f8031051239c417d8149115e22e498d886901be390c33d93630c76395414393eb0736301473481b71d350bee144825d05f20bb450b84e71c5e1b2c2999999004501963dc803111ae1a1c2fd94bf0ec6192418b8895062a015c17d84e110e21554b31806508a6022c77d8a16862f19ec33e8633101243dc3628a58862b00c446b86870bf652fc3b184e705f6225421e88a085f700c413996590bc61e7c03282b510e10be621582f588662282176c2a311c1054e2818a590dea054ca0b42e7805223b216cc0a91c1d0b260548e60858f1ee43b188e10bf6139c15442bd8052389a15ac5a50b462444270946c85130a24123879a85534c144629718854710e46f94295887237fa144c01b029a1efa139c14904c34d6c75e4247848e23b412f80f31bdd097e00d825e848f097c00d86210b52168c1308273093236fc16c824719f109ce25082618f2a228212fc6210cfe54c4057425d8cf210e470342538b52168c0a6849f092e006c659425180624efa116c22d070e29f2116cb0717b108864e08d2083d31dc431c40778fa601da0a1d775000d04b63f08e3a81f7188c00340c7818e03ea064cfa108aa3d4a046c12b188100ee67681ff03d2032401d9811011900ee02681430076010407b408d83d2182404687952b1607fc06480f7044201341cb822d12fe044c2508421316d023609695310e6203240ff804d0f2a03dcac58397044a094c7f882c90ec20234128425383fe032407b8225009a0d7c5bd80a904a3257468c412daa6204b2123d531029a664433b42458152198435f41e9921a33b20eccdcd07d6319a0e3c2311ab506fe6949943063a27fa0ded5292f0211e42e880f8834b2b846258c3f1a5a311a0b0c795291904c63b8891f321a18e2088c57f03e254349cb81c48217279452c40d7862e0c6436340a38c960be417a405f8256035a02dc71d0bd5012e29d8c40805300a496e80290146016c017805f21ea012c9b7890d271a10dc51d8a4880bf017c085802f005210dc37f405f8052016c2b8802f00b64e34014810b0262028c37f805f037e22aa02fc1310052016ca81992f04b2042c02f9089070e4952085c10b0052028cac590f4821700a4085958b0035042e08581610052028c02f875300b650d4148410b826200a4051805b05620abc13182612b160f5cc9782910fd20de4113821b0222042c11782f082c300bc014805b0ae200a4150970a82634f44014c0a300b600a448683890722000c085802f279a04441139573115612944c641118146017c08882e30c5a2b24b8b8b4c82232f5c7fc8da68053028c02f875300b602a40e3802f072e044406481ff005206940b0804b193a0234ce093cd0261058601481a500be016c08881c72a0654c45e18d151ad630e40de97cf1ac900a60e3802f00b604449b781ff0192017c3a983970146004c0548cab17ae3484a9880a7014a08b46d78c4902c200a442a85ad1b41069608880a9034a0764a988cae83b3069402f88010732071c017805b02224e34241936f03fe03243a98397002654c405380a5045a2f6c6928379189a05844bf81bd024a066c2d68dab143a12a20d2c05f0732071c017805b02224dbc04981ff271a03243a98397002602a43cf81a5190a029c052822d06f2307c0b0897f0b5a34742a784a11a3d06963c3805f0c5a071c017805b02224e342418753072e0dcc0548705076e06f40d28b950b8e32a20d2c05b26de07fc06483730ea6004c05380a502c207a411681a503b108b60ff95dd2af50766382879f143a256a0dec1c7005e016c9db811180be1d4c0e3839706e6028c02d90f522ea540c0de81d9169e44f45648801045a044438283b70f0e091412e8b4c848b20042e3875d0d6a1eca116c05b00264f344068b4d07b62b84ab281db03fa2d2c5a3878f306a164412989c3279d0766051805b21ea540c0de917500be071c017837305c62f5c9e68da71892200c09283b51dd254b4c228fe0838f028c02f805b009a0e3487a95032a16042c8ba81112f3a06f66b382e3166d04465a982e31b5d042e6a582e31655028ec86881500b61a6c0a687c90ca22054051805a81c318fc32e40a3886e4d9a02fc0a300be044431b80a31e0e042c070805b21ea540cc9881bd05c631246908d67321e0762088c10b01c2028c02f8b5305c618dc6d7410b8146017c3be990281c354c4051805f00b6038487a992f0ee6042c00d8cc2821764bc00986350ed10386009869b1fe9028e02f805b015232b4051810b1896053434d86752a2235a42308c07325e2f640708d233356000c37c991081c30c341da8125004e6114a4c82b0814702a4656805b022236c40548cad00b62d441718dad279a205423095031b52606c6b48c4b054a1ffc051848301c253649b340a3989635a46d88a8114fe213ca87405f80b602a402f80a3195a36c40e38b5105c6) (ReplayFast.packedGroup 6 0x37a40848dfe80af10e402b40f3867e236a002c005115e206c03940058b4a169c06f84b3096200142e683f881bf237c45e80739d7a037c03984371141037e21c843d1129014e173813f0b7e04dc02980df006216942d1815f02a603cc1738107084238b20a9c10705ce054c0be84371c6d05f602980df006216942d180f2826f037c09b84e302bf04f46ff415381be17c4029803104c20fda09fc5a50b46367c0a982e7000216a42d385a302be29d46cb8d8102fa1bb427b8557027e147c4cc87f682fb168c2d38d970b523604206853517aa57446a480010dfa1f6428085331b1a61f46d4415f8b46311a0a9c0530b4600a462381370372399209bc0291c4e041e00081d702fa057c08385a90b46360453a8153026e52f40e686ed133107360f285a90b46360400086ed2bb6120209bc15f0b4605f408381530d8635940e78d8d023a000437e87df03a607343ec813682a7057c0e7859f03ae057c2d18a750b52360400086ed0f8626640a941d7839e05f40af8107023a0b9c00085a90b4637dc6c08d8d03ae08143de856b03ca1084c078480840b0474083815f02fa168c0e78d8d0b3e075e46085a31aca000437e87df03a607343ec8f8d026f36ac09b8c4682fb16942d18d9f02bf0b9c2d485a7092a14b46bf410785ce041c24a810702be00041a293d082bf041c0e785a90b4e05042988d7e820f16a42d18d811bee041c17380010b4a168c238847308de057c0be95952ba235520becdf7023a000437e87e3039a075c3ec85a31a9257449a4855f0ac2081c0c083731b525fe45ea415f85ce11cc238800102be56542af8561023a000437e81cd0fb2168c10381811b5260ec5ea415f85ce11bc6fb811d00021bf40e687d90b46057c29287431b5260ec29a8bd482bf168c08e8df700021bf40e687d902be2f54c1d85331b5104de1de980a820f0b9c00085a70b464bf419f969d039e041ca9096d9001e04dc23784952ba2365a09bc34908ae19b4a89410780020b9c97e969d039e061c007833f020e1bbca01959502fa1f8c2d481cd03ae1f642d185330a6a14b46e08bdf026e5224693417d80024bf437782e72d3a073c19f8187001e041ca01874f021a11c42998a69101a1cc2083c5a50b4e168c967810708de12540be41cf8a1200020c3c33f2db105f6ae88dd0820f00042d485a50b4e168c22d8dbd1b6e14bca9f40f38372161447e88b507e9037e06f828680eb1f1c12740739d7a3802032c6e7020e12e2029c0291c1d0006173842b00010096055817d030e296a000c2ed00a60b9c12e800109c20a52000c02500ea014c00080731d6e37fc0798e350826392401b8065039e3a72079c05305ce097401a84231d2209cc21d8eb480e7000412e80f3006a01cc701813d88720b9a079c075004a03cc09e8413057904f617380f5887237b2079c2e70002097401b80730872380a040ce370826392a012c25d0bf6014c01280011c46387c270858311fa64d203ac075004a1e546f3407580ea0b9a039c5fb00e501d607980291bdd01ce291858280a704f40299955027a0b9c02981091c560004743825d0b4a01cc2768e811b76237449d8fce80e70b9c2df85970b3e1e3c3cf813d00a60424715825d00023a1c2fa85a90b4a081473e863f048e01d400b80210102112c03988cb117621a448e80f5015e09dc46786651c7e1aa4c23911681eb169c2d180f511ee029472e852101523302123c2e70b7e167c67d8052840b04f41738053021238ac2df825d0b52168c043877b01563a0424c84df1b6904f602982e702120b9c21c825d027a235c17385bf1bd2139c67184ed1bf504f601a8de880a7009470a80531c12009401a825d09ce0b9c2108e1704e610dc7104065886a23141fd4053804a014c70e80251c26097426d960111ba24ec01280011c4617d43d59897061a0c64708810d1462379a029c02500ca014c70c4065804a384c27c82e70b4a168c2aa867132c6598cc338e0d0752384452c839b0b8a35ba029c0250002388c31f84351176247401280011c46097470982d927790126065937a804b019412e80010eda094c343804910e21ea415a88e1004a015c27d96ac804b014c198802480a713943d485a3059623f449188ff128225842e9830900490126032825d00021db4129868709da014c40c829d0092238409e876332c6214c18e98aa827b17d42d4824705510126129868709ea01243b1405380ca0974000876d04a61a1c2d4813d00a6238427a841d0ec610c42f19677112a56b4463405384a61a1c27685f5012616942d385a307e24d1427382c7115e22d42aa9963103622144948dc71b92214c28e8531063e2a24adc85e300a62f8a09ec20d00ca0974000876d04a61a1c27685f5012616a42d28057021e011c012829f0f564c5c3b1855532c604f4429851d0632102441a866d14a656c434c8cc31a0623b42428ddd05b62db2024c5a92cee232c43482530d0e08149a9804900ad094e129828785ea2382129c0311ccd014e1bf81cd03ae014caf341378b52168c09b84bb1b6901261868048848f59dc46588690bea0a74ca440538b52169c029406580ca037e21582a280cb037c210806504ba17eca5f80310002091c7508e9504e6134c2708eb70aaa16fc2cb42478bf652fc01893bf115e22d440d88fd1d7a3a2c12399131d21091e2d285a30aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x5c3c8807182fa001a02cc4ff09de141420e85370426004c45583fd2b6201640f3807108d211e4081898b0602499a02cc059083a084c29b80451156097c1574059883a084c29b88ab04be011402c89650339097e00d87292f7a11e2109c045086603f202bc6d712aa158c2b381e528de1792022c433050e4f44052804530d20902022c0a5086210ac022825f0dad01160528e47051a0a3c21580a5050e011402b841d0a0e3694a128bc50ac61f441a68213115628747c8428f8fce0a1c1eb40a5850e01142159041051e0294426428f808a07fc714428d850e10c45244287a79a0a3427f859f2a620a1a146c42b051a0114143841d1a1262d42b385650fe2021c2e48a0e851b4f34b5982872a622874144c0291ea50a1e105824084e736bc2458daa84df0cb419786c680e34b3cb0a80710ac9092e31885bc8483011405780ab0036615a11dc2ab015d079ead881e6846f0a4c5df873d17d904f6441813c834b00a482c41a18e161b1a0b2c0970db5036e114894b0fc20d72066cf07005220441ed868d03be0e4c0668153000e087c06d815d146a092c11d95c912d105761d895eb00a1036e34687750d1a0e4c0a98007043e4c2c066837310220f6c0ff81df279a3c1c01780291eb205740b28a6f0daa036c2528483043e4c2c52180af1d0a2bbc6408b9118da42f46464165800e087c98596c90482626466191131486323c6408c8b17220a3c4c087a72eb10576346839302a6001c98580cd10220f6c0ff93cd1e0e00bc014815d04826264521898103663d3a0aec8110d1a0e4c0a98007043e4c2c06683db03fe077c9e68f07005e00a4537816501b711fc06d40cd8d1a1df4346839310220f6c0ed8007019a08dc11a85d7002e00641388306819b1a341c98007043e20441ed81ff03b64f34783802f005203340d0823b00320c1cc448a991cda50040ae90f283431a341c98007043e20441ed81ff03be4f34783802f00521d0430c89e126e60b343ce879102ba1f3c7a940dbb1b23d3c4c0877501b50576017826f1e8e3bf414c9918825b1b8c096415390225712096c31f3109041654d8ef281c7204c009849f1fee5fea06ac7bd0f861fda05ac50101e1025e328990c809700a40258753009205349e68097034a301434c84970036246204bc2731706012c0968c4300920534570828703e6533442088eb172e129c4218907108a059cbd7840102a21cdc3a989c5139200a49e68c47034a16e477d80d50ada02d40f28c1501c60f4c04b8153100660dc26b8105266e15343708db30c4e18ac62288e511c6051c0d085d5189a1a2c0ae427388c20126025875322ee3124143812d18861cdc71d894d1216012457099c931f609cc5c1404998920a1c025812d18861cdc3a991771c762534485804d17061e549e68c472ec2120c0249186850f012c143838717050a1e02583833042307a139c541188d04b613988150a5a311c096804b0ea600a41438b83034a1a6424b840d320266c460a828918561d3cae885290fee157c30b4289870e1ce4ccd814f04525dfa143c46104e709cc29a8b8284e731242968c47025a2b840c5804a825b04b40a6852d230e120c1a5412d80960534624804d17061d4c01482730a5a311cbb08907129204b43c24273809a2e0c025893712165d84379404b84e62b84025804d1705012e1398ae105120a1c2d981ff0096120c16f918680970a246248287051a312c1c78c2b029e0dcc1c98805095a0fa40254273851a0a1c1448c49100a312c2458272851b1a346254289b21a0a1c625838f18560a240a68ae103ee00a434d8699182a30fc489848729d64fe2144c14d15c2312c1ca8b83071e30ac0a78373050e573c4218907108a059c0fb80290512207c9fc80e9189a30fc05a80b90aea125c23f8c15081e12f2144cc4b0c6e120ca7c4065936619bc2ec806505190a1e623853f189504b662583870d5245dc096427386e60e541c78b832eb230aa130c227000d097650887c704a7006cb69424fad7a59e2123c02f1ea9051602383470289081639588090a1a3db20ebc53d005d074e0a68241102a1f22040cb0315e2020457f402580820094c2241cf90ca174c41141cd81522b320c5c2e30916200c1c384bf2b7505f64f0823882eb004c4be41738f761f04286902682bf406c835829b004d0006000965e82bb0004aa841538002212a0a4c001104904fe0008856827b00043f241378e3a2662083c1071cee43fa083c03700664172028c051227205cc80d40f5991631b45779675191903ce22385ee81bf136442898ea8103200c55f81f5029e0dfc39c8081120e16e42b680df160a30145cc857315f22bf43c789ed15de04940ba97f910821bf44478a832f065e9206fd111180902061bf814f1086573a039c7f306960672032c7bb02b9014e1af8fb08003000409e8df508422282002c04329890006002800102920b9a000c2f905da000417380650be23af440d88af32f6037c02983470579014e5e2805280cb000427882e700a601cc45f881b119222bcb898065086e392c0408e37008601341a395c080cb000427885a90b4a00d4cbd83f50b96138c221843700a6019474f40df903622bcb8980f480cb1dec75a40578a0a0ffa002c2f905da001426a84dd09a6015c06f806480af041c02b8053007200040c5843901e6214a083c0531142) (q (ReplayFast.packedGroup 6 0x32ba06cc01301b107f6108828e83f70a6415b41e1900239d20bec1e310610086010817c83a704d430541838f32060a01bc0373101034e27e80d283a300a417041b384121c920d4c20d0ab9064601482d2831f00a4156413b892604ea0bec0170ed5051e0018146827323547a4412b8bb2286a077c04101dd044651086a682170c4c195901c81cf1b1c32b8311037d038e1078cac80bb52c402e957281b3330c38d897c81831e3c2c889ec80bf017c5ca93cd17aa00545ed80d917ae030456494e70095030602581ff002a2f6c06c8bd700be2e549e68bd501820f140f8857f0cc209143ee8fd880bf4f345ea80d917ae00545ed87fd00be07fc02580c12a1a242449980e3121a64c45d28e7517b103069e68bd501b2120c16f80c081c700545ed804b175e4f345ea805f2b16610c1b9982d17b1017e9e68bd501b22f5c564805f279a03648cd8bd5002a2f6c5e1804b2112190cc70811080bf540c02f40c7818e03f202fc75917490056c97837301b22f5c0149531279a012c564990f23362f5401e84a5002a038c5ec862d181a2f44206805f01ce0e240018bb70562258cb028ba52ae606cc8aa81e10ba1039e1b98baf1fb614a45e7405f972a04e4057812f12a10056a98805f0a7e005202fc04b1592017c5e180d917ae1c8c3908baf179e05040958027077e2e54a818ba50a7e54945ea405f8a7e017a00ac0e7003e0054c97405f81b22f5c5ea88050096017c3918721175e07f45e7405f81ce012c5ea853b179e15f406c8bd70b162e541dc81d11592063c02f804a81cf201c29d902481b3039c06c8baf102a2674a8e81db0096042c1da83bf17862e54aa78791338226bc33a93cf0dde25f42bc89b682176434073879f01b205343548029027209dc33a91f10cd2249445b810b03f63d1a085c02923e2053408584d3041647941fd93e3006a3f9c20980268273012c5648029172a02bcce240e797b603645d78029321a4f345ea804b2b860f0c8f6859f01ce14ec5ec40e786e660b206cd90d01b22f3c0738727102a05340718957088e1b52073d93117b24f345ea814d321a0dcc1c48bb70e72570c121862303a6001a06cc0d932622f6206cd3cd17aa20540a68ac910060364c86837307122edc39c80e301ce241c481894927321d7c31182cf207a2e944898bcc81cf200c0fb948f2fea15b424181e481c7007c00a40d9829a2b249e68bd503ee2f6cc86837307125dac5db40ad885600f203fc02900a710ac01e80530866506452440758862150c2148b0e80cb40a4741401f8856007a024c0ad009500fe01480ad0091007e032807f01b2007c12e850f005210cc02282d51d12012a00fc07500fe036400d8431005200f42198045083a007c01f869908f21b6c4049658807f03640148d2b1d8e0264025401f805200f402983ff001e10740228433086201fc06c801b0a5a641407181390f26007c01f407580ca01fc06c802280cb00a401e807f01b2019403a80130036653cbde864711a101d607386970d3610cc02983ff2832003411c8ad280cb01fc06c801302fa01d440787710352019412940758a1e01fc06c802904264baca0c801b00ea0642109c02900a600f20bec07f01b2006c1f3880f0862271c20f41398c9259642a984590b1e1a7203fc17d005200f403f936304262bd40578053283204e2052c0a501f901fe00d8795014a01fa0bec17d0d1e19f43228a2282fb053435480290cea0a4c9eb804b02fa2c7410b83bf21f905f60098809086265cc4aa80072a6639fc0be97ed0e3a0bcc37d800d31690a56b3792fd280109a631985ea830709a41d541038026040a08bc69b0d2e1a6484c96f8822700a47a2410b80960504095802680d3042c2674055afde044a00fc48309961324b0680190bb2106400f801b00d222ac2309141087e18dc2a2401f8992176426580190832007c08b99ad2c1a63e4b1e8483052a22ac69580a900aa4374247859531e5015637885df062e0054b69843f2a661dfc02a81830a890a56b068069002a4f42034c53f0a8201a4c7c963d274e03b40da804a80d366b4c7c8068852732ac0a68af4851f2a7438b428d8fd66102143c5d90472394a136c411197d0796009826d279d06be2418052821b11e4081810d24cd0516014803c825b011c0d740d3821e051201ec03d1e9d02260c68088807b288421991dd09a2418c8fc843d243207948e5803d243a1d5c096403da3ba134483181e523960c44080843d23f2034c01e802f016605b414384d309ba63dc90a86ed04ee01342a18535003624e4b10879f0b410a1e8fc8e1b2431079621e80d303ca5b5490e41e5a3f21344831843d243217c401a91dd06561d5c017816d1cb214f429a8746835f000c175417982f2247a0ced4330095051e11782fe826b0c9419186c6817f0cb4b86404f809e06ba051c30d072d016601b8cfe806700d40198f0480af0ac401480be80a7016427f84ef083a10c41fe80531df666c434c81e500ae1ba436b4057aa7205340098aa7028e1de4369801b2c6d014e20e84ef09fe0164218805700b210c436b841d008a141427784ff0052016421984310a6e14f4051814d0036067409a880927ae004c0d4800732e6255458780530df504d6ad086a902690676ad086a92a6604d650e8135240e46c4248920e8147053436b80a300362024a9995a929f6) (ReplayFast.packedGroup 6 0x12843ca828902be165a030d53100c1063e02f81270095057e2ac808e80c3243413d815f00c21284241804d047a12640c7981b0322240c9cc80291a9a36147738cf483232014026814d13e261b40fa8b8a831f063c49b890b2ec2017a0c7c1e100522954675406184f6126411e958b003e000c0af8061090601340a6819117122ff45d48be1177a5434114818e8323057c241814d032220a46854191829a352c0af806109060534ae582291bca319c6e1950d031f240c9cc82ab04b20b020afc061094201340a681ff293a2434ac5801f00060e24155849904b2057c5fa8ddf1a0a355c6df822905a257520afc0612b16007c00182ab04b207fc24c890d293a1284241818f10f60742030c1ff0f2a01840af890d03fe578411a41738c5a16d20afc437000d04c61218fa480f354543fb400b80f2002cb84412f871205da06ec57b0e165fc406e40f582520682059c4990321008e0a98623286a04bc9e880b3261e0894a8c83d707aa562c148800f00221fa43f381db03ba0dbc01180f5330609f413840f5875e2594181806901e9008e097958b02a6008a059ce7b025e0f540ed83d70fce054ca1a8291002603b405983af05ee52e467485ea8167054ca1a812f07ae1fa41ea81dd06de03b47558a73016504ae0d180d70cae0cc483940cf806e0862046c01f0119030e2fb8008817f000c00f82b0806700cc811406b803e0842027c04f070e2d62024c06b009232ec06180bf00d60a7421b8771002605cc0f2880d0ee2004c0b98425086e07a4455812b019e06f2061c0bf086e35b205fc049018501ae02480bf00d5030ec868216817f14dc098406b8092643412e853d00be14a43b88049053a1bf4311958b2b4e0a1c6f083870e6e1d6c99b894d16a62d34025890b06d501263b8804900d605da04dc1f314c101ae02480c3013d01260248089003e0a74014843d084a10c421b8771286a07a43078217007e026c19c81f9017e41046848f53009654c46b681ff1272282c52d806a817f00a4455853704f202fc802803b09c6057a0fcd5b115ae658453c823a813707a430882170ee2183c21b81f928f614dca9885d1101a22ac3d88ad680930224014843100062f14024809b007d0a76014843700790a6634488010d810a4e9c0803a84b7129414940eb81d63b8a122d59112ed06e60a088d3034905963c793ce828706e482e4107820e17cc1aa967d000e08ac1af83f91e8622bc4428a891dc5025e0a18244811b0ac404f403b812e00ec29f802f007605946c989db005202320b2c03b30862d1c4088d8d00521ffc14c8165007a125cb588d7c812f150c01dc03b012e3644014803d093e363440184971afa0534b588b46812f00ec12d8d910052120c0b28541005e017c1c38f45012e007c36b40978076096c241814d168e025c0b28541005e364402f838700523d1414e86231afa120c014852d084a36247a5933708be1fec7a68d93324a631214ec6db0ca21b6204bc25b0076059424d809732090596241814d21ba1a640b2932e807700ec24193cd154a0d2cc00403b853a00ec014803d094212542a8429d8a8200ee6c791670076519c12dc8151b1e459c12d88170076013414c880d1b2500ee6c68d910052017c0c581f530fe00ec5a3425b902a459c3f587f91b22205c2418aa5300201342e4805f080210341c3825b1b110a6614c80291e0e03acc98808d811a05047714299a79a459c6c88b471b1e36340c5805f1b221e7c01498fd30425aaa09dc1db02750a4e45581448037029400d428f867a1cba143cd991692122c6cb426980523b8c7a1831b043e3bf2129d8a31ea908be0068017045e26b202ac5c10b861fdc2ab8054842f14040fc858704b90846155809e81871944001843701860ce4102c2b1051a24620bbc65108c210dc102809f0556615c158817700260e5c40a83db1232076cbdf82530bcd08160bb800305722f140078437013e194431b846131be0abc1cb881507b624640ed86952f7e05d417e97b482ef10dc061416b842e1d7204fc43100fb04bc328809f00fa00a40a680af009203c452b820880fb00a421b865102ee10c403e40c38ca223ca04fc2771d0a444c04f80c32d9d027e21b8695123101f64048049029a004c3b9801f00fa2f1421b8aa30db24d9c10289530dde11841ed828d072e0774b23828680fb007c03e4049803e05ac024807d886e3f42024c8091336022402482b11d0a1dcc06c970100a23212024d3ad023204bc13b807d10121e7c00982af04221b2437580490c2217ac31d896b0096027c82e40498026254c2bc804884230ae4007812f0006004c3b98a132a120814bdf86ef338105ae3b9816b0e6208449d685010091084600f816b04d20224108426985623a14642416b803e1dcc1a2800300ae287c742830d22e628847a498ab221a441c80d8fc50bee1374004401f803e05aa004d97b117220ac0db8ebb0012259a0c9cedd09ce3c42052d58b2a6254f43ca81930856029201dc689007509763b8891f03d1074e00182b9001a2a2a039c48300e506feab895ba82170e3c06640e7837e039c194810a80d3074c563405580aa01a20eac48b07be07544ea425385fa427c1344245808a10fa121cf57049a3c3a10bd43b0b7108460288a030761083e1989056841b035c41340bf9dfa3d247a38f53017e3b8a104c7d106d2))) (q (ReplayFast.packedGroup 6 0x6c083408b81fa0b3a042d8a927f9017607e817700060aac0248085040a2464868805c810b04bcc86408181fa15da02cc49700b101e618183050032218203ac2c9051d01ae07e85dd02ae072a030c3d3017204fa02cc0fd02be64343be805902ed017600186950d3605d415b82f7011a586c035405980060164024805d01da246434a817500d60bdc34d961a80bb000c0464059809210c402c990d275e03c417a808c80b30634c8640378aaa598c2ef96ed2e0e022c0c083ee806701140d784312b7e00cc76b8045035e56fc0fc80331d8209347634033835e56fc052850f006603cc77a81b7009500ce0d795bf086201142878033286e012a019c6af0bda01d4093879f03f206bcadf8045014a143c0e680f30cd2012c49381b710d23b74b5281fb061a56947724005800a1c9c39193cd1cdd007602c8037006500160028003003e02bc15580af01020014393871d010a17fc02e87bd0f8603541668655279a165c9e281db0039017604280af01020014024801f02d21f9ca8a878f279a54a4042871d0bfe02bc108807900c21f3402e4169803e4f3a040c0050e4e0ce438e8049042250043c889d7280e060c0f1806f00b65dd420b85ab00c100160028081008628ec16081a681df5a247c840818092007c00280af30de0b0404093d3000d020615a8005003e624c3e780d506c609aa002c081015e0ad428b880d2a16001203cc2d50fed001600f8005330a615c155828d00f1020629a8a91015e0ad428b8211003e1d3cbf481690462001429a93cd101a4e249e280ef30ae077c13282c505a61744030995914ce023c98f4013802607b2026c04d01010bd60268a4685e701343f7404f809a013a02ac04d00a9016e009805a821b004c0864241809a0902012c04d004904de009813685db013489e42eb809a104a173c04d222d01be009806e833f01340cf42a5809a0a92170c04d089d0b7e026876485bb004c4ee42db809a1dba16cc04d12850b560098a8485a7004c62b42d1809a22aa166c0130b5d0b2e0268aaa8593004c2c642c7809a6392160c04d2c090af60268b5c856f004c4c942b5809a5912156c04d2b4d02ae02680aa815f013405742a9809a2c9a151c04d16090a760268b0c850f01345ab427d809a2dc213dc04d16c109860268b2a84bf01345a6425d809a2d4212dc04d1649090e0268b2e847f01345a4423d809a2c7211dc04d158908d60268ad48453013457441ff809a2baa0f4c04d166507060268b7482b70134598414d809a2dda065c04d169d031e02684a48167013459b40a7809a2bd204bc04d16a501960268b4a80c3096c026c04d0f2a07fca6b806500c21e541444061ab16018404b81c12a624f342cf859b009a1e549c6814d09da14eca5c89cb2c36562c00f82ab03fe4f340534097809a1e549c6809700c1029eac5801f01661e5402681e880cb54c4026879503fe562c00f80c70196029c9e6806481974f3450e40a78ada032c0098061279a02cc3ca804d0fe6029c0ad937a83d3410468480c70b621fca065c0cb03d107b6a1a8b8e833b1e0c01d418f831e00ea093c19d0a0a01d4b77803b0ada012428783f10dfa012c2cf859d0a8214b402f812703da13ac474884900fe0dcca4b8e6d004e28346ce419d8a0a0114adf850f033901d63ba8074844b55142b44221808e0cecb6c407b80f618fc45788b31176248422493290a8e5aea0fec1d3000d064e10a8e8481e700a47a340d98e9e17440cc4015b25e03cc108801301fa012416780152a3a4f340ed98e91c620abc9e786990d2e1a5406c81fd0bd65c043768a9f05b9005607980152dba03f41088e84802b03cc3ba8461002a03cc404804901fa40f488d82cf029a064c24f8af509060dcc0f989e7044206fc6544221905a4e6465b8c7d04c252ba0c9c19301e703f40794211844201241084221842203f4223421781fa5fea108c0fd101251dc103c14d2c0a01c607e98e900e106febb0890902ce06fa0fcc1af283107a63ca804d26f503de10385010ab5029607e80a501ed07960148a211e8d074621e843902bd038601880e08383010c15c41bd861a1cc20d1c0fd055d068607e88f2832701240afc0fd0dad041e33f80fd803e643207bc48301ee22ac20e825e81ef007c9e840efb25e4f1400f82af03be0aac1668043298a611a062c0c501de03dc11f8a211e9103de062823f10b903be062823f10ba2884a568f58818b03bc51080c481df448c0d240c583263c12059c04d028901863ca80fd009b610c21b81ff014a01842158795009a0534003815f09a6562c1cb835f06ca031452d80ef016609dc053802901ee28ec0288d23229e348207bc0292c0653140e040b38f2a02940148437018a01841128f57000e562c0269843072e0d9407781ff1b160d7c0af84d30856053408380b301ee4f14b0f40f79ca2670402882208167610c25080b3014a031403082252225031624c8437000e610c0ff80a500c212843ca972d01ee4dbc7f685d7018a2a3c10f8462818b07fc3ca80f72e5a10dc003936f1fda175c89380c52b160294250814d2a620ac49d7803f20560aba0afd58b094206840af953100c9068621b8007009a610c030839706ce07fc21584a10f2a5cb49b787b727a63fb451c81910052471401d41918b2e17442cf415f886e001c026984300c20e5c1b28d8b06ce) (q (ReplayFast.packedGroup 6 0x330c07687cb0f2205c2046c021055500e602a80410022041c010880d0072023466181c32cde2972046c03900aa00840208107101a0044280978131262974043c02900a100e600a8055001e4f3401c8087020e0f7440680f905b60234280978101de397c173408d804214f408381cf325e0e5c046880d0f961e2c6618c070f9a0aaa046c107101a1f2c3c6966f0042638a043c1070f1e16449e74055820e0bcc010c02100aa2f12035c7270445010e0248296804300a40104035802a031a010c021061a2f12010c04500d602ac15380590042134c15082eb04ee00d436387ab011900d603580ab054e016401082a10086480c01a84d307f622cc49088af263617dc8db80bb242658fc025404380860a9c03580ab057202c413b82a10042213404380b52c9646a48fb80590f5617d42a389f881630a9c02c80ab0f5609dc1ac85d3016102d602c80b50ba619048d491b7236200d450340b586d2016426980b5240617dc01a934d07f502d60eb805906b23d22055c02103ae03ca041c827041a083c32b406b8042010ca6280ab02be020c01493cd0c9e0f5c3f38225143a43ca010c029016a008402ac003325d008602a80b5039e4f34021872d14721bb4010859705d6015401d80b5039e1cb4376806a8043008405540b5a79a015402180bb016a16641118003326204ec1ea40b580aa00ec1759419016902ee021815e816b037c05087ec811b417482185f707e64d2c757406ba832037a02ac03b00520a8402182a705d601ac3e88cc30b264bac15a80ab0bb6064400a938108ca389402a406ba8320bac0148a5731e5008e00a8023020e01ac1758029007a011c15c842500920abc0a99435011a4f44148964324d20b4453c810c811b0054023853d0a8208841688ecb0119008e00a806b0092008a046c103021e0432035c029020e10c40248efd010226ec035408b80e23bf2035c4d100d50206510801f02c201c6040819300e20cbc07940819eb2022403ec215017501c610a806b00e200f4218805900fa1abc7aa407d802a0ac46554071885601ae7a4806b015e09dcc55406b842a3a14c55405d84ee02ba02ccf57005e065421e864f06ad005e29a963c802b07440938015321a01f407e80150052016402e990d000e2054045818300e2020434a800d002e0e2498782711d8e0a14046401584ee643402e801508c2012c03580bf036a02d42158212816b134c014990d00b21aa407880b501c244c47a640e180ba03847f440b5b21a012410b817500b203f405a84f1244a158c50540e181e202d4044814323f9023607e86a91eae3d340708f4880d718dc1c7806a80b30164c8680e9011a045c0cc8006811b017404681828333017404641658bae28ca074d90d000619b4074821e824f10c409340e980ba068a05bc30d28f1027e05b80e880bb059421b990d02ca18cc31b81a100ba027a0b8ca63071229720b6d10d21fa1eac887416581162054103416180820bac179407580ea63420afc087015504be2df898881b31ea419984e5025d02ee0248a4880c766ac03180bb01b104de406815e81775e24299943480c710dccd5805f071202ec299852908722c3c01d838926920bbccae833b01e61e7c0258063216d0366bc4838905de02ec29a805f01b207cc09b8145020e0b442998529081a11f4156803b03ce3f541c3862d0e0618ac3138da714f6359c637857b1bfa46e49358735036504de29a8029048d036605d838926920b94177825f0166036429a805e81b307d406c852b0076374c02540d983ea09741768387050614a401d40bb820e00a405d80cb04be025c9fd805f00960a940e7819d04ba0bb41c3816107c502ee05d8dab1b5e14cc29a8db10316017a05dd3fb009602ec40683890a5210340b4813701b102ee02f81cf005202ec6d38dad1a5a360a05dc1cf020e00a40b28da91b0a067405d416583160ba46c0416185a214a401d8483020e097c0fa8283012e058416d8fdb00950586294840d2f120e2423e81991faa0592075c0eb279a05b2075c16101d6012a0b6c1cf002a07cc0b68d491b4e36a431688012f5505b60b681cf045a00540d8814f0096041c0e7802903e606740b881b7261a28fc6d6419d8ada15f40ce41b19a96062c6a6417183e605c40d888431b5a241c9e14161839e00540b68d211a460e5c0c593d11a3d03ae0b6830d070204940758161077e0ed40e2810703c600540e78397034a0f640ed82951aca359c0c58d6883c707cc6a78379195e053ca81817119ee21049cc888f01b507160f9816d27a2080c1cb81cf1a9e0de4657814f2a3a540c0b88daf19ee210405c98be82c305b4186812502c2009a075c3c307020c340b68029038a03ac0b0c16101e507160b6830d024a00a40d281611e8903ae0b6830d072e0494075414b8d060dda04ad25d2f421f8420a4061839e348a005c57f27862414495939512062264487848b0ffe0f3ccdb8d71033607143c3934f012a1ed4371814b00c2052405b800a839f072c403853b020e14fc81241cb8eea1a3205ac4ff0169037609480dc81370b5c04d41a7803e100a0bec1dd02f9060e07e8d5082ef041c9e7417581fa63a206dc2d701b50576186815c82d3041c812415f820e0a2a0abc273012d04fe2fb874c825f17e49a981cf298d049e215815e8133012c656809904b9041e00f992f014b) (ReplayFast.packedGroup 6 0xa7401f805f031633d40258029039e33dc2bf81d5300d00fe7838029053a012c9e68cf119ea02c43168a19142a122c0f7805d0a7a025492e98fd19da1a14383870302d500deb3a82d8806702e43448881273220cc49685e9053227f45fb4023806e008c0194037804664c4014806100920152019c02908620124299853b01ce0a4a018c1a1070e0df407e4017805200cc00b810706d24eb401b4017806e141c01b82eb0222016c02e8017020e00f402c8099019619a409c8925116e022a00bc037008e10840838031007e49a401b8047021e0b7427980d3006601740bf8189002e06042b081ab00ee0234104403fa79a00d2018c03f006e0bac023811100b600cc011805d020e016403d80c903663d247a88ec709aa00c4128896b116a174c49492f91eb20d1c284818700c23d0c18780f280f701743348925116e022c7a4403f806600fc044801f06d100fe9e68037025a02240198111004600ac21580e506e6063408e803b00be14ec294803f1b5636c496c8d9c807f022400f87d0806f044401b8023149100de04081111df900ce01180330b7e00fa019c503004601740838059006604441758037005600f402d81b90bda00ec03d808b116222cc40e89210cd2199c2e7862f0e064eb47ac407b822201fc7a4405b804604447aa40378222008c7aa8503006650641758111084201ec01a9953006e11cc0c08f49006a11c422e803b020e044402c808b115e206c7a58f510c0a101426d85131eb2151402d80f680f704447a4850300660bac088810700b2022c03d81111e99022e1288ec680f7041c02c82eb0222017403d8ec68067041c08880330212022a019c111004600cc524419f81e207fc13e819f325505de16381768373041c04c40e7899a039a091cba102460a8a0dbc6290cbe1af20c7c00300c1002e0cd87fd091615fc945800a826f4f3409b41758346462a034c06902d1009e193802682e305c41c3805e81cf0d3c073806082d303b403040d181a20d4c0304123833233540c58cce823f0bbc03040afb26201869e680610479002e005811f09510186030853b1a46018468f80af031614f402f406180c2346207fc2d301fe071a005d3c3120a4e540fb800b02460722030c04b02d2348c783817502d201820bac4d31a3e15f42cf81410052063c833416b8afa1c043ab97c32cf61a0c9ab416982ea67540ba8d1f03e202bc2be84d3101a05a437e862d02d505d62698d1f0b3e15f40578175036e0aa431682e3007a10dc91141b78ea6134c39880af02ea1c0c96b84370c5a4b8a0dac73906fa26120d9c111022506c6017811282eb4f340ba408d811a0aba085c10b0e1203c201fc111007d06be07e823b2cea2e8a0d1c3871585068606f837b027505c611a837b03d1036602e819881331adc04c40a989ce0cc4004405d8152041c02e8e848153041c13f80a900b209dca2880d8804710f421b802281b302a4763829f01e501e611584e3051100fe9e8802b806600ac03c8f488057007c01e82530066000c10f8033000600ac06c801f00b24efc459892104ee19a43cf8f590042000c044877527ba00fa015c02b00624c3c0108ec681b305c406c8f5482e300cc00180ae81b3007c02c93bf11662484019800703a6000c0388277043a09a2038c65d0cd2173c3828f3480673bf4019801f00b2020400e807101b20a6c7a340d9803e01648a2821910ce22dc9df822a80e3020403880072746456a038c43f006700f4019803d035e107400f8059008a3d547638efd039a3d2c7ac803b00e2093c06c8ee31e9a137c27a8f5081b33b8c7a98efd01b23b1a0a2c1710289005600a863880270054009404f802a013a0cec0150371066600a8caa807f005401f4195802a234a0c9c0150495055e00a8156832300540ec402d802a00b20c2c0150309060e00a882082eb005416d4171802a0b420b0c0152971057e00a976c82b700541564153802a50d20a6c0151aed050e00a8286827700545fd4127802a318208bc01517e9043600a827a8217005412d4103802a08a207ec015177903e600a8b8881e300540e040ef802a056a074c0150299032e00a80ca81c700546eb40e1802a377a06fc0151ab9031e00a8c5a8177005463440b5802a319a058c01519e502be00a8d20815b00545fe40ab802a3762052c0151abd016e02d8049000d016e3e187bd13c20294393805b0b7e005422680c6814b029406a87c707ba02940e587c31ba9029600a847130ce163c06340998d5e016203cd419035e02b2039c1fd010500961588029076226ec0c6830d028214dc00a8079014a02641b9802900b24ec401280730216038c0558705014e07dcb9b93028157005402c810b01c64ec465582a3031614f45d04025802a01e405280990052016408580e3004a055c1e087da804b005404c802900f2029402c810b007a00949d880e306e614f410e80410e0a017c04b81f5037d009604c802900f20294012843903990096186802507610266014830d1376546414b407980520054c978373020e1f440578467039e01e404c950b2cde02ac6028cab1952200405883b5193902c62b6977b00bd02ae02c829f03c901e67f98fe706620cbc7d6821d1f89015602a8041061a52ec19880f280ab0c34a5d8ee280830ec418694bb1eb100e61af8078802301540088041325e00e4393880d020e)))) (q (q (ReplayFast.packedGroup 6 0x14ec00e80a901561bf404a85290a6e14f4022802102220dcc01584832866017c04380f30d661a0431685c68153006c04883a70a7614f402280210222007413b80a3000e0d7c09580f301ae1f1432b80a91dc902461058044810f02ec06380b5095e049a022c53d003a001c29d80a306be021a00ec4d3003609dc0488025031e06b40178131189e01148a2822b003a0fe445c88b311522484071850105121ebc54b83cd0376033a071cc4f02d259f43d5816307921b7c1cc82b5061501160c78045035900160258005003604dc3e840098036015c0108fe509a6016413b81a523be17b402991d700124752070c30d2d3500b6159802c80f70acc03d4037856600da000c2b3000100fe07f803e80730c3401c4063861a0acc0b2406180c6018200cc01902d9037e1868222800b001403040dd861a09a206dc30d03290366cdd803e81a70c3413640cf80320802065c2b302f903261598158818b01840a3803e81830c340d440bf8ae200fa05ec30d155902e6186821e81670a4401f40b1861a587a056d82100c102ae18693dc814b0acc1869470813b1c7c030409b867a018204cc0192215025e119803e8127099401f408984c600fa042c2c5007d01fe10d806080fb006412a40778032406a02dc0191df9015e00c90fa80ab0acc13a404d8dee0662023c1f3008d00d600c80c52031007e08b862d17ed00660838017042a016c0148019002e007a00cc05500b217e402e801902220854030801701da01243ba80071e86313c015804d0856040411580cf027e219c14488b70a0210842df8179006a09441408ec72b6e08e202ac0590032044410a8017003e018415880ed008a00140248f43189e0134015822b020204fc0978288809b044477140258722018200fc05500920094126801e804b0064088915a803f44bc00cc111042a00642188a49003201140128339042a00642188111072259f400f8131189e1eac9e68393012601740d38029033201340918f5501d618b45ec4025803210c4088821514920064022801f00320854012850f2d36142c02b4025820e018410a8024804f02e405e809c8033044410a801900c2009c03b80890092313c19681051dc501de00c8061002e0156088826f01e5009e10a80770032005c013401980fe006421284372b624f340a240198052015403080190092085400b83b08033005c014805500c201f410a83b1000e5b1400c874480ab00a4088807d066e007c10a8339074a0c3402e80cf10ce22dc00e807f010a015413c407f80fa00a400f805902220cdc10a8339074a0c3402e80cf10ca229403f92012702024cafb839907921eacb3e409386be001a03fc05d02220854a3f822a80ef012403b407d802e085402dc05b01a1009e0888061004e069419682151f95016e088807c80ab4efc02c40278642009a027d64d2bf201ba000c1e90002090a023c1552a09000e0248003275e0154030402d805a00fc0278373008e073c1c98775071e018400b805f02be14ec01d80f50e3202ac12280a4808f013c1b9802d000200a401f85b300b603c409d80e3008e5332027c02d01b20004014803f00fe03c409d80e302a2013c0d8407f80fe14ecc98819c80ff00bc079807f039e02b407c83c3015d01fe1c080ae809f5d4401882ef029a02d405c83d300b616cc0cd8149105a541404d8093009d011e422816702b65412016c533008e00b40008029007e041c02d80f12a0a20bc416816711224e64484807f0e9e064c2db856d2f021744294819080ff03c401880df029e036a023c0010b6614cc0ad402d800214cc09d400180be00a4000805b005a200c2de890902ce00fc1c39505008e5c940864047805a572c000803f0052016c40185bd1212059ca8280ef1206233448388e70ea616cc03f80630a52574401d84a700c2042c09480dd09d2011c074407f880211b42068142805b017c241802d005e01fc311843f2eea03ea03fc02d00fe07e40178623149101fe016862309060196014802f0055012e05f8060805b00b400080ca808f01fc081402d870e000406c8029007e016c01685b9120e2424436816704ae026c10a8093035900b60008029005e011c2b681070dfa1f440168058800300fc1e9802900b61a2402580650132017c2d9809702ae0e1c245862d000202c2032c62d007e1a24014805b30fe122c025862d0052041c0698064812f041cc49966f0ada1bf42dc943b14ed01963a980652cde0b2c0a0818520d1019603087530e620af400b80408097026406480d3091600fc3448803012e030402580650166106c05840978132122c02f83870192034c014803f0d1218b41e980b1012e00064018737126200043d1969681a7017c3a985b301a6018c2a240d3807e1aec245826081930324030805f02f600ea064c06100be0e1c316803f0d12200c1e9802900b6134c06487372e72334c49880012d2e0494090894d0f4623c45cb854b0dca162425b40c98132122c058c529047d0266014805b02e600fa04ad503007d02461c48060809f04442418b930222120c083804f010264bc04880612ea2060c2624091835a0bbc10d83d7011a12243f480912c2a08bc178408b81c20e1c08b40818062122c0ba407f8ada15cc0bb400b877a002a03dc1a3070e0df40d74077802e034202dc1f500bd011e7aa80491eb100fe9e68cf10162) (q (ReplayFast.packedGroup 5 0x3252008c0011999003e0008b9a801b000465c40098002029a002c01700850006000843d0002012400b8009000a00a414b400980020014011801b27a203440348161002a01fc0a98613015a0024c9783d5011a02cc7e181dd03be00a4012801300ce099c0b8879700de020400e40098002001406880210862006c13b8029034a01648eb8fe523aa21740614005800210f4000877d00020014001c0290005001600b80050002012401483b0800b000402483730862063c00b8153006a00ec000818f0092054c00d84370266012c9e6801102ae00a400c4001802e04440038005325e000400492dd0d1a0f541eb80b7016207743f48b0f00ea0db451680de8013000400281b3026a03ca000c111000a0f540ee80ad000e02bcc97800927a200342a2800f261600040278168801f02b4057800527a20024030854480030b9405680af27a2006c0468007161e1514010822707ae1fa41ea81dd04b24c2c21f8525090657dc06c8029001e017c34480470576000443e837b13bd003600280ad161e5064004c111000a0f5c3fc83d503d6006c046825925ba001c113992f001a14ec9e8802932ea014c004843f004a120c34482bb11024e64485892d05c24e0c0f0801f008e067a00ec7fd003a092403d8033006d0096016808a803b1a241e995d3008e252c3d282370279003e01881b2801b001429d992f016602fc1ea80890126076c0ee800d00fe003c04d809d21b6025c2f089390235003e00280bf001a02b405980c50a76003c0d9803105c605c2007c005001a044405680f3016602fc062992f0a76006c02c80090f2e1eac7ac400d800a02b4587400580520014007800d279a007403280070192032c01280a503a60e3c04180a1011d00961d880e100a10076002800f001a542c03683b1071a0294003400580520012007c029012a0034002800f0d9e007429f81cf00761dd48b0401d8036003404a8005001e0074a85880d01460234060800706be0d9c04280d5010500760068095000a003c0de8072801f003c1c7815c801f026403b800f2a162f9c31680da801f06f44fa8039000d00160068025279a063c0d6802f00ee0904002859f00f200ea006c029004e006c006808d039e542c022801d0146001c1af80633382020c02a800f00d5009e014801b001a02340498095278a07740e7950b008a0074051803f000e0d7c041400d81220114010801d09a6006c13b853d0a7614dc0158373014600a4032800706be01642418227001a0e9c0138114801b02dca62800d0e21009e08c874b02de01041fc88b9116620ac490802700e21a2415f86ad0c5a220416f890b008e0b8400f402b8052) (ReplayFast.packedGroup 3 0x17400d8111031e64bc00e800b0022010c007401d8036063c346401b805200bc02d401980ba00e200ac039004206d40114001807263ec4848933091606dc0fb8167013e241c47788050c5a18940008019002a00742bd840b0e7612acb58885b0cb6052a005c03f00be00e40c581130032006c015811f003e002c0184043870e044a000c001009900fe00081228077000406e40398002066201bc001019900d600080d280670004b6e403180023012016c00106e900ae00082c2804f000405e4025800202e2011c001193500860008cd4803f000464f401d8002331200dc001141100660008a04802b000464c40138002))) (q (ReplayFast.packedGroup 2 0x2003c01900ba000c0058005071a0dcc00b8f0700520044009862d036a253c437853d00fa00341138709000e0124020400580ba005c78380290d4e065c016802500ad000e005802f000a00a402d93af005200ec02d81d30006001a002c05d0016001401381b0800b00a401b838f000a0094587400b815a) (q (ReplayFast.packedGroup 1 0x542c00a400180ba002c0018005002e3c1c014879f000200cc020853d0069000600c805d0016000c0028029000e122c01e8437071a3c1c04c853d0a6a) (ReplayFast.packedGroup 0 0x9e6805d0012006402e80031e0e002c002838d000e63ec48389490002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38135 : (runProg 6 (evenMask 217) (s38135,get4 s38135 0) p38135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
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
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h38 h78 h88 h94 h96 h100 h102 h108 h114
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3269 63),(R Z6985 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),Z4302,(R Z7529 u88 88),(R u79 Z793 79)⟩,⟨Z1765,(R Z5073 u78 78),Z1765,Z1765⟩,⟨Z2594,(R Z6019 u4 4),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z221 65),Z3542,Z7106,(R u65 Z221 65)⟩,⟨Z1081,(R (R Z4615 u38 38) u102 102),(R Z7705 u94 94),Z1081⟩,⟨Z2029,Z5327,Z2029,Z2029⟩,⟨Z2806,Z6547,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R Z7206 u88 88),(R u1 Z414 1)⟩,⟨Z1280,Z4796,Z1280,Z1280⟩,⟨(R u108 Z2174 108),Z5496,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2968,(R Z6752 u4 4),Z2968,Z2968⟩⟩,⟨⟨Z599,Z4024,Z7340,Z599⟩,⟨(R u20 Z1408 20),(R Z4908 u78 78),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2367,(R (R Z5792 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3124,(R Z6841 u4 4),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R Z7042 u94 94),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4348,(R Z7556 u88 88),(R (R Z913 u84 84) u114 114)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5108 u78 78),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2645,Z6091,Z2645,Z2645⟩⟩,⟨⟨(R Z272 u38 38),Z3596,(R Z7127 u94 94),(R Z272 u38 38)⟩,⟨Z1108,Z4680,Z7747,Z1108⟩,⟨(R u100 Z2074 100),(R (R Z5382 u38 38) u102 102),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z2849 127),Z6623,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z462,Z3813,(R Z7227 u94 94),Z462⟩,⟨Z1299,Z4820,Z1299,Z1299⟩,⟨(R u108 Z2219 108),(R (R Z5556 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3003,(R Z6772 u4 4),Z3003,Z3003⟩⟩,⟨⟨Z643,Z4092,Z7395,Z643⟩,⟨Z1471,Z4951,Z1471,Z1471⟩,⟨Z2401,(R (R Z5808 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3182,(R Z6879 u4 4),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,Z7067,(R u65 Z66 65)⟩,⟨(R u20 Z972 20),(R (R Z4436 u38 38) u102 102),Z7596,(R u20 Z972 20)⟩,⟨Z1871,(R (R (R Z5158 u38 38) u78 78) u102 102),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6199,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3647,Z7151,(R u15 Z318 15)⟩,⟨Z1155,Z4736,Z7786,Z1155⟩,⟨Z2116,Z5404,Z2116,Z2116⟩,⟨Z2884,(R Z6714 u4 4),Z2884,Z2884⟩⟩,⟨⟨(R Z508 u78 78),Z3848,Z7253,(R Z508 u78 78)⟩,⟨Z1328,Z4847,Z1328,Z1328⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5597,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3049 127),(R Z6792 u4 4),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z693,(R Z4142 u78 78),(R Z7442 u94 94),Z693⟩,⟨Z1518,Z4990,Z1518,Z1518⟩,⟨(R u108 Z2492 108),Z5833,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3214,Z6901,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R Z7087 u88 88),(R u65 Z128 65)⟩,⟨Z1051,Z4496,Z7660,Z1051⟩,⟨Z1983,(R Z5187 u78 78),Z1983,Z1983⟩,⟨Z2768,(R Z6371 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z369,Z3701,Z7176,Z369⟩,⟨Z1198,(R (R (R Z4759 u38 38) u78 78) u102 102),Z7849,Z1198⟩,⟨Z2153,Z5437,Z2153,Z2153⟩,⟨(R u49 Z2920 49),(R Z6733 u4 4),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3880,Z7291,(R u79 Z550 79)⟩,⟨Z1370,Z4891,Z1370,Z1370⟩,⟨Z2339,Z5652,Z2339,Z2339⟩,⟨(R Z3097 u44 44),(R Z6812 u4 4),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4186 u78 78),(R Z7510 u88 88),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5033,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z5870,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3241 63),Z6944,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3292 127),(R Z6991 u94 94),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4307,(R Z7536 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5083 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2606 49),Z6031,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3559,Z7112,(R u65 Z232 65)⟩,⟨Z1085,Z4628,(R Z7714 u94 94),Z1085⟩,⟨Z2040,Z5333,Z2040,Z2040⟩,⟨(R u63 Z2815 63),Z6567,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,(R Z7211 u88 88),(R u65 Z434 65)⟩,⟨Z1286,Z4800,Z1286,Z1286⟩,⟨(R u108 Z2178 108),Z5505,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2981,(R Z6757 u4 4),Z2981,Z2981⟩⟩,⟨⟨(R u108 Z604 108),Z4044,(R Z7352 u94 94),(R u108 Z604 108)⟩,⟨(R u96 Z1421 96),(R Z4918 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2373 u38 38),(R (R Z5796 u38 38) u102 102),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3140 63),(R Z6846 u4 4),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7047,(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z4368,(R Z7564 u88 88),(R u20 Z922 20)⟩,⟨(R u100 Z1854 100),(R Z5115 u78 78),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u20 Z2660 20),(R Z6125 u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R Z294 u78 78),Z3604,Z7131,(R Z294 u78 78)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4696,Z7752,(R (R Z1123 u88 88) u94 94)⟩,⟨Z2084,(R (R Z5386 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2859,Z6647,Z2859,Z2859⟩⟩,⟨⟨Z475,Z3820,Z7236,Z475⟩,⟨Z1303,Z4826,Z1303,Z1303⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5563,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3012 u114 114),(R Z6777 u4 4),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z659 79),Z4104,(R Z7401 u88 88),(R u79 Z659 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z4963,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5812 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,(R Z6883 u4 4),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3439,Z7073,(R u65 Z70 65)⟩,⟨(R u20 Z979 20),Z4450,Z7617,(R u20 Z979 20)⟩,⟨(R Z1896 u38 38),(R (R (R Z5162 u38 38) u78 78) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),Z6219,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3665,Z7156,(R u79 Z334 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4742 u38 38) u102 102),Z7804,(R (R Z1176 u88 88) u95 95)⟩,⟨Z2130,Z5411,Z2130,Z2130⟩,⟨Z2891,(R Z6718 u4 4),Z2891,Z2891⟩⟩,⟨⟨Z512,Z3860,Z7263,Z512⟩,⟨(R Z1335 u94 94),(R (R Z4870 u38 38) u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2300,(R (R Z5621 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3057 127),(R (R Z6796 u4 4) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4155 u38 38) u78 78) u102 102),(R Z7491 u88 88),(R u15 Z727 15)⟩,⟨(R Z1522 u32 32),Z5000,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2509 49),Z5843,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3224,(R Z6906 u94 94),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z172,Z3496,(R Z7092 u88 88),Z172⟩,⟨Z1058,Z4510,Z7677,Z1058⟩,⟨Z1993,(R Z5191 u78 78),Z1993,Z1993⟩,⟨(R Z2777 u38 38),Z6419,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z378 u4 4),Z3715,Z7181,(R Z378 u4 4)⟩,⟨Z1248,(R Z4765 u78 78),Z1248,Z1248⟩,⟨(R Z2159 u44 44),Z5450,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2940 113),(R (R Z6737 u4 4) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3885,(R Z7308 u88 88),(R u79 Z557 79)⟩,⟨(R Z1388 u95 95),Z4895,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,(R (R Z5678 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3106,(R (R Z6818 u4 4) u94 94),Z3106,Z3106⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4258,(R (R Z7514 u88 88) u94 94),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),(R Z5959 u4 4),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3249 127),(R Z6949 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u96 Z3297 96) 127),Z7020,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4320,(R Z7543 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1798 100),(R Z5088 u78 78),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2622 113),Z6051,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3575,(R Z7118 u94 94),(R u65 Z239 65)⟩,⟨Z1089,Z4640,(R Z7719 u94 94),Z1089⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5343 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6587,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z7215,(R u65 Z446 65)⟩,⟨Z1291,Z4806,Z1291,Z1291⟩,⟨Z2187,Z5517,Z2187,Z2187⟩,⟨Z2989,(R Z6763 u4 4),Z2989,Z2989⟩⟩,⟨⟨(R u108 Z609 108),Z4058,Z7359,(R u108 Z609 108)⟩,⟨(R u96 Z1432 96),Z4938,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2380,(R (R Z5800 u38 38) u102 102),Z2380,Z2380⟩,⟨(R u127 Z3154 127),(R Z6865 u4 4),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z7052,(R u1 Z42 1)⟩,⟨Z961,(R (R Z4388 u38 38) u102 102),Z7577,Z961⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5122 u78 78),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2678,Z6143,Z2678,Z2678⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3633,Z7138,(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4716,Z7758,(R (R Z1128 u88 88) u94 94)⟩,⟨Z2104,Z5390,Z2104,Z2104⟩,⟨Z2872,Z6663,Z2872,Z2872⟩⟩,⟨⟨Z484,Z3828,(R Z7240 u94 94),Z484⟩,⟨Z1307,Z4835,Z1307,Z1307⟩,⟨(R u108 Z2275 108),Z5573,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3017 u114 114),(R (R Z6782 u4 4) u94 94),(R Z3017 u114 114),(R Z3017 u114 114)⟩⟩,⟨⟨Z677,Z4120,(R Z7407 u88 88),Z677⟩,⟨(R Z1499 u95 95),Z4975,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5816 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R Z6890 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,Z7078,(R u1 Z101 1)⟩,⟨(R u20 Z988 20),Z4460,Z7630,(R u20 Z988 20)⟩,⟨Z1913,(R Z5174 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2743 113),(R Z6295 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3689,Z7162,(R u79 Z343 79)⟩,⟨(R u20 Z1183 20),Z4747,Z7819,(R u20 Z1183 20)⟩,⟨Z2135,Z5415,Z2135,Z2135⟩,⟨Z2902,(R Z6723 u4 4),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z519 15),Z3866,Z7272,(R u15 Z519 15)⟩,⟨(R Z1339 u94 94),(R (R Z4874 u38 38) u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2318,Z5634,Z2318,Z2318⟩,⟨Z3068,(R (R Z6800 u4 4) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z732 15),(R Z4168 u78 78),(R Z7499 u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5023 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z5853,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3228 u94 94),Z6917,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3517,(R Z7096 u94 94),(R u100 Z185 100)⟩,⟨Z1072,(R (R Z4600 u38 38) u102 102),Z7687,Z1072⟩,⟨Z2006,(R (R Z5318 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2783,(R Z6503 u94 94),Z2783,Z2783⟩⟩,⟨⟨Z390,Z3722,(R Z7188 u88 88),Z390⟩,⟨Z1264,Z4786,Z1264,Z1264⟩,⟨(R u108 Z2165 108),(R (R Z5477 u38 38) u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2952 113),(R Z6744 u4 4),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z586 u4 4),Z3976,(R Z7316 u88 88),(R Z586 u4 4)⟩,⟨(R Z1393 u95 95),Z4899,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2351,Z5702,Z2351,Z2351⟩,⟨(R u108 Z3111 108),(R Z6826 u4 4),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4278 u38 38) u102 102),(R (R Z7520 u88 88) u94 94),(R u15 Z762 15)⟩,⟨Z1712,Z5048,Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R (R Z5987 u4 4) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R Z6957 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7037,(R u65 Z25 65)⟩,⟨Z889,(R (R Z4335 u38 38) u102 102),(R Z7549 u88 88),Z889⟩,⟨Z1817,(R Z5098 u78 78),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6071,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z261,Z3589,(R Z7122 u94 94),Z261⟩,⟨Z1093,Z4660,(R Z7730 u94 94),Z1093⟩,⟨(R u100 Z2063 100),Z5350,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z2840 127),Z6603,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3794,Z7220,(R u65 Z452 65)⟩,⟨Z1295,Z4812,Z1295,Z1295⟩,⟨(R Z2212 u44 44),(R (R Z5552 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2994,(R Z6767 u4 4),Z2994,Z2994⟩⟩,⟨⟨Z618,Z4072,Z7380,Z618⟩,⟨Z1447,Z4945,Z1447,Z1447⟩,⟨(R Z2397 u78 78),(R (R Z5804 u38 38) u102 102),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3165 127),(R Z6871 u4 4),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,Z7058,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z4408,(R Z7585 u94 94),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R (R Z5129 u38 38) u78 78) u102 102),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6163,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨(R u15 Z308 15),Z3641,Z7145,(R u15 Z308 15)⟩,⟨Z1148,Z4728,Z7767,Z1148⟩,⟨Z2109,Z5399,Z2109,Z2109⟩,⟨Z2880,Z6697,Z2880,Z2880⟩⟩,⟨⟨Z501,Z3832,(R Z7245 u94 94),Z501⟩,⟨Z1318,Z4842,Z1318,Z1318⟩,⟨(R u108 Z2280 108),(R (R Z5589 u38 38) u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3025 63),(R Z6787 u4 4),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z689,(R Z4134 u78 78),Z7430,Z689⟩,⟨Z1508,Z4985,Z1508,Z1508⟩,⟨(R Z2477 u44 44),Z5824,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3203,Z6895,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z7083 u88 88),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4480 u38 38) u102 102),(R Z7641 u94 94),Z1023⟩,⟨(R Z1922 u102 102),(R Z5179 u78 78),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6347,Z2753,Z2753⟩⟩,⟨⟨Z353,Z3694,Z7171,Z353⟩,⟨(R u20 Z1189 20),(R Z4752 u78 78),Z7830,(R u20 Z1189 20)⟩,⟨Z2143,Z5424,Z2143,Z2143⟩,⟨(R Z2909 u88 88),(R Z6729 u4 4),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3875,Z7277,(R u79 Z539 79)⟩,⟨Z1363,Z4881,Z1363,Z1363⟩,⟨Z2328,Z5648,Z2328,Z2328⟩,⟨(R Z3092 u44 44),(R (R Z6805 u4 4) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4178 u78 78),(R Z7503 u88 88),(R u15 Z741 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5027 u38 38) u102 102),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2531 113),Z5861,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),Z6929,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3525,Z7100,(R u1 Z200 1)⟩,⟨Z1077,(R (R Z4609 u38 38) u102 102),(R Z7695 u94 94),Z1077⟩,⟨Z2024,Z5323,Z2024,Z2024⟩,⟨(R Z2801 u114 114),(R Z6527 u94 94),(R Z2801 u114 114),(R Z2801 u114 114)⟩⟩,⟨⟨(R Z403 u88 88),Z3737,(R Z7202 u88 88),(R Z403 u88 88)⟩,⟨Z1271,Z4792,Z1271,Z1271⟩,⟨Z2169,Z5484,Z2169,Z2169⟩,⟨(R u113 Z2958 113),(R Z6748 u4 4),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3992,Z7325,(R (R Z590 u4 4) u44 44)⟩,⟨Z1398,Z4903,Z1398,Z1398⟩,⟨Z2358,Z5706,Z2358,Z2358⟩,⟨Z3115,(R (R Z6836 u4 4) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z789 79),Z4290,(R Z7524 u88 88),(R u79 Z789 79)⟩,⟨(R Z1736 u36 36),Z5053,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2548 49),(R Z6003 u4 4),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3264,Z6975,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3270 63),(R Z6988 u94 94),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4304,(R Z7530 u88 88),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1782,(R Z5074 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2595 49),(R Z6023 u4 4),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3543,(R Z7107 u94 94),(R u65 Z225 65)⟩,⟨Z1082,(R (R Z4616 u38 38) u102 102),(R Z7708 u94 94),Z1082⟩,⟨Z2030,Z5328,Z2030,Z2030⟩,⟨(R u63 Z2808 63),Z6555,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,(R Z7207 u88 88),(R u1 Z415 1)⟩,⟨Z1282,Z4797,Z1282,Z1282⟩,⟨(R u108 Z2175 108),Z5502,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2977,(R (R Z6753 u4 4) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u108 Z600 108),Z4028,(R Z7346 u94 94),(R u108 Z600 108)⟩,⟨(R u20 Z1409 20),(R (R (R Z4912 u38 38) u78 78) u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2369 u38 38),(R (R Z5793 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3125 63),(R Z6842 u4 4),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z7043,(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z4356,(R Z7561 u88 88),(R (R Z914 u84 84) u114 114)⟩,⟨(R u100 Z1851 100),(R Z5109 u78 78),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2647,Z6095,Z2647,Z2647⟩⟩,⟨⟨(R Z273 u38 38),Z3598,Z7128,(R Z273 u38 38)⟩,⟨Z1109,Z4684,Z7748,Z1109⟩,⟨(R u100 Z2075 100),(R (R Z5383 u38 38) u102 102),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z2850 127),Z6631,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z470,Z3814,Z7228,Z470⟩,⟨Z1300,Z4822,Z1300,Z1300⟩,⟨(R u108 Z2223 108),(R (R Z5557 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3004,(R Z6773 u4 4),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z656 79),Z4096,(R Z7398 u88 88),(R u79 Z656 79)⟩,⟨Z1473,Z4953,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5809 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3185,(R Z6880 u4 4),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,(R Z7068 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z974 20),Z4440,Z7604,(R u20 Z974 20)⟩,⟨(R Z1892 u38 38),(R (R (R Z5159 u38 38) u78 78) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6203,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3649,Z7152,(R u15 Z320 15)⟩,⟨Z1167,Z4737,Z7793,Z1167⟩,⟨Z2119,Z5405,Z2119,Z2119⟩,⟨Z2885,(R Z6715 u4 4),Z2885,Z2885⟩⟩,⟨⟨Z509,Z3854,Z7254,Z509⟩,⟨Z1329,Z4848,Z1329,Z1329⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5617 u38 38) u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3050 127),(R (R Z6793 u4 4) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z694,(R Z4144 u78 78),Z7470,Z694⟩,⟨Z1519,(R (R Z4993 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u108 Z2493 108),Z5835,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3215,Z6902,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R Z7088 u88 88),(R u65 Z129 65)⟩,⟨Z1052,Z4500,Z7667,Z1052⟩,⟨Z1984,(R Z5188 u78 78),Z1984,Z1984⟩,⟨(R Z2774 u38 38),(R Z6375 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z374 u4 4),Z3703,(R Z7177 u94 94),(R Z374 u4 4)⟩,⟨(R u20 Z1201 20),(R Z4761 u78 78),Z7850,(R u20 Z1201 20)⟩,⟨Z2154,Z5439,Z2154,Z2154⟩,⟨(R u49 Z2921 49),(R (R Z6734 u4 4) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3881,Z7292,(R u79 Z551 79)⟩,⟨Z1371,Z4892,Z1371,Z1371⟩,⟨Z2342,(R (R Z5674 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u108 Z3100 108),(R Z6815 u4 4),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4188 u78 78),(R Z7511 u88 88),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5037,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z5871,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3242 63),(R Z6946 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3293 127),Z6995,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4308,(R Z7538 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,(R Z5084 u78 78),Z1791,Z1791⟩,⟨(R u49 Z2608 49),Z6035,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3560,Z7115,(R u65 Z233 65)⟩,⟨Z1086,Z4632,(R Z7715 u94 94),Z1086⟩,⟨Z2050,Z5336,Z2050,Z2050⟩,⟨(R u63 Z2821 63),Z6571,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3762,(R Z7212 u88 88),(R u65 Z437 65)⟩,⟨Z1287,Z4801,Z1287,Z1287⟩,⟨Z2179,Z5506,Z2179,Z2179⟩,⟨Z2984,(R Z6760 u4 4),Z2984,Z2984⟩⟩,⟨⟨(R u108 Z606 108),Z4046,Z7355,(R u108 Z606 108)⟩,⟨Z1423,(R Z4919 u78 78),Z1423,Z1423⟩,⟨(R Z2374 u38 38),(R (R Z5797 u38 38) u102 102),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3151 127),(R Z6847 u4 4),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z7049,Z35⟩,⟨(R u20 Z923 20),Z4372,(R Z7565 u88 88),(R u20 Z923 20)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u20 Z2662 20),Z6131,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3613,Z7133,(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4704,Z7753,(R (R Z1124 u88 88) u94 94)⟩,⟨Z2086,(R (R Z5387 u38 38) u102 102),Z2086,Z2086⟩,⟨Z2860,Z6649,Z2860,Z2860⟩⟩,⟨⟨Z478,Z3823,Z7237,Z478⟩,⟨Z1304,(R (R Z4829 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u108 Z2271 108),Z5568,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3013 u114 114),(R Z6778 u4 4),(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨(R u79 Z660 79),Z4108,(R Z7403 u88 88),(R u79 Z660 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4964,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5813 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z6886,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,Z7074,(R u65 Z71 65)⟩,⟨(R u20 Z981 20),Z4452,Z7622,(R u20 Z981 20)⟩,⟨Z1897,(R (R (R Z5163 u38 38) u78 78) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2733 113),Z6223,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3670,Z7157,(R u79 Z335 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4743,Z7807,(R (R Z1177 u88 88) u95 95)⟩,⟨Z2131,Z5412,Z2131,Z2131⟩,⟨Z2896,(R Z6719 u4 4),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z513 15),Z3861,Z7264,(R u15 Z513 15)⟩,⟨(R Z1336 u94 94),(R (R Z4871 u38 38) u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2301,(R (R Z5622 u38 38) u102 102),Z2301,Z2301⟩,⟨(R u127 Z3061 127),(R (R Z6797 u4 4) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4156 u38 38) u78 78) u102 102),(R Z7494 u88 88),(R u15 Z728 15)⟩,⟨Z1525,Z5001,Z1525,Z1525⟩,⟨(R u49 Z2510 49),Z5848,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3225 u94 94),Z6910,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3498,(R Z7093 u88 88),(R u100 Z174 100)⟩,⟨Z1063,Z4512,Z7683,Z1063⟩,⟨Z2001,(R Z5192 u78 78),Z2001,Z2001⟩,⟨(R Z2778 u38 38),Z6423,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z379 u4 4),Z3716,Z7185,(R Z379 u4 4)⟩,⟨Z1259,(R Z4766 u78 78),Z1259,Z1259⟩,⟨(R Z2162 u44 44),(R (R Z5473 u38 38) u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2943 113),(R Z6738 u4 4),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z562,Z3886,(R (R Z7309 u88 88) u94 94),Z562⟩,⟨(R Z1389 u95 95),Z4896,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2347,(R (R Z5679 u38 38) u102 102),Z2347,Z2347⟩,⟨(R u108 Z3107 108),(R Z6819 u4 4),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z758,Z4262,(R (R Z7515 u88 88) u94 94),Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5044,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z5961 u4 4),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨(R u127 Z3250 127),(R Z6952 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3298 127),Z7023,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4324,(R Z7545 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5089 u78 78),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2623 113),(R Z6059 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z247,Z3577,(R Z7119 u94 94),Z247⟩,⟨Z1090,Z4644,(R Z7721 u94 94),Z1090⟩,⟨(R Z2055 u36 36),Z5345,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2829,Z6591,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z447 65),Z3771,(R Z7216 u94 94),(R u65 Z447 65)⟩,⟨Z1292,Z4809,Z1292,Z1292⟩,⟨Z2189,Z5518,Z2189,Z2189⟩,⟨Z2990,(R Z6764 u4 4),Z2990,Z2990⟩⟩,⟨⟨(R u108 Z610 108),Z4060,Z7361,(R u108 Z610 108)⟩,⟨(R u96 Z1433 96),Z4939,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2386,(R (R Z5801 u38 38) u102 102),Z2386,Z2386⟩,⟨(R u127 Z3162 127),(R Z6866 u4 4),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R Z7054 u88 88),(R u1 Z43 1)⟩,⟨Z962,Z4392,(R Z7578 u94 94),Z962⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5123 u78 78),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2679 100),Z6153,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3635,Z7139,(R (R Z299 u78 78) u102 102)⟩,⟨Z1129,Z4718,Z7763,Z1129⟩,⟨Z2105,Z5393,Z2105,Z2105⟩,⟨Z2874,Z6667,Z2874,Z2874⟩⟩,⟨⟨Z488,Z3829,(R Z7241 u94 94),Z488⟩,⟨Z1308,Z4836,Z1308,Z1308⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5577,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3018,(R Z6783 u4 4),Z3018,Z3018⟩⟩,⟨⟨Z682,(R Z4126 u78 78),(R Z7408 u88 88),Z682⟩,⟨Z1505,Z4976,Z1505,Z1505⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3199,Z6891,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,Z7079,(R u1 Z104 1)⟩,⟨(R u20 (R Z991 u4 4) 20),Z4464,Z7631,(R u20 (R Z991 u4 4) 20)⟩,⟨(R Z1918 u102 102),(R Z5175 u78 78),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6311,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3690,Z7167,(R u79 Z344 79)⟩,⟨Z1185,Z4748,Z7822,Z1185⟩,⟨Z2136,Z5416,Z2136,Z2136⟩,⟨Z2906,(R Z6725 u4 4),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z525 15),Z3868,Z7274,(R u15 Z525 15)⟩,⟨(R Z1340 u94 94),(R (R Z4875 u38 38) u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2319,Z5640,Z2319,Z2319⟩,⟨Z3071,(R (R Z6802 u4 4) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z734 15),(R Z4172 u78 78),(R Z7500 u88 88),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5024 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z5855,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u94 94),(R Z6918 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3521,Z7097,(R Z188 u84 84)⟩,⟨Z1074,(R (R Z4604 u38 38) u102 102),(R Z7690 u94 94),Z1074⟩,⟨Z2007,Z5319,Z2007,Z2007⟩,⟨Z2788,(R Z6507 u94 94),Z2788,Z2788⟩⟩,⟨⟨Z392,Z3724,(R Z7191 u94 94),Z392⟩,⟨Z1265,Z4787,Z1265,Z1265⟩,⟨(R u108 Z2166 108),(R (R Z5478 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2953 113),(R Z6745 u4 4),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z3980 u78 78),(R Z7317 u88 88),(R (R Z587 u4 4) u44 44)⟩,⟨Z1394,Z4900,Z1394,Z1394⟩,⟨Z2352,Z5703,Z2352,Z2352⟩,⟨Z3112,(R (R Z6829 u4 4) u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4279 u38 38) u102 102),(R (R Z7521 u88 88) u94 94),(R u15 Z763 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5050,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),(R Z5991 u4 4),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R Z6958 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R Z7039 u88 88),(R u65 Z26 65)⟩,⟨Z907,(R (R Z4336 u38 38) u102 102),(R Z7550 u88 88),Z907⟩,⟨(R u100 Z1845 100),(R Z5099 u78 78),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2634 113),Z6075,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3591,(R Z7124 u94 94),(R Z269 u38 38)⟩,⟨Z1094,Z4668,(R Z7732 u94 94),Z1094⟩,⟨Z2064,Z5351,Z2064,Z2064⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3799,Z7223,Z455⟩,⟨Z1296,Z4814,Z1296,Z1296⟩,⟨(R Z2214 u44 44),(R (R Z5553 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2997,(R (R Z6768 u4 4) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z621 15),Z4076,Z7382,(R u15 Z621 15)⟩,⟨Z1452,Z4948,Z1452,Z1452⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R Z5805 u38 38) u102 102),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3166 127),(R Z6872 u4 4),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,Z7061,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z4418,(R Z7586 u94 94),(R Z967 u84 84)⟩,⟨(R u100 Z1863 100),(R Z5134 u78 78),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2700,Z6167,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3642,Z7146,(R u15 Z309 15)⟩,⟨Z1151,Z4732,Z7768,Z1151⟩,⟨Z2110,Z5400,Z2110,Z2110⟩,⟨Z2881,Z6707,Z2881,Z2881⟩⟩,⟨⟨Z505,Z3842,(R Z7246 u94 94),Z505⟩,⟨Z1322,Z4843,Z1322,Z1322⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5592,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3036 63),(R Z6789 u4 4),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z690,(R Z4136 u78 78),(R Z7437 u94 94),Z690⟩,⟨Z1509,Z4987,Z1509,Z1509⟩,⟨Z2478,Z5826,Z2478,Z2478⟩,⟨Z3208,Z6897,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R (R Z7084 u88 88) u94 94),(R u65 Z118 65)⟩,⟨Z1025,Z4484,(R Z7642 u94 94),Z1025⟩,⟨Z1923,(R Z5180 u78 78),Z1923,Z1923⟩,⟨Z2755,(R (R Z6357 u88 88) u94 94),Z2755,Z2755⟩⟩,⟨⟨Z356,Z3696,Z7172,Z356⟩,⟨Z1192,(R Z4753 u78 78),Z7839,Z1192⟩,⟨Z2144,Z5427,Z2144,Z2144⟩,⟨(R Z2910 u88 88),(R Z6730 u4 4),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z543 79),Z3876,Z7282,(R u79 Z543 79)⟩,⟨Z1364,Z4886,Z1364,Z1364⟩,⟨Z2329,Z5649,Z2329,Z2329⟩,⟨(R Z3094 u44 44),(R (R Z6807 u4 4) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4180 u78 78),(R Z7504 u88 88),(R u79 Z742 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R (R Z5028 u38 38) u102 102),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2532 113),Z5866,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),(R Z6932 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3536,Z7101,(R u1 Z201 1)⟩,⟨Z1078,(R (R Z4611 u38 38) u102 102),(R Z7696 u94 94),Z1078⟩,⟨Z2025,Z5324,Z2025,Z2025⟩,⟨(R (R Z2802 u102 102) u114 114),Z6535,(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨(R Z404 u88 88),Z3745,(R Z7203 u88 88),(R Z404 u88 88)⟩,⟨Z1273,Z4793,Z1273,Z1273⟩,⟨Z2171,Z5490,Z2171,Z2171⟩,⟨Z2961,(R Z6749 u4 4),Z2961,Z2961⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4000,Z7328,(R (R Z591 u4 4) u44 44)⟩,⟨(R u20 Z1402 20),(R Z4905 u78 78),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2360,Z5707,Z2360,Z2360⟩,⟨(R u108 Z3116 108),(R (R Z6837 u4 4) u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4294,(R Z7525 u88 88),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1737 u38 38),Z5054,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2549 49),(R Z6007 u4 4),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z6980,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3272 63),(R Z6989 u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4305,(R Z7532 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),(R (R (R Z5079 u38 38) u78 78) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6025 u4 4),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3553,Z7108,(R u65 Z226 65)⟩,⟨Z1083,(R (R Z4620 u38 38) u102 102),(R Z7709 u94 94),Z1083⟩,⟨Z2038,(R (R Z5331 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u63 Z2811 63),Z6559,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3759,(R Z7208 u88 88),(R u1 Z424 1)⟩,⟨Z1283,Z4798,Z1283,Z1283⟩,⟨(R u108 Z2176 108),Z5503,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2978,(R Z6754 u4 4),Z2978,Z2978⟩⟩,⟨⟨(R u108 Z601 108),Z4036,(R Z7349 u94 94),(R u108 Z601 108)⟩,⟨Z1410,(R Z4916 u78 78),Z1410,Z1410⟩,⟨(R Z2370 u38 38),(R (R Z5794 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3127 63),(R Z6844 u4 4),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7044,(R u65 Z31 65)⟩,⟨(R Z915 u114 114),Z4360,(R Z7562 u88 88),(R Z915 u114 114)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5111 u78 78),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u20 Z2654 20),Z6099,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z276,Z3602,Z7129,Z276⟩,⟨Z1112,Z4688,Z7750,Z1112⟩,⟨(R Z2080 u102 102),(R (R Z5384 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2852 127),Z6639,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z471,Z3816,Z7231,Z471⟩,⟨Z1301,Z4823,Z1301,Z1301⟩,⟨Z2241,(R (R Z5558 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3007,(R Z6775 u4 4),Z3007,Z3007⟩⟩,⟨⟨(R u79 Z657 79),Z4098,(R Z7399 u88 88),(R u79 Z657 79)⟩,⟨Z1490,(R (R Z4957 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5810 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3186,(R Z6881 u4 4),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3436,Z7069,(R u65 Z68 65)⟩,⟨(R u20 Z975 20),Z4444,Z7614,(R u20 Z975 20)⟩,⟨(R Z1893 u38 38),(R (R (R Z5160 u38 38) u78 78) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),Z6207,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3661,Z7154,(R u79 Z328 79)⟩,⟨Z1168,Z4738,Z7799,Z1168⟩,⟨Z2121,Z5406,Z2121,Z2121⟩,⟨Z2886,(R Z6716 u4 4),Z2886,Z2886⟩⟩,⟨⟨(R Z510 u78 78),Z3858,Z7255,(R Z510 u78 78)⟩,⟨Z1330,(R (R Z4868 u38 38) u102 102),Z1330,Z1330⟩,⟨(R u108 Z2291 108),(R (R Z5618 u38 38) u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3051 127),(R (R Z6794 u4 4) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z695,(R (R (R Z4153 u38 38) u78 78) u102 102),(R Z7489 u88 88),Z695⟩,⟨Z1520,Z4998,Z1520,Z1520⟩,⟨Z2494,Z5836,Z2494,Z2494⟩,⟨Z3217,(R Z6903 u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R Z7089 u88 88),(R u65 Z130 65)⟩,⟨Z1053,Z4504,Z7669,Z1053⟩,⟨Z1989,(R Z5189 u78 78),Z1989,Z1989⟩,⟨Z2775,(R Z6387 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z376 u4 4),Z3706,Z7178,(R Z376 u4 4)⟩,⟨Z1235,(R Z4762 u78 78),Z7852,Z1235⟩,⟨Z2155,Z5440,Z2155,Z2155⟩,⟨(R u49 Z2929 49),(R Z6735 u4 4),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3882,(R Z7293 u88 88),(R u79 Z555 79)⟩,⟨Z1375,Z4893,Z1375,Z1375⟩,⟨Z2343,(R (R Z5676 u38 38) u102 102),Z2343,Z2343⟩,⟨Z3101,(R Z6816 u4 4),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z748 79),Z4254,(R (R Z7512 u88 88) u94 94),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5038,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z5872,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R Z6947 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u96 Z3294 96) 127),Z7000,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4310,(R Z7539 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5085 u78 78),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2610 49),Z6043,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3561,Z7116,(R u65 Z237 65)⟩,⟨Z1087,Z4636,(R Z7716 u94 94),Z1087⟩,⟨(R (R Z2051 u36 36) u38 38),Z5337,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2823 63),Z6575,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R Z7213 u88 88),(R u65 Z440 65)⟩,⟨Z1288,(R (R Z4804 u38 38) u102 102),Z1288,Z1288⟩,⟨Z2180,Z5507,Z2180,Z2180⟩,⟨Z2986,(R Z6761 u4 4),Z2986,Z2986⟩⟩,⟨⟨(R u108 Z607 108),(R Z4050 u78 78),Z7356,(R u108 Z607 108)⟩,⟨(R u96 Z1426 96),(R Z4920 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2375,(R (R Z5798 u38 38) u102 102),Z2375,Z2375⟩,⟨(R u127 Z3152 127),(R Z6861 u4 4),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,Z7050,(R u1 Z40 1)⟩,⟨Z943,Z4374,(R Z7566 u88 88),Z943⟩,⟨(R u100 Z1856 100),(R Z5120 u78 78),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u20 Z2665 20),Z6135,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R Z296 u102 102),Z3620,Z7134,(R Z296 u102 102)⟩,⟨(R Z1125 u88 88),Z4708,Z7755,(R Z1125 u88 88)⟩,⟨Z2095,(R (R Z5388 u38 38) u102 102),Z2095,Z2095⟩,⟨Z2870,Z6651,Z2870,Z2870⟩⟩,⟨⟨Z481,Z3826,(R Z7238 u94 94),Z481⟩,⟨Z1305,Z4832,Z1305,Z1305⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5569,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3015 u114 114),(R (R Z6779 u4 4) u88 88),(R Z3015 u114 114),(R Z3015 u114 114)⟩⟩,⟨⟨(R Z669 u78 78),Z4112,(R Z7404 u88 88),(R Z669 u78 78)⟩,⟨(R (R Z1496 u94 94) u95 95),Z4966,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5814 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R Z6887 u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z87,Z3451,Z7075,Z87⟩,⟨(R u20 Z983 20),Z4456,Z7628,(R u20 Z983 20)⟩,⟨Z1911,(R (R (R Z5164 u38 38) u78 78) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6231,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3680,Z7159,(R u79 Z340 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4744,Z7814,(R (R Z1179 u88 88) u95 95)⟩,⟨Z2133,Z5413,Z2133,Z2133⟩,⟨Z2897,(R (R Z6720 u4 4) u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z517 15),Z3863,Z7269,(R u15 Z517 15)⟩,⟨(R Z1337 u94 94),(R (R Z4872 u38 38) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2302,(R (R Z5623 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u127 Z3062 127),(R (R Z6798 u4 4) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4160 u78 78),(R Z7497 u88 88),(R u15 Z730 15)⟩,⟨(R Z1526 u32 32),(R (R Z5021 u38 38) u102 102),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2511 49),Z5850,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3226 u94 94),Z6914,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z178,Z3510,(R Z7094 u88 88),Z178⟩,⟨Z1070,(R (R Z4592 u38 38) u102 102),Z7684,Z1070⟩,⟨Z2002,Z5313,Z2002,Z2002⟩,⟨(R Z2779 u38 38),(R Z6495 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z380,Z3718,Z7186,Z380⟩,⟨Z1260,Z4784,Z1260,Z1260⟩,⟨(R u108 Z2163 108),(R (R Z5474 u38 38) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2946 113),(R Z6740 u4 4),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z565,Z3894,(R Z7310 u88 88),Z565⟩,⟨(R Z1390 u95 95),Z4897,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2348,Z5683,Z2348,Z2348⟩,⟨(R u108 Z3109 108),(R Z6822 u4 4),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z759 15),Z4266,(R (R Z7518 u88 88) u94 94),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5045,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5963 u4 4),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R Z6955 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u96 Z3299 96) 127),Z7026,(R u65 Z23 65)⟩,⟨Z864,(R (R Z4333 u38 38) u102 102),(R Z7546 u88 88),Z864⟩,⟨(R u100 Z1800 100),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2624 113),Z6063,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z249,Z3578,(R Z7120 u94 94),Z249⟩,⟨Z1091,Z4648,(R Z7727 u94 94),Z1091⟩,⟨(R u100 Z2061 100),Z5348,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2834 127),Z6595,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,Z7217,(R u65 Z449 65)⟩,⟨Z1293,Z4810,Z1293,Z1293⟩,⟨Z2203,(R (R Z5523 u38 38) u102 102),Z2203,Z2203⟩,⟨Z2991,(R (R Z6765 u4 4) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u108 Z611 108),Z4064,Z7363,(R u108 Z611 108)⟩,⟨(R u96 Z1439 96),(R (R Z4943 u38 38) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2395 u102 102),(R (R Z5802 u38 38) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3163 127),(R Z6867 u4 4),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,Z7055,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4396,(R Z7581 u94 94),(R Z964 u84 84)⟩,⟨(R u100 Z1860 100),(R Z5125 u78 78),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),Z6155,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z300,Z3637,Z7141,Z300⟩,⟨Z1130,Z4720,Z7765,Z1130⟩,⟨Z2107,Z5394,Z2107,Z2107⟩,⟨Z2875,Z6691,Z2875,Z2875⟩⟩,⟨⟨Z495,Z3830,(R Z7242 u94 94),Z495⟩,⟨Z1316,Z4837,Z1316,Z1316⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5581,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3019 63),(R Z6785 u4 4),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z687,(R Z4128 u78 78),(R Z7409 u88 88),Z687⟩,⟨Z1506,Z4979,Z1506,Z1506⟩,⟨(R Z2475 u44 44),Z5819,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3200,Z6893,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,Z7081,(R u65 Z115 65)⟩,⟨(R u20 Z992 20),Z4466,(R Z7636 u94 94),(R u20 Z992 20)⟩,⟨(R Z1919 u102 102),(R Z5176 u78 78),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6319,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3691,Z7169,(R u79 Z346 79)⟩,⟨Z1186,Z4749,Z7828,Z1186⟩,⟨Z2141,Z5417,Z2141,Z2141⟩,⟨(R Z2907 u88 88),(R Z6727 u4 4),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z530 15),Z3873,Z7275,(R u15 Z530 15)⟩,⟨Z1341,Z4879,Z1341,Z1341⟩,⟨Z2326,Z5643,Z2326,Z2326⟩,⟨Z3073,(R (R Z6803 u4 4) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z735 15),(R Z4174 u78 78),(R (R Z7501 u88 88) u94 94),(R u15 Z735 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R Z5025 u38 38) u102 102),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),Z6925,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z194,Z3522,Z7098,Z194⟩,⟨Z1075,(R (R Z4606 u38 38) u102 102),(R Z7693 u94 94),Z1075⟩,⟨Z2015,Z5320,Z2015,Z2015⟩,⟨Z2794,(R Z6517 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z394,Z3733,Z7195,Z394⟩,⟨Z1267,(R (R Z4790 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2167,(R (R Z5479 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u113 Z2955 113),(R Z6746 u4 4),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3986,(R Z7319 u88 88),(R Z588 u44 44)⟩,⟨(R u20 Z1396 20),Z4901,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2354,Z5704,Z2354,Z2354⟩,⟨(R u108 Z3113 108),(R (R Z6832 u4 4) u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4280 u38 38) u102 102),(R Z7522 u88 88),(R u15 Z765 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5051,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),(R Z5995 u4 4),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R Z6960 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7040,(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z4340,(R Z7551 u88 88),(R Z911 u84 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5101 u78 78),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2635 113),Z6079,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3593,(R Z7125 u94 94),(R Z270 u38 38)⟩,⟨Z1095,Z4672,Z7740,Z1095⟩,⟨Z2065,(R (R Z5354 u38 38) u102 102),Z2065,Z2065⟩,⟨(R u127 Z2846 127),Z6615,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3810,Z7224,Z459⟩,⟨Z1297,(R (R Z4817 u38 38) u102 102),Z1297,Z1297⟩,⟨(R u108 Z2217 108),(R (R Z5554 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2998,(R Z6769 u4 4),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4086 u38 38) u102 102),Z7387,(R u15 Z622 15)⟩,⟨Z1456,Z4949,Z1456,Z1456⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z5806 u38 38) u102 102),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3175,(R Z6873 u4 4),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,Z7062,(R u65 Z64 65)⟩,⟨Z969,Z4420,(R Z7587 u94 94),Z969⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5136 u78 78),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2701 49),(R Z6179 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3644,Z7148,(R u15 Z314 15)⟩,⟨Z1153,(R Z4733 u78 78),Z7781,Z1153⟩,⟨Z2112,Z5401,Z2112,Z2112⟩,⟨Z2882,Z6711,Z2882,Z2882⟩⟩,⟨⟨(R Z506 u78 78),Z3845,(R Z7247 u94 94),(R Z506 u78 78)⟩,⟨Z1323,Z4845,Z1323,Z1323⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5594,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3037 63),(R Z6790 u4 4),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z691,(R Z4138 u78 78),(R Z7440 u94 94),Z691⟩,⟨Z1510,Z4988,Z1510,Z1510⟩,⟨(R Z2479 u44 44),Z5828,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3209,Z6898,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z7085 u88 88),(R u65 Z126 65)⟩,⟨Z1046,Z4488,Z7646,Z1046⟩,⟨Z1977,(R Z5181 u78 78),Z1977,Z1977⟩,⟨Z2762,(R Z6363 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z357,Z3697,Z7173,Z357⟩,⟨(R u20 Z1194 20),(R Z4754 u78 78),Z7840,(R u20 Z1194 20)⟩,⟨Z2145,Z5428,Z2145,Z2145⟩,⟨(R Z2911 u88 88),(R Z6731 u4 4),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z544 79),Z3878,Z7289,(R u79 Z544 79)⟩,⟨Z1366,Z4888,Z1366,Z1366⟩,⟨Z2330,Z5650,Z2330,Z2330⟩,⟨(R Z3095 u44 44),(R Z6808 u4 4),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4182 u78 78),(R Z7505 u88 88),(R u79 Z743 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5030,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2533 113),Z5867,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3238 63),(R Z6935 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3539,Z7103,(R u1 Z206 1)⟩,⟨Z1079,(R (R Z4612 u38 38) u102 102),(R Z7701 u94 94),Z1079⟩,⟨Z2027,Z5325,Z2027,Z2027⟩,⟨(R (R Z2804 u102 102) u114 114),Z6539,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R Z405 u88 88),Z3746,(R (R Z7204 u88 88) u94 94),(R Z405 u88 88)⟩,⟨Z1274,Z4794,Z1274,Z1274⟩,⟨Z2172,Z5491,Z2172,Z2172⟩,⟨Z2965,(R (R Z6750 u4 4) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z594,Z4002,Z7331,Z594⟩,⟨(R u20 Z1403 20),(R Z4906 u78 78),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2361,(R (R Z5789 u38 38) u102 102),Z2361,Z2361⟩,⟨(R u108 Z3117 108),(R (R Z6838 u4 4) u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z791 79),Z4298,(R Z7527 u88 88),(R u79 Z791 79)⟩,⟨(R u100 Z1753 100),Z5055,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2550 49),(R Z6013 u4 4),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3266 63),(R Z6982 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3291 127),(R Z6990 u94 94),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4306,(R Z7535 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5081 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6027 u4 4),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3557,Z7111,(R u65 Z227 65)⟩,⟨Z1084,Z4624,(R Z7712 u94 94),Z1084⟩,⟨Z2039,Z5332,Z2039,Z2039⟩,⟨(R u63 Z2814 63),Z6563,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3760,(R Z7209 u88 88),(R u1 Z426 1)⟩,⟨Z1285,Z4799,Z1285,Z1285⟩,⟨(R u108 Z2177 108),Z5504,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2979,(R Z6756 u4 4),Z2979,Z2979⟩⟩,⟨⟨Z603,Z4040,(R Z7351 u94 94),Z603⟩,⟨(R u20 Z1414 20),(R Z4917 u78 78),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2372 u38 38),(R (R Z5795 u38 38) u102 102),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3128 63),(R Z6845 u4 4),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,Z7046,(R u65 Z32 65)⟩,⟨Z917,Z4364,(R Z7563 u88 88),Z917⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5112 u78 78),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u20 Z2656 20),(R Z6115 u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z285,Z3603,Z7130,Z285⟩,⟨Z1121,Z4692,Z7751,Z1121⟩,⟨Z2083,(R (R Z5385 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2855,Z6643,Z2855,Z2855⟩⟩,⟨⟨Z472,Z3817,Z7235,Z472⟩,⟨Z1302,Z4825,Z1302,Z1302⟩,⟨(R u108 Z2269 108),Z5562,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3010,(R Z6776 u4 4),Z3010,Z3010⟩⟩,⟨⟨(R u79 Z658 79),Z4100,(R (R Z7400 u88 88) u94 94),(R u79 Z658 79)⟩,⟨Z1491,Z4960,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5811 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3188,(R Z6882 u4 4),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,Z7072,(R u65 Z69 65)⟩,⟨(R u20 Z977 20),Z4448,Z7615,(R u20 Z977 20)⟩,⟨(R Z1894 u38 38),(R (R (R Z5161 u38 38) u78 78) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),Z6211,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3663,Z7155,(R u79 Z331 79)⟩,⟨Z1171,Z4739,Z7802,Z1171⟩,⟨Z2122,Z5408,Z2122,Z2122⟩,⟨Z2888,(R (R Z6717 u4 4) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z511 u78 78),Z3859,Z7256,(R Z511 u78 78)⟩,⟨Z1334,(R (R Z4869 u38 38) u102 102),Z1334,Z1334⟩,⟨Z2295,(R (R Z5619 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3056 127),(R (R (R Z6795 u4 4) u88 88) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z697,(R (R (R Z4154 u38 38) u78 78) u102 102),(R (R Z7490 u88 88) u94 94),Z697⟩,⟨(R Z1521 u32 32),Z4999,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2504,Z5838,Z2504,Z2504⟩,⟨Z3220,Z6905,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R Z7091 u88 88),Z139⟩,⟨Z1057,Z4508,Z7670,Z1057⟩,⟨Z1990,(R Z5190 u78 78),Z1990,Z1990⟩,⟨(R Z2776 u38 38),(R Z6399 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z377,Z3710,Z7180,Z377⟩,⟨Z1236,(R Z4764 u78 78),Z1236,Z1236⟩,⟨Z2156,(R (R Z5445 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u49 Z2932 49),(R Z6736 u4 4),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3883,(R Z7296 u94 94),(R u79 Z556 79)⟩,⟨Z1376,Z4894,Z1376,Z1376⟩,⟨Z2344,(R (R Z5677 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u108 Z3105 108),(R Z6817 u4 4),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z751 79),Z4256,(R (R Z7513 u88 88) u94 94),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5040,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z5955 u4 4),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3295 127),Z7018,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4316,(R Z7542 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5087 u78 78),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2621 113),(R Z6047 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3572,Z7117,(R u65 Z238 65)⟩,⟨Z1088,Z4637,(R Z7717 u94 94),Z1088⟩,⟨(R (R Z2052 u36 36) u38 38),Z5339,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2824 63),Z6579,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R Z7214 u88 88),(R u65 Z441 65)⟩,⟨Z1289,Z4805,Z1289,Z1289⟩,⟨Z2182,Z5514,Z2182,Z2182⟩,⟨Z2987,(R Z6762 u4 4),Z2987,Z2987⟩⟩,⟨⟨Z608,(R Z4052 u78 78),Z7358,Z608⟩,⟨(R u96 Z1427 96),Z4937,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2377,(R (R Z5799 u38 38) u102 102),Z2377,Z2377⟩,⟨(R u127 Z3153 127),(R Z6862 u4 4),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,Z7051,(R u1 Z41 1)⟩,⟨Z960,Z4376,(R Z7567 u94 94),Z960⟩,⟨(R u100 Z1857 100),(R Z5121 u78 78),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2668 u36 36),Z6139,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3632,Z7136,(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4712,Z7756,(R (R Z1126 u88 88) u94 94)⟩,⟨Z2096,(R (R Z5389 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2871,Z6659,Z2871,Z2871⟩⟩,⟨⟨Z483,Z3827,(R Z7239 u94 94),Z483⟩,⟨Z1306,Z4834,Z1306,Z1306⟩,⟨(R u108 Z2274 108),Z5571,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3016 u114 114),(R Z6780 u4 4),(R Z3016 u114 114),(R Z3016 u114 114)⟩⟩,⟨⟨Z676,Z4116,(R Z7405 u88 88),Z676⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z4970 u38 38) u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5815 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,Z6888,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z7076,Z88⟩,⟨(R u20 Z985 20),Z4458,Z7629,(R u20 Z985 20)⟩,⟨Z1912,(R Z5166 u78 78),Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6283,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3686,Z7160,(R u79 Z341 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4745,Z7815,(R (R Z1180 u88 88) u95 95)⟩,⟨Z2134,Z5414,Z2134,Z2134⟩,⟨Z2899,(R Z6721 u4 4),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z518 15),Z3864,Z7270,(R u15 Z518 15)⟩,⟨Z1338,(R (R Z4873 u38 38) u102 102),Z1338,Z1338⟩,⟨Z2313,(R (R Z5624 u38 38) u102 102),Z2313,Z2313⟩,⟨(R u127 Z3063 127),(R (R Z6799 u4 4) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4164 u78 78),(R Z7498 u88 88),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5022 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z5852,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3227 u94 94),Z6915,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3515,Z7095,(R u100 Z180 100)⟩,⟨Z1071,(R (R Z4596 u38 38) u102 102),Z7685,Z1071⟩,⟨Z2004,Z5314,Z2004,Z2004⟩,⟨Z2781,(R Z6499 u94 94),Z2781,Z2781⟩⟩,⟨⟨Z383,Z3719,Z7187,Z383⟩,⟨Z1262,Z4785,Z1262,Z1262⟩,⟨(R u108 Z2164 108),(R (R Z5475 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2947 113),(R Z6742 u4 4),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z568,(R (R Z3938 u38 38) u102 102),(R Z7313 u88 88),Z568⟩,⟨(R Z1392 u95 95),Z4898,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2349,Z5698,Z2349,Z2349⟩,⟨Z3110,(R Z6823 u4 4),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4277 u38 38) u102 102),(R (R Z7519 u88 88) u94 94),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5047,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z5975 u4 4) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R Z6956 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u96 Z3300 96) 127),Z7034,(R u65 Z24 65)⟩,⟨(R u20 Z875 20),(R (R Z4334 u38 38) u102 102),(R Z7548 u88 88),(R u20 Z875 20)⟩,⟨Z1808,(R Z5095 u78 78),Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6067,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z250,Z3579,(R Z7121 u94 94),Z250⟩,⟨Z1092,Z4652,(R Z7729 u94 94),Z1092⟩,⟨(R u100 Z2062 100),Z5349,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z2837 127),Z6599,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,Z7218,(R u65 Z450 65)⟩,⟨Z1294,Z4811,Z1294,Z1294⟩,⟨Z2204,(R (R Z5551 u38 38) u102 102),Z2204,Z2204⟩,⟨Z2992,(R Z6766 u4 4),Z2992,Z2992⟩⟩,⟨⟨Z612,Z4068,Z7374,Z612⟩,⟨(R Z1444 u84 84),Z4944,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z5803 u38 38) u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3164 127),(R Z6870 u4 4),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R Z7057 u94 94),(R u1 Z45 1)⟩,⟨(R Z965 u84 84),Z4400,(R Z7584 u94 94),(R Z965 u84 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5126 u78 78),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 Z2690 100),Z6159,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3639,Z7144,(R u15 Z305 15)⟩,⟨Z1145,Z4724,Z7766,Z1145⟩,⟨Z2108,Z5395,Z2108,Z2108⟩,⟨Z2878,Z6695,Z2878,Z2878⟩⟩,⟨⟨Z499,Z3831,(R Z7244 u94 94),Z499⟩,⟨Z1317,(R (R Z4840 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5583,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3024 63),(R Z6786 u4 4),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z688,(R Z4132 u78 78),(R Z7410 u88 88),Z688⟩,⟨Z1507,(R (R Z4982 u38 38) u102 102),Z1507,Z1507⟩,⟨(R Z2476 u44 44),Z5823,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3201,Z6894,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z7082 u88 88),(R u65 Z116 65)⟩,⟨(R u20 (R Z996 u4 4) 20),Z4468,(R Z7639 u94 94),(R u20 (R Z996 u4 4) 20)⟩,⟨(R Z1920 u102 102),(R Z5178 u78 78),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z6323,Z2750,Z2750⟩⟩,⟨⟨Z349,Z3692,Z7170,Z349⟩,⟨(R u20 Z1188 20),Z4750,Z7829,(R u20 Z1188 20)⟩,⟨Z2142,(R (R Z5422 u38 38) u102 102),Z2142,Z2142⟩,⟨(R Z2908 u88 88),(R Z6728 u4 4),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3874,Z7276,(R u15 Z531 15)⟩,⟨Z1362,Z4880,Z1362,Z1362⟩,⟨Z2327,Z5647,Z2327,Z2327⟩,⟨Z3086,(R (R Z6804 u4 4) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z737 15),(R Z4176 u78 78),(R Z7502 u88 88),(R u15 Z737 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z5026 u38 38) u102 102),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2530 113),Z5860,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),Z6928,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3524,Z7099,(R u1 Z195 1)⟩,⟨Z1076,(R (R Z4608 u38 38) u102 102),(R Z7694 u94 94),Z1076⟩,⟨Z2019,Z5321,Z2019,Z2019⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6525 u94 94),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R Z400 u88 88),Z3735,Z7200,(R Z400 u88 88)⟩,⟨Z1268,Z4791,Z1268,Z1268⟩,⟨Z2168,(R (R Z5480 u38 38) u102 102),Z2168,Z2168⟩,⟨(R u113 Z2956 113),(R Z6747 u4 4),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3988,(R Z7321 u94 94),(R (R Z589 u4 4) u44 44)⟩,⟨Z1397,Z4902,Z1397,Z1397⟩,⟨Z2355,Z5705,Z2355,Z2355⟩,⟨(R u108 Z3114 108),(R (R Z6835 u4 4) u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z767 15),Z4284,(R Z7523 u88 88),(R u15 Z767 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5052,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),(R Z5999 u4 4),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6971 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,Z7041,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u114 114),Z4344,(R Z7553 u88 88),(R (R Z912 u84 84) u114 114)⟩,⟨(R u100 Z1848 100),(R (R (R Z5106 u38 38) u78 78) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),Z6087,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3595,(R Z7126 u94 94),(R Z271 u38 38)⟩,⟨Z1096,Z4676,Z7744,Z1096⟩,⟨(R u100 Z2073 100),Z5361,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z460,Z3811,Z7226,Z460⟩,⟨Z1298,Z4819,Z1298,Z1298⟩,⟨(R u108 Z2218 108),(R (R Z5555 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3001,(R Z6771 u4 4),Z3001,Z3001⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4088 u38 38) u102 102),Z7394,(R u15 Z634 15)⟩,⟨Z1470,Z4950,Z1470,Z1470⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R Z5807 u38 38) u102 102),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3177,(R Z6878 u4 4),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,Z7064,(R u65 Z65 65)⟩,⟨(R u20 Z971 20),Z4424,Z7593,(R u20 Z971 20)⟩,⟨(R u100 Z1867 100),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2706 49),Z6195,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3645,Z7149,(R u15 Z315 15)⟩,⟨Z1154,Z4735,Z7783,Z1154⟩,⟨Z2115,Z5402,Z2115,Z2115⟩,⟨Z2883,(R Z6713 u4 4),Z2883,Z2883⟩⟩,⟨⟨(R Z507 u78 78),Z3847,Z7250,(R Z507 u78 78)⟩,⟨Z1324,Z4846,Z1324,Z1324⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5596,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3045 127),(R Z6791 u4 4),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z692,(R Z4140 u78 78),(R Z7441 u94 94),Z692⟩,⟨Z1517,Z4989,Z1517,Z1517⟩,⟨(R u108 Z2491 108),Z5832,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3211,Z6900,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7086 u88 88),(R u65 Z127 65)⟩,⟨Z1048,Z4492,Z7651,Z1048⟩,⟨Z1978,(R Z5183 u78 78),Z1978,Z1978⟩,⟨Z2764,(R Z6367 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z368,Z3699,(R Z7174 u88 88),Z368⟩,⟨(R u20 Z1195 20),(R Z4755 u78 78),Z7841,(R u20 Z1195 20)⟩,⟨Z2146,(R (R Z5434 u38 38) u102 102),Z2146,Z2146⟩,⟨Z2912,(R Z6732 u4 4),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z545 79),Z3879,Z7290,(R u79 Z545 79)⟩,⟨Z1369,Z4890,Z1369,Z1369⟩,⟨Z2338,Z5651,Z2338,Z2338⟩,⟨(R Z3096 u44 44),(R Z6811 u4 4),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4184 u78 78),(R Z7509 u88 88),(R u79 Z744 79)⟩,⟨Z1659,Z5032,Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z5869,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3239 63),Z6939,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3540,Z7104,(R u1 Z213 1)⟩,⟨Z1080,(R (R Z4613 u38 38) u102 102),(R Z7703 u94 94),Z1080⟩,⟨Z2028,Z5326,Z2028,Z2028⟩,⟨(R (R Z2805 u102 102) u114 114),Z6543,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨(R u1 Z411 1),Z3747,(R Z7205 u88 88),(R u1 Z411 1)⟩,⟨Z1277,Z4795,Z1277,Z1277⟩,⟨(R u108 Z2173 108),Z5495,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2966,(R Z6751 u4 4),Z2966,Z2966⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4016 u38 38) u102 102),Z7336,(R u108 Z595 108)⟩,⟨Z1404,(R Z4907 u78 78),Z1404,Z1404⟩,⟨Z2364,(R (R Z5790 u38 38) u102 102),Z2364,Z2364⟩,⟨Z3119,(R Z6840 u4 4),Z3119,Z3119⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4300,(R Z7528 u88 88),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5056,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2551 49),(R Z6015 u4 4),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3267 63),(R Z6983 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38135 ok38135)
