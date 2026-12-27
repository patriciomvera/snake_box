import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s32555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 133603213631667) (lf 100066027552796) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 108864469516296) (lf 120410684874907) (lf 120410684874907)) (node (lf 1117027414004498612) (lf 1098987168514752548) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13624369291) (lf 1080971122617221136) (lf 13624369291) (lf 13624369291)) (node (lf 11658900736126696718364) (lf 123156980039726) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 876647) (lf 1044940128319766570) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419804) (lf 891820483057057848) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 123159127523406) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 14093639762) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 9003002007648207601732) (lf 3219847) (lf 3219847))) (node (node (lf 30239724199943) (lf 1080977173353726030) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644899552838074382) (lf 9298077849736501100602) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 9395535884) (lf 16175194343) (lf 16175194343)) (lf 3375425))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 64325524299813) (lf 7379508363183486566428) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605853) (lf 891817738975625228) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577781943) (lf 990883183661088806) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 85767544659996) (lf 10537279629) (lf 10537279629)) (node (lf 1597507) (lf 138550545711156) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1564728) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 15838576696) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 107214463991860) (lf 1286173) (lf 1286173)) (node (lf 99740291233316286277107722) (lf 136354475212896) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960491) (lf 1062977068226936936) (lf 7449960491) (lf 7449960491)) (node (lf 3293453) (lf 129755928952906) (lf 3293453) (lf 3293453))) (node (node (lf 10994736874783047434250) (lf 1080987068958376032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 9298167925027583557696) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723048) (lf 1098955282677465100) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260743))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 66524816023607) (lf 8043645193033766928412) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 105015306240036) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283625) (lf 107763548586026) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745222795) (lf 13087703092) (lf 11745222795) (lf 11745222795)) (node (lf 97926681115943859833552900) (lf 12482936890) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 909834889686761540) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 1098987168514752572) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 864793393975787578) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 7379562419573154644020) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 127550328438792) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178789) (lf 134156257230956) (lf 3178789) (lf 3178789))) (node (node (lf 11142328850567594852366) (lf 105562780467216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1531287651155091524) (lf 9298167929425630068808) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 7718199347) (lf 8117513225325939146764) (lf 7718199347) (lf 7718199347)) (lf 3490127))) (node (node (node (lf 1188989885118226438) (lf 13086916643) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1126004372998078618) (lf 1116978477548601372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 115461539381284) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 8560172053591711318066) (lf 16980599019) (lf 16980599019))) (node (node (lf 1728659) (lf 13826023502) (lf 1728659) (lf 1728659)) (node (lf 98531217821732469624815622) (lf 113263120072776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 13289119814) (lf 15638257831) (lf 15638257831)) (node (lf 8657969249) (lf 111063828348996) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830161) (lf 109964249694280) (lf 6509830161) (lf 6509830161)) (node (lf 121509793849485) (lf 927840484922605620) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 990899676335603720) (lf 139104396091597) (lf 139104396091597)) (lf 3457327)) (node (node (lf 131954281660560) (lf 7896017190651223769104) (lf 131954281660560) (lf 131954281660560)) (node (lf 2040033) (lf 1135026961187029076) (lf 2040033) (lf 2040033)) (node (lf 66528305913909) (lf 115454224302116) (lf 66528305913909) (lf 66528305913909)) (lf 3440987)))) (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 8929061900174174208146) (lf 112160655638556) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029609626) (lf 1826824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147495) (lf 15570108452) (lf 8121147495) (lf 8121147495))) (node (node (lf 42332338626571) (lf 10469531676) (lf 42332338626571) (lf 42332338626571)) (node (lf 516143) (lf 100067638165556) (lf 516143) (lf 516143)) (node (lf 942115) (lf 882810542271004722) (lf 942115) (lf 942115)) (node (lf 114852675792886373586534460) (lf 990899676335603768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127827) (lf 918841538044854318) (lf 6107127827) (lf 6107127827)) (node (lf 128106595147973) (lf 14362001492) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 15570821224) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293443) (lf 111063962566726) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 123156241842260) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 9298167921729048674362) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 76969840934924) (lf 16040943791) (lf 16040943791)) (lf 3506497))) (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 8043591149838238384156) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 14966423564) (lf 68725987057741) (lf 68725987057741)) (node (lf 66528440393833) (lf 107763280150566) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13758472325) (lf 1008895937198424092) (lf 13758472325) (lf 13758472325)) (node (lf 680003) (lf 112162400469046) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 134155384815672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 1062964968028782648) (lf 1007735) (lf 1007735))) (node (node (lf 10478020867438799962124) (lf 1135006070465789987) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 113813212455051) (lf 138555109113976) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040960235) (lf 882782497342062600) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 8707854105766852788298) (lf 3457297) (lf 3457297))) (node (node (lf 15772016811) (lf 1135039060579942512) (lf 15772016811) (lf 15772016811)) (node (lf 1089990970954113218) (lf 8043699260418551283784) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194345) (lf 8707745985290935238668) (lf 16175194345) (lf 16175194345)) (lf 3162443))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 1405189058262908980) (lf 900805693018800156) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 139103322218701) (lf 12818284580) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284712) (lf 129753781469226) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892968591) (lf 13087752250) (lf 13892968591) (lf 13892968591)) (node (lf 918844288368394372) (lf 138550948364346) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 13154115652) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 14764703804) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 963877535123947578) (lf 188431) (lf 188431)) (node (lf 59929625468997) (lf 8265006135112823734324) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 891810587452260360) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 8707908158857985982556) (lf 3309861) (lf 3309861))) (node (node (lf 16040452267) (lf 9664364560) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 1117004865827668044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662515) (lf 9003074034455920082956) (lf 16443662515) (lf 16443662515)) (lf 3227987))) (node (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 134153237332004) (lf 1827023) (lf 1827023)) (node (lf 16846315707) (lf 120958225186866) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286291) (lf 14362632278) (lf 1286291) (lf 1286291)) (node (lf 127007083520135) (lf 123158724870216) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 990900782491205702) (lf 16577781927) (lf 16577781927)) (node (lf 17249050865) (lf 9002920942854914785348) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 130306960629901) (lf 8265123228703135580212) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 13556596744) (lf 15906676941) (lf 15906676941)) (lf 3227955)) (node (node (lf 63225878454323) (lf 8265006115321614434320) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133398278219) (lf 9298167939321234718810) (lf 51133398278219) (lf 51133398278219)) (node (lf 112434528969722038816768052) (lf 491556) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 119857237147676) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555817037) (lf 129755190755336) (lf 53332555817037) (lf 53332555817037)) (node (lf 7986896951) (lf 1098993765584617508) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887797105876965343236) (lf 878301993364799516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564847) (lf 112162266251316) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 11946156082) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 13288128568) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 981891932828155950) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 16912449620) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 15838576735) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3383707) (lf 129755660517446) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981531652258) (lf 138551552344148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 9298059838636526469184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 9395699724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 65424633258023) (lf 7379535384781250838556) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995575837) (lf 1044940126306500620) (lf 51132995575837) (lf 51132995575837)) (node (lf 66528306077753) (lf 127554489745446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 1135014318951071772) (lf 1140973575) (lf 1140973575)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 516156) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 1098999263142838328) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020038606860) (lf 918841538581725238) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8634058124478226456770) (lf 7084387492795500675124) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 91262015537160) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 127557442535506) (lf 3391773) (lf 3391773))) (node (node (lf 8633913991695749628042) (lf 7084252365015470014480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 9298077857433082495048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 8117477196528920117260) (lf 17248952553) (lf 17248952553)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 67624059232299) (lf 9298059818845317169180) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520908) (lf 108864469516324) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389615707) (lf 11945836594) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784712) (lf 13087801408) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1630279) (lf 12885590080) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 990899682979577924) (lf 7986815079) (lf 7986815079)) (node (lf 2105473) (lf 990907372917112892) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 1564827) (lf 1564827)) (node (lf 12249124504285601153092) (lf 900818887158333492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429788191944845590604) (lf 120952453529608) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3227943)) (node (node (lf 8781505959233624260750) (lf 131951059927056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650887) (lf 8855446073854818779212) (lf 16577650887) (lf 16577650887)) (node (lf 16846315699) (lf 11408850980) (lf 16846315699) (lf 16846315699)) (lf 3375445))) (node (node (node (lf 5033517067) (lf 918841536031588368) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860061) (lf 100067235512366) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 14966636582) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 107756703416376) (lf 2072701) (lf 2072701))) (node (node (lf 1482909) (lf 15033720928) (lf 1482909) (lf 1482909)) (node (lf 7896134315035445444742) (lf 113263388508236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 13557555274) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018081) (lf 129755526299716) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 981896882039767116) (lf 1400995) (lf 1400995)) (node (lf 1062970472097464460) (lf 864791189650931766) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211051) (lf 15838576648) (lf 7584211051) (lf 7584211051)) (lf 3277113)) (node (node (lf 92487031319406406334308386) (lf 8043681215233716191248) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 104576584825608357357961242) (lf 9298276037806919712880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664576181) (lf 13153894436) (lf 139104664576181) (lf 139104664576181)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 138548935098396) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605909) (lf 122604942032908) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712130743) (lf 1099005860212703268) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940491) (lf 900827138327379996) (lf 9731940491) (lf 9731940491)) (node (lf 96718788228421268288241696) (lf 119858847760436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 1098983324385181746) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 1062960569982206008) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 878301994975412276) (lf 12550627467) (lf 12550627467)) (node (lf 50033081278475) (lf 123159932829786) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 16375513183) (lf 7449976939) (lf 7449976939)) (node (lf 3293449) (lf 9003002008747719229510) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 47834460741651) (lf 1008911876090396736) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323242088) (lf 1098955282677432332) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 135252682399910) (lf 9297996768450533867548) (lf 135252682399910) (lf 135252682399910)) (node (lf 105180088500219139439820828) (lf 1099000914021089292) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 13872528070710259417144) (lf 909820588183715882) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956875) (lf 13087653934) (lf 9731956875) (lf 9731956875)) (node (lf 46734412128261) (lf 105565599039546) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 127556167467068) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 990899676335603772) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230797) (lf 981891933365026870) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634058124478159274122) (lf 7896044232040197341236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 107756703219720) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 129757136912476) (lf 3359007) (lf 3359007))) (node (node (lf 1941645) (lf 95667175669776) (lf 1941645) (lf 1941645)) (node (lf 64327672045637) (lf 1135017065582329928) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 120955675049996) (lf 7852679251) (lf 7852679251)) (lf 3359055))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 138001260109995) (lf 9298077833243826683932) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232406172) (lf 516132) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8255266907) (lf 990889780730888242) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570224147) (lf 13423370312) (lf 5570224147) (lf 5570224147)) (node (lf 56630687948871) (lf 131954281152576) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1062972120760156228) (lf 6912794663) (lf 6912794663)) (node (lf 8658067521) (lf 108864805060676) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830097) (lf 981890282822516800) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849541) (lf 8043699249423435006004) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484331) (lf 134148203708424) (lf 16980484331) (lf 16980484331)) (lf 3244331)) (node (node (lf 1581201) (lf 7084360451406527102992) (lf 1581201) (lf 1581201)) (node (lf 1761481) (lf 8265105228598277226574) (lf 1761481) (lf 1761481)) (node (lf 66528306159701) (lf 1098976173398310948) (lf 66528306159701) (lf 66528306159701)) (lf 3424599))) (node (node (node (lf 13624254603) (lf 981874338628845584) (lf 13624254603) (lf 13624254603)) (node (lf 68723570810909) (lf 112161863598126) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589668572) (lf 1004410480452206634) (lf 140752589668572) (lf 140752589668572)) (node (lf 68727329366109) (lf 120952453562424) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 16643981347) (lf 3691175955) (lf 3691175955)) (node (lf 1646665) (lf 131955086458956) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 1004423676739420234) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 9482761497348356702400) (lf 8707809066472044118084) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1315106069256880132) (lf 113262784577614) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028197556295) (lf 864793388674187322) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 1062970465587003400) (lf 7449960527) (lf 7449960527)) (lf 3506491)) (node (node (lf 133602945179827) (lf 981863889644453904) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139083) (lf 105015306240008) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664461493) (lf 1062957271447273508) (lf 139104664461493) (lf 139104664461493)) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 90117) (lf 90117)) (node (lf 6863008549520194945170) (lf 102265050841116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675210) (lf 111063492804616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1135041812513980596) (lf 13556596772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 13624500363) (lf 13624500363)) (node (lf 532543) (lf 131953073193006) (lf 532543) (lf 532543)) (node (lf 942183) (lf 105015306289202) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419772) (lf 909834881834975288) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 16912449603) (lf 3959660571) (lf 3959660571)) (node (lf 1477237857281687620) (lf 131955220676686) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136905372803301) (lf 14966997074) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227907) (lf 8707908145663846449220) (lf 3227907) (lf 3227907))) (node (node (lf 56628540203047) (lf 1135020368882270286) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 981886979388637242) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 91268860657676) (lf 16175194319) (lf 16175194319)) (lf 3408193))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 11363716799950764785700) (lf 7527082315773431414812) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 53332555767885) (lf 1004411577950584844) (lf 53332555767885) (lf 53332555767885)) (node (lf 16577650871) (lf 1098969576328593446) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479126669) (lf 107212853379100) (lf 112710479126669) (lf 112710479126669)) (node (lf 565315) (lf 102266795671606) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 778296) (lf 1925283) (lf 1925283)) (node (lf 1153060609204256988) (lf 16375513144) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 33537051025421) (lf 963877534721294388) (lf 33537051025421) (lf 33537051025421)) (node (lf 99740291233317385788735498) (lf 138553498501216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 1099005865245966440) (lf 8255266891) (lf 8255266891)) (node (lf 3326221) (lf 134153975529546) (lf 3326221) (lf 3326221))) (node (node (lf 10994736881380117200906) (lf 1117015865977405536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 9298239982621621616704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200706664) (lf 7453367388276404027404) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023605) (lf 8265006121918684200988) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766861) (lf 122607492284452) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018101) (lf 111062083518506) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892706443) (lf 12215148598) (lf 13892706443) (lf 13892706443)) (node (lf 125907840344261) (lf 123157785346106) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1004413780731969604) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 13556596796) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 900827140340645946) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 7527136372163099492404) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792478797) (lf 134148203511816) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195173) (lf 8560280157574954451026) (lf 3195173) (lf 3195173))) (node (node (lf 11142328850567594819598) (lf 109960827043856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 9298276015816687157320) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 9002956940865608237068) (lf 16577896691) (lf 16577896691)) (lf 3539279))) (node (node (node (lf 1188989885118226436) (lf 117660831105059) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1126004372998013082) (lf 1134992876326518812) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 122609640030244) (lf 1843423) (lf 1843423)) (node (lf 16980599003) (lf 8560181060790966075442) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 688163) (lf 12013756563) (lf 12013756563)) (node (lf 118211393167559) (lf 13422461000) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 13288333382) (lf 16040911047) (lf 16040911047)) (node (lf 8657969217) (lf 7748542345840383574084) (lf 8657969217) (lf 8657969217))) (node (node (lf 6510092321) (lf 963880284506996808) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629957) (lf 981883680853753908) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980517101) (lf 1062957271447273480) (lf 16980517101) (lf 16980517101)) (lf 3506479)) (node (node (lf 1466419) (lf 9297969740255699828752) (lf 1466419) (lf 1466419)) (node (lf 2040009) (lf 1117015860944044116) (lf 2040009) (lf 2040009)) (node (lf 68727329300565) (lf 120952453529636) (lf 68727329300565) (lf 68727329300565)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 8929061901273685835922) (lf 113260167282716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 115461539381256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8121147479) (lf 15838576676) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559941) (lf 13087506460) (lf 15944059559941) (lf 15944059559941)) (node (lf 1581247) (lf 102266661453876) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1004410480989077554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 1044942872669356088) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 6107389979) (lf 6107389979)) (node (lf 15638012103) (lf 15033172052) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 15570108511) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326211) (lf 115462009143366) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 123158389325908) (lf 127005875364007) (lf 127005875364007)) (node (lf 999912930287337614) (lf 9298276008120105762874) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 882782497342423052) (lf 16040911055) (lf 16040911055)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 31339772796967) (lf 8264952078723155656732) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 945860934504169484) (lf 53332555702301) (lf 53332555702301)) (node (lf 66528440393785) (lf 108862791794726) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13758603405) (lf 1008913529384468508) (lf 13758603405) (lf 13758603405)) (node (lf 1614019) (lf 113261912113206) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 107764957872188) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 1098993765584617528) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875817996) (lf 1135006070465912884) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129207314784459) (lf 9297969756748374245422) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846266603) (lf 9395339272) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 9003002010946742485066) (lf 3490065) (lf 3490065))) (node (node (lf 12550758539) (lf 1135043458626453624) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 8265060189303468556360) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419347177) (lf 9002893890470824935436) (lf 141303419347177) (lf 141303419347177)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 1405189058732695604) (lf 8043681221830785957916) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 123709890863261) (lf 14965768228) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056315) (lf 134151828045866) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 12885426211) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 14966882372) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 15570108476) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 981891933633462330) (lf 778263) (lf 778263)) (node (lf 51132458639373) (lf 9298023803242437673012) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408036) (lf 1044932977064558600) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 9003056064037875679324) (lf 3326245) (lf 3326245))) (node (node (lf 11745419407) (lf 117657408552976) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248573974) (lf 1135019264605585484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880275) (lf 91263491948580) (lf 16577880275) (lf 16577880275)) (lf 3277139))) (node (node (node (lf 5033271307) (lf 878297594512916496) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 134155384815652) (lf 1843297) (lf 1843297)) (node (lf 16846250203) (lf 129754318340146) (lf 16846250203) (lf 16846250203))) (node (node (lf 1482899) (lf 14362894422) (lf 1482899) (lf 1482899)) (node (lf 127008023109831) (lf 131954818023496) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1044943978019749958) (lf 15503777959) (lf 15503777959)) (node (lf 17249050849) (lf 115461874925636) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 927853686511222860) (lf 352291) (lf 352291)) (node (lf 1062970472097464516) (lf 9298140896832749518900) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484301) (lf 14093533192) (lf 16980484301) (lf 16980484301)) (lf 3326259)) (node (node (lf 63225610002451) (lf 9298023783451228373008) (lf 63225610002451) (lf 63225610002451)) (node (lf 67626072694859) (lf 9150666047623862812768) (lf 67626072694859) (lf 67626072694859)) (node (lf 112434676543674628493180980) (lf 120952453562404) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3277149)))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1138821) (lf 1138821)) (node (lf 64325255864371) (lf 123155772080156) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057755) (lf 134153237331976) (lf 68725987057755) (lf 68725987057755)) (node (lf 7986667575) (lf 1044956066809085988) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474236461066) (lf 837759151358033948) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1581121) (lf 113261777895476) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 945860937054306354) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 1098987168514752568) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 1008913530592428078) (lf 14698127515) (lf 14698127515)) (node (lf 50033081294923) (lf 123159664394326) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465800) (lf 15839518828) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178761) (lf 134153707094086) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583015338118) (lf 981902379597906006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 9298077853035035983936) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 990868890009927692) (lf 1974385) (lf 1974385)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 135801968418983) (lf 837755298235498524) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 1044957718492545036) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710259515496) (lf 129753513033766) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154255887) (lf 11677319203) (lf 3154255887) (lf 3154255887)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 778300) (lf 7047258149) (lf 7047258149)) (node (lf 2105591) (lf 1099005860212703288) (lf 2105591) (lf 2105591))) (node (node (lf 10478164998020239958028) (lf 927848737836482614) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8043708269824413548682) (lf 7379535397975390371892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 93461307228168) (lf 16040943787) (lf 16040943787)) (node (lf 3473693) (lf 129756465823826) (lf 3473693) (lf 3473693))) (node (node (lf 1400973) (lf 7379400270195359711248) (lf 1400973) (lf 1400973)) (node (lf 51132995625029) (lf 981894675970031688) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 8707773006888699510796) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3391821))) (node (node (node (lf 108862792384647) (lf 3408255) (lf 108862792384647) (lf 108862792384647)) (node (lf 94905178124558541550665754) (lf 918820091528314908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197264028) (lf 122608834625572) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8389615675) (lf 1062947375842525234) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956877) (lf 13422362659) (lf 9731956877) (lf 9731956877)) (node (lf 47834058006599) (lf 117660629778496) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 1004423676336767044) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 1044956066809086012) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 1135014320964337722) (lf 1826971) (lf 1826971)) (node (lf 12249052438445024641036) (lf 8265042163909842763828) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788193594314358860) (lf 134148203675656) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3326247)) (node (node (lf 1581231) (lf 136349106503696) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951430) (lf 9298167931624653324364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16309182643) (lf 97860293378084) (lf 16309182643) (lf 16309182643)) (lf 3391829))) (node (node (node (lf 9597722763) (lf 927848735286345744) (lf 9597722763) (lf 9597722763)) (node (lf 35738221977629) (lf 102266258800686) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 1004418176765280294) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084845) (lf 108856349261880) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1482885) (lf 15033172035) (lf 1482885) (lf 1482885)) (node (lf 8486430125394151096454) (lf 13690896460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 13556768842) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018049) (lf 134153572876356) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 8707854107422429315212) (lf 1008906378532257846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 16375513096) (lf 7584211047) (lf 7584211047)) (lf 3326265)) (node (node (lf 92487031319405306755432466) (lf 8265042144118633463824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 122604941836296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104933028069) (lf 945863679390810148) (lf 139104933028069) (lf 139104933028069)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 33538930286629) (lf 7600842270470639566876) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294557) (lf 1004393985764278284) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577880279) (lf 1099008059235991588) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246859) (lf 918841536836894748) (lf 10537246859) (lf 10537246859)) (node (lf 11806492703664705601568) (lf 123157382692916) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 12818284600) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 14093533240) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 918841538447507508) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385855918146) (lf 131956025983066) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 16376389748) (lf 8255283307) (lf 8255283307)) (node (lf 3326217) (lf 115462277578826) (lf 3326217) (lf 3326217))) (node (node (lf 58827831894059) (lf 1008926176385433690) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026200147) (lf 1135012667535818816) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132323242088) (lf 882782497342455820) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162439))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 1107989974220161190) (lf 7379562406379015110684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105181121531399715726917660) (lf 122606686879780) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 136905775554793) (lf 11408965674) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956871) (lf 12080021539) (lf 9731956871) (lf 9731956871)) (node (lf 97926681115943860034904130) (lf 109963645616186) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 134155384815676) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 1098986069003108412) (lf 2056439) (lf 2056439))) (node (node (lf 14832345229) (lf 1008913531129298998) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 8043618184630142189620) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 108856349065224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 134155183489116) (lf 3440927) (lf 3440927))) (node (node (lf 15839084684) (lf 98965710602256) (lf 15839084684) (lf 15839084684)) (node (lf 12544308438262509879364) (lf 8265123239698251857992) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679219) (lf 127552744914956) (lf 7852679219) (lf 7852679219)) (lf 3408207))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 138001260109979) (lf 927827290783072284) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 1564708) (lf 794719) (lf 794719)) (node (lf 8255266875) (lf 1098976173398392882) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570453523) (lf 13691543628) (lf 5570453523) (lf 5570453523)) (node (lf 98531217821735768226848834) (lf 136352327729216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 1098986074036666436) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 7748524331441874059332) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346525) (lf 1008911880586788928) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871749) (lf 8265060178308352278580) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 891820483057057800) (lf 15906726093) (lf 15906726093)) (lf 3309867)) (node (node (lf 1974465) (lf 7379508356586416799760) (lf 1974465) (lf 1974465)) (node (lf 2040023) (lf 1008926169741606996) (lf 2040023) (lf 2040023)) (node (lf 68727597867093) (lf 4026990628) (lf 68727597867093) (lf 68727597867093)) (lf 3490135))) (node (node (node (lf 11476787339) (lf 981891930814890000) (lf 11476787339) (lf 11476787339)) (node (lf 11658900736126696767540) (lf 113261375242286) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 843877) (lf 891817740988891178) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 127550328635448) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838659603) (lf 16644333688) (lf 5838659603) (lf 5838659603)) (node (lf 57729259987013) (lf 136353133035596) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 1044946177043005514) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162371) (lf 9002956971651933814852) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927598900822020) (lf 963883583041880142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322848423038629232654) (lf 8265006138411358617658) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927759) (lf 1098999263142838280) (lf 7449927759) (lf 7449927759)) (lf 3522875)) (node (node (lf 102816485367955) (lf 1008885487811330064) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733373595) (lf 12818251784) (lf 121510733373595) (lf 121510733373595)) (node (lf 1135043461982863588) (lf 1098986069003108388) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 8929061901273753084066) (lf 105563585773596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191345281055680184474) (lf 1564680) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1135043461982748852) (lf 14093533220) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (node (lf 516155) (lf 136351119769646) (lf 516155) (lf 516155)) (node (lf 942187) (lf 122607492333618) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 13153894456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 16913031292) (lf 6107144219) (lf 6107144219)) (node (lf 1477237857281671176) (lf 136353267253326) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 132506789388489) (lf 14764728412) (lf 132506789388489) (lf 132506789388489)) (node (lf 3252619) (lf 9003056050843736145988) (lf 3252619) (lf 3252619))) (node (node (lf 10847144907794593103878) (lf 117660831105108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 1008908577555513402) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 93467883945996) (lf 16175194287) (lf 16175194287)) (lf 3440961))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 16443154611) (lf 810733700471226396) (lf 16443154611) (lf 16443154611)) (node (lf 68725987057749) (lf 12818939916) (lf 68725987057749) (lf 68725987057749)) (node (lf 9150697582724241866934) (lf 882796790993616934) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13758505101) (lf 963877533110681628) (lf 13758505101) (lf 13758505101)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1826872) (lf 1990851) (lf 1990851)) (node (lf 1056891) (lf 990907372917112888) (lf 1056891) (lf 1056891))) (node (node (lf 33537319477261) (lf 981891933230809140) (lf 33537319477261) (lf 33537319477261)) (node (lf 120410416455883) (lf 136355548954736) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266859) (lf 76968229961736) (lf 8255266859) (lf 8255266859)) (node (lf 3375377) (lf 8117513259410799607882) (lf 3375377) (lf 3375377))) (node (node (lf 12550791339) (lf 1135030264486920288) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222074355730) (lf 918844280784126024) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 107761535320076) (lf 132507192107241) (lf 132507192107241)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 1405158271937331252) (lf 9298023790048298139676) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 121510733389981) (lf 12818251812) (lf 121510733389981) (lf 121510733389981)) (node (lf 16712114409) (lf 120957688315946) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222791) (lf 13087719478) (lf 11745222791) (lf 11745222791)) (node (lf 112713432342661) (lf 131953878499386) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 13153894463) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 1098989367538040892) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 918841538850160698) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 864790090139303988) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930661) (lf 11408850952) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 9003002015344788996178) (lf 3227941) (lf 3227941))) (node (node (lf 11745452199) (lf 112159850332176) (lf 11745452199) (lf 11745452199)) (node (lf 65426781003847) (lf 981896874993287244) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846332147) (lf 8707854071681992327180) (lf 16846332147) (lf 16846332147)) (lf 3162451))) (node (node (node (lf 1138699) (lf 119859854393379) (lf 1138699) (lf 1138699)) (node (lf 9224227823600260169882) (lf 8265123215508996046876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 120959097602084) (lf 1827035) (lf 1827035)) (node (lf 16980598971) (lf 111062620389426) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 1335380) (lf 14161240211) (lf 14161240211)) (node (lf 127007486189767) (lf 117661166649416) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 14966898758) (lf 16040911015) (lf 16040911015)) (node (lf 8657838145) (lf 8117477227315245695044) (lf 8657838145) (lf 8657838145))) (node (node (lf 1335331) (lf 981894683016511560) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 1008905279020630068) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 1098986069003108360) (lf 16175177933) (lf 16175177933)) (lf 3522863)) (node (node (lf 32439284441139) (lf 7379562399781945344016) (lf 32439284441139) (lf 32439284441139)) (node (lf 136354475983048) (lf 1135030259721961556) (lf 136354475983048) (lf 136354475983048)) (node (lf 68727329169461) (lf 127550328602660) (lf 68727329169461) (lf 68727329169461)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 1482805) (lf 10469670940) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 120959097602056) (lf 1810525) (lf 1810525)) (node (lf 8121147447) (lf 16375513124) (lf 8121147447) (lf 8121147447))) (node (node (lf 42332338626565) (lf 878297595318222876) (lf 42332338626565) (lf 42332338626565)) (node (lf 1564859) (lf 105565196386356) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 891817741525762098) (lf 1892581) (lf 1892581)) (node (lf 139105067245789) (lf 1062957271447273528) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361555) (lf 107214061338670) (lf 10537361555) (lf 10537361555)) (node (lf 15638012101) (lf 16107044948) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621465828) (lf 15571083368) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 120959567364166) (lf 3350935) (lf 3350935))) (node (node (lf 127005338427527) (lf 131954482479188) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071978770998050958) (lf 7527172407557188288576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 891789696731381772) (lf 16040911023) (lf 16040911023)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424767508531) (lf 9297969746852769595420) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057693) (lf 1004418175020449804) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528440295481) (lf 111061815083046) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7526974222789667537028) (lf 1080971123422527516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1630403) (lf 12214501430) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 122608700391484) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 1044956066809086008) (lf 974959) (lf 974959))) (node (node (lf 10478164998020239958042) (lf 1135014320561684532) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 120410282221707) (lf 7527172397661583638574) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726091) (lf 990868890009567240) (lf 15906726091) (lf 15906726091)) (node (lf 3522833) (lf 9003074068540780544074) (lf 3522833) (lf 3522833))) (node (node (lf 15772115115) (lf 85771570872336) (lf 15772115115) (lf 15772115115)) (node (lf 1089988771729391762) (lf 8855355999663247949896) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175177961) (lf 108861046964236) (lf 16175177961) (lf 16175177961)) (lf 3244363))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1531963) (lf 8265042150715703230492) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 107764957872164) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615731) (lf 9003001993354556440618) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 1026930679425286276) (lf 112163071557696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008067021611204) (lf 945863686705791044) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1827007) (lf 15838576700) (lf 1827007) (lf 1827007))) (node (node (lf 86441664369572614215221262) (lf 1008908582051905594) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 7527172400960118521908) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 4026990600) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162407) (lf 9003074078436385194076) (lf 3162407) (lf 3162407))) (node (node (lf 16040452263) (lf 119856431841296) (lf 16040452263) (lf 16040452263)) (node (lf 14430134471) (lf 8265123241897275113548) (lf 14430134471) (lf 14430134471)) (node (lf 16577880243) (lf 11140382756) (lf 16577880243) (lf 16577880243)) (lf 3293523))) (node (node (node (lf 2885804043) (lf 878301992559493136) (lf 2885804043) (lf 2885804043)) (node (lf 33539064504349) (lf 9298275991627431346204) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337444088922204) (lf 1004410480183771174) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 16846250171) (lf 134152364916786) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990675) (lf 14631067738) (lf 12147990675) (lf 12147990675)) (node (lf 118211393151111) (lf 136352864600136) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 1098987173548294214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050817) (lf 120959433146436) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 112163272949836) (lf 417827) (lf 417827)) (node (lf 990904631520952460) (lf 9298167918430513791028) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167116) (lf 14764703752) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424565)) (node (node (lf 63225878437907) (lf 7527172381168909221904) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033349713947) (lf 9298240000213807661152) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104933028083) (lf 134148203708452) (lf 139104933028083) (lf 139104933028083)) (lf 3293533)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 33538661834789) (lf 131951865233436) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555816989) (lf 134155384815624) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130803) (lf 1098999263142838308) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797112474035109892) (lf 878304192388087836) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 70922862567481) (lf 12080283700) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876131) (lf 990896933328093234) (lf 1876131) (lf 1876131)) (node (lf 141304224653533) (lf 13556596792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 1080971124630487086) (lf 12550627475) (lf 12550627475)) (node (lf 58829174317131) (lf 131955757547606) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621449416) (lf 16375513151) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3211529) (lf 8117513257211776352326) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981061849222) (lf 1008923977362178134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618231379) (lf 927847081992372288) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 1044912086343680012) (lf 62129856946281) (lf 62129856946281)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 104465887019174) (lf 8264979100320919928860) (lf 104465887019174) (lf 104465887019174)) (node (lf 68725718491165) (lf 1062972117002059788) (lf 68725718491165) (lf 68725718491165)) (node (lf 113643749955258445950943288) (lf 134151559610406) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301739535) (lf 11678277678) (lf 5301739535) (lf 5301739535)) (node (lf 46734412161093) (lf 136351656640566) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1826876) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 1099008059235991608) (lf 2105583) (lf 2105583))) (node (node (lf 10537361549) (lf 107214598209590) (lf 10537361549) (lf 10537361549)) (node (lf 8634004080183119200394) (lf 7527109350565335220276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 97859890610184) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 134154512400466) (lf 3490077) (lf 3490077))) (node (node (lf 1941675) (lf 702640712344371216) (lf 1941675) (lf 1941675)) (node (lf 64327672045651) (lf 1008916274136907848) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 9002920912068589207564) (lf 1990771) (lf 1990771)) (lf 3457357))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 40133315338247) (lf 40133315338247)) (node (lf 94905178124558541550600218) (lf 8043699236229295472668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 111063492804644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255332443) (lf 1098976173398360114) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731948684) (lf 13423108168) (lf 9731948684) (lf 9731948684)) (node (lf 56630687899719) (lf 119859653066816) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 1044942878508122180) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 1098999263142838332) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 105558753935395) (lf 1564815) (lf 1564815)) (node (lf 12249124504285601153036) (lf 9298059832039456702516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 491528) (lf 139104396091627) (lf 139104396091627)) (lf 3162411)) (node (node (lf 1433745) (lf 138548129792016) (lf 1433745) (lf 1433745)) (node (lf 16711950551) (lf 9298276018015710412876) (lf 16711950551) (lf 16711950551)) (node (lf 2007157) (lf 97860561813540) (lf 2007157) (lf 2007157)) (lf 3424597))) (node (node (node (lf 10403029131) (lf 107212048072720) (lf 10403029131) (lf 10403029131)) (node (lf 68723839311925) (lf 105564793733166) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922144) (lf 1099000915765919782) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727732019261) (lf 491576) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12147990661) (lf 15033983072) (lf 12147990661) (lf 12147990661)) (node (lf 8486466154191170060422) (lf 117661435084876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 14966931530) (lf 66528037642313) (lf 66528037642313)) (node (lf 17248952545) (lf 8117513256112264724548) (lf 17248952545) (lf 17248952545))) (node (node (lf 1315079680977813508) (lf 1080976073842098252) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1062970472097415308) (lf 7379562422871689527354) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211023) (lf 990907372917112840) (lf 7584211023) (lf 7584211023)) (lf 3359035)) (node (node (lf 102816619602099) (lf 9150485859658302554128) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439179) (lf 12818087944) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104933028021) (lf 990899676335603748) (lf 139104933028021) (lf 139104933028021)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 64325524332597) (lf 6862999529118679597084) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605901) (lf 882810539720867852) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577880247) (lf 91263492096038) (lf 16577880247) (lf 16577880247))) (node (node (lf 13758472331) (lf 927848736091652124) (lf 13758472331) (lf 13758472331)) (node (lf 11806492703664705568800) (lf 131953475846196) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 14965768248) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975708) (lf 14764703800) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698373275) (lf 98961684070435) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 136354072559706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 1044950575089516626) (lf 7315742795) (lf 7315742795)) (node (lf 3178765) (lf 120959835799626) (lf 3178765) (lf 3178765))) (node (node (lf 10994520702000933650442) (lf 1080983770423492698) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63227757748243) (lf 8265123235300205346880) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657386792662171752) (lf 9395732492) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558581) (lf 7527136358968959959068) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977997) (lf 105014769303588) (lf 123709890977997) (lf 123709890977997)) (node (lf 16712130805) (lf 1062942977796014122) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745239183) (lf 12080930868) (lf 11745239183) (lf 11745239183)) (node (lf 97926681079912863791333380) (lf 112162668904506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 891820491177246788) (lf 7852564517) (lf 7852564517)) (node (lf 2056431) (lf 13288128572) (lf 2056431) (lf 2056431))) (node (node (lf 120956816408716) (lf 1080971125167358006) (lf 120956816408716) (lf 120956816408716)) (node (lf 51132458688581) (lf 8264979113515059462196) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 294920) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 129757942218856) (lf 3490079) (lf 3490079))) (node (node (lf 1433647) (lf 100065222246416) (lf 1433647) (lf 1433647)) (node (lf 1531274456545771588) (lf 9298140907827865796680) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 7986896947) (lf 129751768203276) (lf 7986896947) (lf 7986896947)) (lf 3440975))) (node (node (node (lf 9740205138888510980100) (lf 1335363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855786745484361882) (lf 981870486714220572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778331) (lf 778276) (lf 778331) (lf 778331)) (node (lf 8255135803) (lf 7305793456577180106802) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269907) (lf 13691805772) (lf 1269907) (lf 1269907)) (node (lf 98530627489893313900199942) (lf 138551351017536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 1099000917779185732) (lf 16577798375) (lf 16577798375)) (node (lf 8658034785) (lf 8117459212916736180292) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 1135012670153392192) (lf 6509830173) (lf 6509830173)) (node (lf 112713566560397) (lf 8855355988668131672116) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 13153894408) (lf 139104396091621) (lf 139104396091621)) (lf 3359023)) (node (node (lf 1974417) (lf 7527082309176361648144) (lf 1974417) (lf 1974417)) (node (lf 16711950537) (lf 1080983764853276756) (lf 16711950537) (lf 16711950537)) (node (lf 68727597867061) (lf 107756703383588) (lf 68727597867061) (lf 68727597867061)) (lf 3359067))) (node (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 11658900736126696767516) (lf 11677630510) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 876645) (lf 12819185706) (lf 876645) (lf 876645)) (node (lf 68727329235005) (lf 129749620326456) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659591) (lf 16643981379) (lf 5838659591) (lf 5838659591)) (node (lf 40136939708425) (lf 138552156323916) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 1099000918181838922) (lf 136905372803303) (lf 136905372803303)) (node (lf 3187075) (lf 8560280149878373056580) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927598900822020) (lf 981897981551394894) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339945998) (lf 9298023806540972556346) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 76969840771084) (lf 7449731119) (lf 7449731119)) (lf 3277117)) (node (node (lf 133603213615283) (lf 95667980976156) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139035) (lf 12818284552) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298276040563618513076) (lf 13288128548) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3539297))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 548869) (lf 548869)) (node (lf 8929043885775664726162) (lf 109961632350236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029675162) (lf 778248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023543) (lf 14764703780) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 10940022812) (lf 15944059559947) (lf 15944059559947)) (node (lf 516151) (lf 138550143057966) (lf 516151) (lf 516151)) (node (lf 876611) (lf 122607492366386) (lf 876611) (lf 876611)) (node (lf 114852675792889672121417788) (lf 945863679390810168) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 878301994572759086) (lf 3959644179) (lf 3959644179)) (node (lf 13490512069) (lf 138552290541646) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 14967079004) (lf 136904835899593) (lf 136904835899593)) (node (lf 3285391) (lf 9003074065242245660740) (lf 3285391) (lf 3285391))) (node (node (lf 10847144912192639614982) (lf 119859854393428) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717199) (lf 1135009369000935482) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 97865930522636) (lf 16040943823) (lf 16040943823)) (lf 3473729))) (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 16376045746) (lf 7896017197248293535772) (lf 16376045746) (lf 16376045746)) (node (lf 53332555767837) (lf 9396019212) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 11140562982) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 981891931620196380) (lf 10537246853) (lf 10537246853)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 127556167467064) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 1044950569250865208) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 1008913530995081268) (lf 51131384569869) (lf 51131384569869)) (node (lf 129206509478091) (lf 138554572243056) (lf 129206509478091) (lf 129206509478091)) (node (lf 7181262891) (lf 76969572139016) (lf 7181262891) (lf 7181262891)) (node (lf 3408145) (lf 9002956974950468698186) (lf 3408145) (lf 3408145))) (node (node (lf 11745452171) (lf 1117024662070427760) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 7896125307828606435400) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 8117450174931155845132) (lf 16175194349) (lf 16175194349)) (lf 3424585))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 11511308769138242404404) (lf 7527172387765978988572) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 139103053766813) (lf 14965735460) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018089) (lf 127554758180906) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892706439) (lf 12483584058) (lf 13892706439) (lf 13892706439)) (node (lf 1026932878649893058) (lf 136351925076026) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 13154902084) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 14093533244) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 927848738104918074) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 7896071253637961613364) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722662989) (lf 882803388063301640) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260709) (lf 9003056058540317540434) (lf 3260709) (lf 3260709))) (node (node (lf 11745452175) (lf 113259361976336) (lf 11745452175) (lf 11745452175)) (node (lf 12618104422856248672326) (lf 1008918473160163404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 9003001976861882023948) (lf 16443662547) (lf 16443662547)) (lf 3195219))) (node (node (node (lf 1006739467) (lf 878287698908119056) (lf 1006739467) (lf 1006739467)) (node (lf 35738222026805) (lf 9298140883638609985564) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 127556167467044) (lf 1827031) (lf 1827031)) (node (lf 16846315739) (lf 115460666966066) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 1597524) (lf 14161436819) (lf 14161436819)) (node (lf 113812943986823) (lf 119860189937736) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959)) (node (lf 17249050873) (lf 8707773037675025088580) (lf 17249050873) (lf 17249050873))) (node (node (lf 303139) (lf 1008916280780783688) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 1135006070466052148) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 13288128520) (lf 16980484325) (lf 16980484325)) (lf 3162419)) (node (node (lf 63225610018867) (lf 864770298930003984) (lf 63225610018867) (lf 63225610018867)) (node (lf 1794139) (lf 1135043453861691476) (lf 1794139) (lf 1794139)) (node (lf 112434676557187077582389300) (lf 134148203675684) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286643) (lf 117658213859356) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555817045) (lf 127556167467016) (lf 53332555817045) (lf 53332555817045)) (node (lf 7986896983) (lf 990907372917112868) (lf 7986896983) (lf 7986896983))) (node (node (lf 42333143965709) (lf 878300893853155356) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564855) (lf 109963242962996) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 12819251250) (lf 1925349) (lf 1925349)) (node (lf 139105067180253) (lf 1098986069003108408) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 127556839325892) (lf 16643981396) (lf 127556839325892) (lf 127556839325892)) (node (lf 1080992019110461640) (lf 15839256684) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 136352529055828) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998018190) (lf 9150485886046581620800) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 909804095509299212) (lf 16040714415) (lf 16040714415)) (lf 3178821))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 65424767508519) (lf 7084387479601361141788) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718556749) (lf 1004423672578670604) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926621122617) (lf 120957419880486) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 1663171) (lf 119858981978166) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 108864469516348) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 1062970465587003448) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 878304194132918326) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 6863008549512073887796) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1062926485121237000) (lf 15906726059) (lf 15906726059)) (node (lf 3375389) (lf 120960372670546) (lf 3375389) (lf 3375389))) (node (node (lf 102816082649227) (lf 6641530507245635469328) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970752647314) (lf 9150503904843137646664) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248952557) (lf 111060070252556) (lf 17248952557) (lf 17248952557)) (lf 3260747))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 33539064487979) (lf 9150485866255372320796) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053652125) (lf 122608700391460) (lf 139103053652125) (lf 139103053652125)) (node (lf 8389615723) (lf 97860561862706) (lf 8389615723) (lf 8389615723))) (node (node (lf 1224996691971784716) (lf 12885450816) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1026932878448541828) (lf 113262583201856) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1004418178778546244) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 16375513148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 1008913531397734458) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 7600959377255090946100) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314408012) (lf 458760) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211559)) (node (node (lf 96218744414351) (lf 123154966773776) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 9298140910026889052236) (lf 16577650899) (lf 16577650899)) (node (lf 16846315731) (lf 909820588183601188) (lf 16846315731) (lf 16846315731)) (lf 3342675))) (node (node (node (lf 2885902347) (lf 878304191582781456) (lf 2885902347) (lf 2885902347)) (node (lf 68723570860085) (lf 98967723868206) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457348640) (lf 12819152934) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 16846119099) (lf 9003001997752602951730) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286277) (lf 14631329882) (lf 1286277) (lf 1286277)) (node (lf 8486466157489772093634) (lf 138551887888456) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 1099000917913403462) (lf 1908841) (lf 1908841)) (node (lf 17249018097) (lf 127556503011396) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 963882483530252364) (lf 1368227) (lf 1368227)) (node (lf 1062962225558880396) (lf 7527109351664846848054) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 15570108424) (lf 1957999) (lf 1957999)) (lf 3211577)) (node (node (lf 92484965266054652776169490) (lf 7896107262643771342864) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104575551798932480008470554) (lf 9298276029010826690656) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905641320629) (lf 891820483057057828) (lf 136905641320629) (lf 136905641320629)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1335429) (lf 1335429)) (node (lf 64325524299827) (lf 136349911810076) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398294605) (lf 105012755988492) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712130791) (lf 1062977062656868388) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797112474236461060) (lf 864780749122306076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11806492703664705601592) (lf 117659824472116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 1044940128856637490) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 990902974870536248) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 1135014320159031342) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 136353804124246) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 16376127604) (lf 1925227) (lf 1925227)) (node (lf 3227913) (lf 9002956972751445442630) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227757764691) (lf 981890277923520576) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084186217) (lf 1062926485121597452) (lf 70926084186217) (lf 70926084186217)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399922) (lf 9150422815860589019164) (lf 135252682399922) (lf 135252682399922)) (node (lf 105181121531399715726983244) (lf 1098983321835044876) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13872528070710259515448) (lf 9003001991155533185062) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301985295) (lf 11677491246) (lf 5301985295) (lf 5301985295)) (node (lf 55531042086981) (lf 138550679928886) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 115461539381308) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 13153894460) (lf 2105567) (lf 2105567))) (node (node (lf 14832345243) (lf 963877534855512118) (lf 14832345243) (lf 14832345243)) (node (lf 8634058123378647646346) (lf 837768492375031860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 4026826760) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 127558113624156) (lf 3522845) (lf 3522845))) (node (node (lf 15906201741) (lf 9297861653864642740240) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158341) (lf 1117002666804412488) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 115458116829196) (lf 7986913395) (lf 7986913395)) (lf 3490125))) (node (node (node (lf 40133315338245) (lf 3473791) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816351084699) (lf 8265060165114212745244) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763637916) (lf 122609103093796) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8255332411) (lf 11945869362) (lf 8255332411) (lf 8255332411))) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (node (lf 47833655336967) (lf 123158187999296) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798631) (lf 1062957277017636932) (lf 7986798631) (lf 7986798631)) (node (lf 8658067553) (lf 7453376426261984362564) (lf 8658067553) (lf 8658067553))) (node (node (lf 122058542629006) (lf 105558753960000) (lf 122058542629006) (lf 122058542629006)) (node (lf 12249124504285601103884) (lf 918833285667848244) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177963) (lf 120952453562376) (lf 16175177963) (lf 16175177963)) (lf 3195179)) (node (node (lf 1974447) (lf 6862999522521609830416) (lf 1974447) (lf 1974447)) (node (lf 1843415) (lf 981897974504915022) (lf 1843415) (lf 1843415)) (node (lf 68727597867123) (lf 11945787428) (lf 68727597867123) (lf 68727597867123)) (lf 3408215))) (node (node (node (lf 11476770955) (lf 963877532305375248) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311901) (lf 109962840309806) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821469) (lf 882810541734133802) (lf 17248821469) (lf 17248821469)) (node (lf 70926889492541) (lf 115454224334904) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 98966516678788) (lf 16107462768) (lf 98966516678788) (lf 98966516678788)) (node (lf 8486466157489704943750) (lf 123158993305676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1004418179181199434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17248821441) (lf 8560235113882099269700) (lf 17248821441) (lf 17248821441))) (node (node (lf 1315106070263537698) (lf 1135019269370642508) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1695823) (lf 7527136375461634375738) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1098993765584617480) (lf 7584210991) (lf 7584210991)) (lf 3391803)) (node (node (lf 100617462112403) (lf 9298059812248247402512) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139091) (lf 105014769303560) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641205941) (lf 1044942872669356068) (lf 136905641205941) (lf 136905641205941)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398229021) (lf 1004410478438940684) (lf 51133398229021) (lf 51133398229021)) (node (lf 16577781975) (lf 11140530214) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940485) (lf 85767544397852) (lf 9731940485) (lf 9731940485)) (node (lf 17181450430) (lf 136351522422836) (lf 17181450430) (lf 17181450430)) (node (lf 1990891) (lf 108864469516344) (lf 1990891) (lf 1990891)) (node (lf 1153060609606910172) (lf 15570108472) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8043618171440365453450) (lf 98961684193332) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291179273090748661770) (lf 131956428636256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 1062964973599031378) (lf 7315742763) (lf 7315742763)) (node (lf 3244301) (lf 127556905664586) (lf 3244301) (lf 3244301))) (node (node (lf 10994736881380318601250) (lf 1135026965952036954) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026183699) (lf 8855446067257749012544) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200723052) (lf 945832893065166860) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227975))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 66524279136309) (lf 864776895999770652) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 122606955348004) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712130793) (lf 11408998442) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892722831) (lf 12080144436) (lf 13892722831) (lf 13892722831)) (node (lf 97926681115941660810297348) (lf 113262180548666) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1004411581708681284) (lf 6778560549) (lf 6778560549)) (node (lf 2056415) (lf 990900775847247932) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 1135014320695902262) (lf 270363) (lf 270363)) (node (lf 59928551710789) (lf 9297996781644673400884) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 115454224138248) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522847) (lf 134155988795496) (lf 3522847) (lf 3522847))) (node (node (lf 11142328850567594852390) (lf 102264245534736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1531287651155091538) (lf 9150593976835685220424) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8255332403) (lf 134149814779916) (lf 8255332403) (lf 8255332403)) (lf 3457359))) (node (node (node (lf 1188989884648439812) (lf 112163272884259) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1126004372998078634) (lf 1008892084881096732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778327) (lf 1826852) (lf 778327) (lf 778327)) (node (lf 16980599027) (lf 107764085456946) (lf 16980599027) (lf 16980599027))) (node (node (lf 1466515) (lf 13825761358) (lf 1466515) (lf 1466515)) (node (lf 98531217785703672605851654) (lf 112163608428616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 909835989198389318) (lf 15638257863) (lf 15638257863)) (node (lf 8658034753) (lf 9002902928456405270596) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 918844288233209928) (lf 4362346513) (lf 4362346513)) (node (lf 130306960629963) (lf 9298077846437966217268) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175177957) (lf 945863679390810120) (lf 16175177957) (lf 16175177957)) (lf 3408175)) (node (node (lf 16174817425) (lf 810727103401459728) (lf 16174817425) (lf 16174817425)) (node (lf 1843401) (lf 1117012562409111636) (lf 1843401) (lf 1843401)) (node (lf 66528306045013) (lf 458788) (lf 66528306045013) (lf 66528306045013)) (lf 3391835))) (node (node (node (lf 11476885643) (lf 1008913528579162128) (lf 11476885643) (lf 11476885643)) (node (lf 11658900734477227950108) (lf 119858445107246) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 827459) (lf 11409285162) (lf 827459) (lf 827459)) (node (lf 68726792364093) (lf 134148203708472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 16644595832) (lf 5838921751) (lf 5838921751)) (node (lf 57729259986953) (lf 13825114190) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 14094426194) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195139) (lf 8707854102468317904964) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 1008919579315667022) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 9298059835337991585850) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 882782497342259212) (lf 16175194347) (lf 16175194347)) (lf 3350935)) (node (node (lf 102816619585683) (lf 98966515908636) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 107764957872136) (lf 138003407855819) (lf 138003407855819)) (node (lf 1135043461982863540) (lf 1044943972181000228) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p32555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x418e0ad826920c3040c09641418dba117c82c83950fba1f7c42888470fe21f5c0a08470a0bf040c22f9059072a1f743ef8851108e1cbc3eb812d028305041e4505d89821442401c15d10051cde3c68736a0b7058c81d5059821619741ca83f0a0af199412f447588b611d282ac46708c60f92829c4e10a2141462c0857f095108d61478234a09f0574213904d88b61b74238904b8c6641263fa8835906e20d2823c45b02ba109c23850459116234447a88c904d240ea821c4e10a19410619f834d1b6940fe35986bb0d310eb62e983aca07b1ba42b1869a875b039c1d6503b88b61b942388fd3053540e6082839507dd40de157853909513e6601e8f9884c30a3413042cf86b20b3a81ac0e1075d06be105802d035e40ce08c8262a063119423383a8a05f13a427286cea05b069412f502b856203841d650298cca09827e5c6e91f950a7e376829e9f0b0ac41d6475d89a6011c27d805f101a1c663f787188e1b05bc27081908b7b3e143ae44d78166070a118c4d70b7a08c424581870e1a201a131c28d04c5409e146866504c53716088813c9b6312c427d419d82d601a40ce45898b1a16242544da982d601a40d14da39b4636a46d3833f1b8936a66d18db1067a36a26d9c30109620afa6d8c3431b4736cc6d883491b45409636a86849dff0d141a08efea0470a342e285c904bd40860b580710345407e25b82c08f2f1fbc3cb4f618b6216a43674d7b9aea35ec1db8d609a5f0d241a58d2e90071fcc423873102591d662758f608def0a2c37b829e8ea31bdc23c47298dda1a7a308c1610dc2116c2bb8289016609343f887f710a2209439c875d109e1ca4411901d0386033c068859f0b42066426a804500d200bc28f84ad03461d6c3ac87ef10621c244018751001e122c0c380f90c22053435781010c96098a80ec577051202cc0e0501b8db20a6280cc45b0dc211ca351c09b0d4601340165017896a00c47d75015896a19ec2a850139fe61b9c367501183a201f40648334a01f01c40d04767907e1d9a806c0bf01a9402e8058ef109763d02805c4b5096e3bca1d8c0e70761402601982bd00b61c543c84fd185063f42803c03305794016156804f01920bda0c9c16f00a207340c9500380f20cca800c7811fff21443ae4ffd82aa03527fdc45b08e604ac7fcc7f31fef211c3984ff59f0a1ee27f9c6610cbe12a27f8c5310b213fbe0b781929fdb01e419a4f6182de3d827f5cfe91de23f747704fe99fd20d0419f8dbc9fd33c841a68dae9fcf35746b8833f1ad13f96145829e9fc7051c0674fe18cc6111c34f4fdf820a0fca7eec347067e36921c6c46901920e327edc079066d3f666ae8d71069a34aa7ebcfd71de20d2c6de4fd786920d3c6d24fd59b723ce41a68eec9fa71e243fcc7fb0ff13f460b1829c9f9f197408582529f9b0a343368fcb8afe1b3a7e4c465051a19bc3674fc78ba6039c1034fc58b8612a430b86009f67122c7d9855082f712cc0bd4fc382f23f0602e8fbf8e861c5642087149f7b011c02f4fbb82420f9c33884569f73199436748159f461d12382c705102a15327dbc6fd0f1d3ed62a6848b1f67204441f87fe82ef059c0bb417d82ce00d40be4fb18a3a15327d7c1671f5b08840be4fab8a3e15327d4c67b0a9d3e9e15e85511f4b1e4c7d1c83110293e86110867b0bd53e7e31182369f3b059c0be47a98f5220fc3c74f9b8f5220fc3a04f9986ca0b3a2d5c5ab0b4a1b3a7cbc15d029a11c439c88510fe13e563d4883f0e3918ee31d86410d9d0b2e01e82ca9f27198c2034f8f8c7e191c3674553855e3e3a2a7c55308fa153a7c8c51d068615427c7c53901060cd2166c2ab061a0b327c6c66d04bd3e2e24084f89f1303740ab438d8b1e0e327bac4690b1e0e42164c2ab05911a8e09a81568d431a8435886a29d2f05cc1128e968ea711a41c6470d8e1a1d4a3d1c7ef0f451d567ba87549f0f1abc2d0884f1f0b214440f4f83907e1ea23cdc2ab059d1bf637e879a9f031e6c41f88088f6b20943da4f7f86ce382a7b9c2ab1ee5373e28f851d1b9d3df641f87548f97083407b47ab804603da3b9c79d0f551c1e3868772800f1c1c3e54001800e0004405c4d305bd1c06380880a8f3b1c043ce4f7b836637427bcc2ab05993dde2a887a91eeb20fc408474f90821d3a7b9c4cb059d3dc6018802f1b013dbe06f80f68eaf1d3c42087569edb1b6c31b474d907e1d323b4c7691ed720c43ac4f6981c203da7b3c7f71ecb20943944f638cc6044c2034f6180a20652388c77510a2210a14dc28305351c3e2bb86e108ba02cc0b084730fe21fdc388870f0fba1ca441183f3019e0d1c2cf460580f6071c0d845ff8c0a12442ff4ab59ec2090c11e8ab49ec32b6c11f8aa49ebf0d246b64e9781be17241034e839d063a241a08e969d070d141a58e829ebb043c08983369eb71ae435b813702ad3d660b780210936065a7abc14f02793aae75882211bc5396e1dc83b31d5505e60b381788427085c1098dd29cab3d5c72a820f0436375a72ace57042237a2109c2131bda084472d4dd98d721ac40d58262842f085c10e820f043637626eac39512dd084e109821f1ba9374e7ac82179caa085c1108dd29cab379c10a8e549eb3376c72782191cfd3d5e7288ddf042a39d27aac04d02ad3d4601e8f509ea700ec07b4f5186ba0b3a7a7c1630531) (ReplayFast.packedGroup 6 0x43fe0ad842d207543f6337840aa1f7157c25450f98c2603fc1e550f7820610b440150b38aea42ca87ac0b506fe0bfc2d050f3816643ba878c03b015943be14d90bd019d43b62bb90c521d7429c2cf50e986720dba873c7371099439608583f2a1c703a40164fe39fc604ba870c4e11fdd437e26482c6a1bb1b6414d50db8226102286cc57506f9435e27582f4a1ab053c06a50d3820a1084868c65107e5433e1928408a19b112423c50cb89724224864c8150aa142de0ae90b68d4f0c941c645a3823a19bc204459d8b461a9c2ce50c782ba423a862c15b21871b8c14d50c18d0e1aac2cf50bf816a0a6c06890bd8e561e2285dc44d08f142e6372829aa16f42347fc812ea16b1fe43b150b3816a0df2858c4c30a2142be41185a0a15b15ac0528374a15704bc854cff9211d429e3c58828a14b427423a50a3820a1944850c39507e1427e847909d8ff2209a808d01101a1426e2be81c2a133001c3ca50978ca20fc284ac68720ff20ac3f9507da11a3d9c068507b8f2e1cea82fc37506de0c9422a50598ffe1fc281cc7090e7540b6260850ca03f0534402501b819e167c808c72d1051403e25d907ca013130482150078b0616ca7fdc0b501a13f7e36b842d211d3f5e3bd87fc9fab039c2e982089f97004400e80f69f871a1425a86868c230a3430841af82e606ba351c03b0d453ebe20d905e9f2f116c7cb4fa785463e9a387c4110e1d05063058140846305a4118475d85fe1d727d0c15d1ff53d3e15190089dff0abc8084db380623f0a42dc16f20f5216622e903888e31b742384857897a3e8242acfd71fa9214e146907e90a3117482c4847868e3bfa422c0331b6521063308fca859f0abc16744d78512135a41fc29120591d462318750906f0a0c80d48318546407a412c2a3200d202e293900e8ff711747ef47ef854a202a3f2c4bd1f5d05ee0b3817a83df05b40f7417582ce05d214ec2830539070614481c0833f05ac0cf41a382d6068a0d0c16b03410c8e153832285b70a9416d42e1854a0b820c3c169030d06160b4818483870a240e1431f854e0c7a0dfc289037d07ce0b681f283e305b40f8478d85063d3a14cc28305310a5e1418296857b0a8c15e42bb85460aea160c2a305810b7615282dc85bf0a9416f43a185520e821d2c2a907490fbe22e83ee87e711741f9437d88c20df239cc78d0e711e2e3c6878a8ef71e343bd47658f1a1d92396c78d0e5905363fd814c8e6b1fec39a47b78ff61eda3e0c7fb0f811dfe3fd87e48e571fec395400f8efe003a3a5c77f0e951c8e3bf87228e371dfc38d476b8efe1daa384c7ef0e111fb63f787ec8e431fbc39047cd8fde1f32411c82510451efe41287be8ec320943b047d5906e1f523b6c8370ed91f6641b87d88f4f20dc3d3482b908e21123efc8470fbd1f4e42387d28f67211c3d94777908e1dda3ffc8510ffd1c2e428870a8fbb21443ee47b990a21ee23bac8510ee9207640e882a8fd720743f5477d903a1df23b8c81d0ee11fa641887e88f5b20c43d6471f90621c7a3b7c8410edd1cfe41f873e8df720fc37d47c5907e1f12357c8570d5d213e42d86ae900f214c357480590b21aba400c8550d5d1ffe42786ae89172004245473f8ffe122a39ec80709151cee402848a829b1cf40a647398e7e0532398c73b02991c2e39c814c801f1c2c00747098e12003a381c703001d1bfe37f800e8df71bec007447382ba116c23987f3108e1cc4830509386ea0cda7d6c167096a3eb2848c03f0f35094e142825284ab0a1412a43f188ba0fc21e3c45f078d0f2622f83c88797117c1e5437b88c20dea1c0c46107010dfe230837e863b0a9c18e4321854e0c8218dc2a706350e8e15483a2a11f116c238446d88b611b2237c45b08dd41d62329074a0d7058c8355057851a415a7c9c4651f250a7e145829e9f330aac7cc503782e240da814c28d205140d61589034a11b058480c508b8dca3f42810c5272041400e15790028763174c1d84fdb855e3f6a844c4b902f93f3e1428fce9fdb0abc7f642cb85560b2a843c4c505993e361468f8c9ec7111c7b141d1852207421c8c46907213d461578f508807119420142c785560b1a19cc2af06710cce157833286630abc198438b88d20e2a1c4c46907110e3e234838e84730a3c11c423b851e08ea1d4c2b107510996146826484bf0a3412f425d851a09720cac16f032906460b78190832f05bc0cb460582e21812101c1730405081e0b9820687570ac41d5418f82de063a17ac2ad05e90f4e23383d2846f0a3c11b420b82e6082a102c173040908260b98208836305c40d842f7855a0bda179c2ad05e50bbe15682ee85e30ab41784335855e0cd219bc2af066d0ebe15883ae88171194205440788ca101a202c4650809102623284089ebb0abc7ae447988c611e2839c2ad20e540c615890309f8f05cc7e34f9f851e3e7a842c03f1ee5420e0268fee832713ac0c950818986143424c85fc9bbb0edc6ee47db8ff61f6a83fc1a504b941f62f4882d857e1e5c416507b809a03047f7507989d2138432450778aaa1574254507582363e4a839c05109d60bda838c1730cca197c10540c581a6055a060c0c5018200b215fc2a3057d41be24d80211fdd41b61478619046d41ae22d86e508e1376608c8dd8a0d309a483250678cc6111c34e43ad85620eb2832c42720b5)) (q (ReplayFast.packedGroup 6 0x320a926c7430e0247ea5fcc28d051e0a4492c818e83cf0a34147829103ce34245fc924d24b30074105925389320642926c28f0522063a5fcd23519123234620803917f249340bc5251851a0a3c14882050406126400e8196a4170a341478cdb24163222690c28d051e32349058cec83d707ac65e8c0d85fe2ffa0f5d23503d30bec1808c0083cf48d4146828f052205b40f48cd519d6319c69082a3181e0bf40f58c31069a20943c787990e9642240f3818f0322006c24b84cf03621cfc28f8c8083d748d467582fd008e00e41478291181a33ec0c8828d0522125c26781eb1902304603b81b0981b48d43658155051e0a440c88497071e3fb25fbc497099e3fb41bb82de8fdf01a404841e9a4a2494c5ff8c1103d2300c92387ef0a3e2fda3f7c1e9180649642e08039246a0a3c148818f03221fbc00d84971802302c37e833705f61e3c1fa82bd0692303292cc1e905462dbc0b6848b0f3a1fbe91a828f0522063c0c880410036125c6008c03066a0bec1bb87ee83d300e41518b6f02da0cfc28e81e903ce1cf492bc74b02f12dbe91a84d3180107a619f8039246a3e743a48797057a0bec60041e7851a0a3c0f481e716dd494e9288bf483d7147c151816d051a0a3c19f8071057a1e3c39f86fb03da07ac5b75251a4a2494a92ad1e30579494e91a8ce0a4a3493c62d524d80664932927c03102f2493617f924b808e1d2438c805ea493011c389805ea48f0a3414892458a72020c0d8523998de0a3c1489239091a0642921c031043205ea920d23318dd48fe24b8334a47348e4637523d896644bc0bd523b9f7e05e20a6c461016e05323e6c7cd0e9148e614782910f3600440c752378e121d2291ac28f052213ac0288196a4670a3c148870ca463006c05651f1858247c43cc5159a2b204b2917c06b245b1d243908094a457134c16d522980e2149c190522780d602525c3c26904ee2e1a912c4cb1f31488e3a3881d0bcd48861b3879aa43f171c2fd521d861a486e26282c6a4330a34147921781ce174c10552158a5a15b2909c4c5061a0b2a843c03f210d48467d1854aa41f05d49028090a41b207c2d0520b8b92081259fc269167d48260348094a40f147c6d452058e3e1d12901c13b1ea5480634b85fe943f287c50e826b145947fe2648363058d47f617f84d3008e0b828fdc2fb09a636c28fcc3cd205547de1e6830b23eb137c17a51f38bd220be41791f18e963e728f7c5c7206947b635c86c70c9147ae2bb859ea3d309d441b51e7850a194c3ff51e5a3ca2d041358b32a3cb09bc13a8b74a3c744140bc45cd8ba217328f0c6530d0d477e3058632a26b02dc89a4fdf8826194436b815d1fbe09e483f51dd80fa01cc1b7519582c202d48ca8474a3b700c425e821f23b3017c8ebcfbf1f39475608e866f080d461e36b9186a3a702e405d802ca3a3040c3298252a39f112437591cd8ad61a7a8e5c6d70826423a8e4c16122ad471e0b08474a38b10b409751c38e961cf28e0c42d162146fe01681f7046d46f63558598a37713d458f51b989ea2ca2794c60b0c6d3b966d188471dca0d3479440e581ca055a8dbc4290856104453351b5885210ac2118a62a04b194420c9024a3670a340888156a363044413151af8b1e03241c751ad841a462410951ab84aa46a63bb8782a2ef45dc15e5001a002070285cc1632171469e32e90e4a34b044481451538b9218028a2c1590daa023c8a945158ffe4512289c513091a14527f1c1590e561cd47f151a3811e05647ef91a19ece033a8cfc1112299465e8cb81170405467626385fca33701140c351979f8e465c102519982ba3f7a8cbc5d1080d46561be91938f7e1fda8c8c0ab1b89463e11a861d041146360f28fcea3170794129518981be080a8c3d08f20ff41fc342518385620abc202432d865a046c204510d864a460a3ded10d0f79461607f8613203d460e35886b50812053c3a9475f8eee1d7a8c0c1e3046d45fe08283f0a2fb053c204517b820e094a8bcc7230f3145de27d87918e021e428bac66d22e706b41315133851a44ca8b8d07f211d45be05b8199226145b62b185b2a19f198c867516b85ce0e2a8b4c113088204f28b3c11d04c14596247849f0c01458e2618600a2c306640dd515f8fbe1fca8aec44b2229456e14d812f22b31cd43c45157816a033a8aad105057d454e2a4901aa1771bac85d515186220e328a7c08f1b3907fe0c481ff005945360d29026a22f040c88b514b821a043c016511784e2445a8a4c1130279451e2e3902a8f771f7c3dd5145903e167a8a1c111204d450626586008e1f042c32e870ea27f1acc35d869ea27b02ac2b58dc5027a1a7c0878661036206ea89dc6eb0cca1a7a877c6d904d643ba89cc61b0d9d44de18991358afa0df2899c66904c217362e686cea26315f40e0512f89f644b63808742a2571e243fc8474a25300dc04a51278a6e06c2892c663087e1a7a80dc0b30aee406a891c10304d204ba86ec27721b944860ac911f9fbe43de13890f6a23b02cc067511b8d86074288cc6d7211d43fe13b90fea22f194c12a51158dea11e2889c4cb1ef144462338156a21f1b6414d868710561e0a871c0ef21c544363ec83caa14b42942cf50958dc24254846510b8e02204a884c03d0591433637590cca20f051c87751058e961e62881c65d06260fca880c0b706fd) (ReplayFast.packedGroup 6 0xa341488c10901b0a3c1469189041a2fd42da8e972432302c6068d17076e179c65b867b101930362f48d169817189c01c828f051a46241068bf5092216d424c8e97243200047ce87490e321e5c6068c0f057e302c609c04500bd3036106828d1a3a348c65c83b70bd630341358ac0981f0be42884c0d85162b42605cc0b076e304a5ffd219051a0a3c66380391d2e2fd48c485b5041a05ec3a3881d19fe345c65083b70c6217a2406c1b91a3d07a6148828b03c100066028c0d1a1e316c62484b318de07a46479251041a05dc3a086fd184a1d0c38087490f2e1c647be923519c2134c607816700020bfc0238bff09f213ec16f805d198e1b6c2ba835b101a202c6784c0f981a343c0da8c7c981b14f436586b9248216cc0008c0f18192ff60bb8367902a15320f4c00103d22ff41b386cb0d7249042d98c0f85220a2c6264bfd981e00047fe8291051615940f041e9998e314462d8c49096607a48f18bfe83d3314462d8c49096607a47ce821517f907a662d8c490966000419d8c6f246a1d243cb81e90579309662d8039198e316c01a800106ce3092628cc5b00623012626c0a503c131269208d0897ff316c018800106762ffc15e4c3d89a613e23b9c773063d303e9208c0d8d961ae4148828b1ffa16cc0f04c0380223de23adc75b0e424822600c29105163ff40f04bffa48231bc91a830105fa33aa5fcc5c71f090b3626182cc800331bc9198000862b00cc18a4b2f80660af418ac7990e36017a0f3c7191f79000691c8001036f06dc25984b1189906de66a84bf18cd000691c8c6f03ce325400081b7246a33ac66a8c0f05fa011c01c828f0522063c0c88bf90036125c2678c97051a0a440d88c811f3a32e43a0824f1efa1bf481082df19f60ddc19a41b798de48e40008b2f03ce325418a81b696df125c2b6431598de48e45b78627246a0a3c1488191099e0c541488c6f051e06442469239246a32f466d8bff0bea0bfc61e4b6f8c4e48d4147829103222fe42678b6f197a2ffc64482ff225e490a5b7d235062b00e47ce8c030e86300438081eb860236c20dbcc6f247200040f38c95036e07ac01c8f9d0e861c0418a8301246a0a3c1488b6f099e134c0cb8c9f0082476a5b7c3011b6218c4650431583ce325400085d5246a30045b78c0283d748e40f583151f3907ae6379235247232f426987430e0207ac60684f883d71d0c3808c6f246a48e465e84d303d6303427d4c4197ea089a0f5c7490e3231bc91a8cbd09ea2ffc0188fbc836f31bc91c923503d606da61ecc6f246a48e465e84d302ce14f4147829102ee1d043a487431efa1c6438084fb09f2164c36d856d092e14b42978197198231dc020880b17fe15dc018880d00b9305e4078bfb8e9605da0dbcc6f247200040db8bff006231bc91c800103ce32540bb87490e3248d47de8cbc97ef131c2fd849f0ad90c560188bfe836f31bc91c8001165e079c64a923500723e743a487470f2e1df415f82bd17ee33b40db8c7b044a0c546468caf19d2093c218842f04fd2fde637923903ce325400080391f3a1d2438c8fbd18092fd6146828f108b037c105480da3d616f426b4001a46a31346338c5105f600043d2871b17ea0b6e0198fbc8003079c6268bfb18ce000491a8c5105b631946228315101a31a216dd23518a20b6c6348c45101b18c48fd42db908a48d462882fb17ee1e6438d8fbd17e9000691a8c5118ce0bec404880d0dfa1e5c16d8c6517ee31a41dc82bf057600dc000833d182e0ddc62a852d1fd92fde91a8c51051e0a447ac816f098e211415f82bd07660cf41a58c6118aa305c2e380e10a5a01e401d84a9005a01045fb484580662fd216dcc67101a1e5c40482db18d20c562638c3c85b748d462882fb09a60a8c16d884517e90b6e37e82a3076e318490c8c4102da16ec39f82db104a2fd216dd23518a20a3c1488c49032e1264815903507860fd416d831518a9312628b804100360b7c1bb8315066a315261ec28f05221a5c92985fa9843131c34b85fa97f7189c91a8c5118ce2fd4019875c96670fd41d44b2f83ce325491a8b33189a319c62882fb17f62cbc31383e3169a2d4415c875d17e92cbe64a84c7246a31446268c6705f64944620828d051e0a4462286010932127c0cb8c4900362cbc0d88c3c97f7319c63491ed153e18c46224b3383ce325491a86b90d8e2ccc5fd8ceb19da192491a8a9f0c62327a5fdc28f052234845fd8d23031e01046078ca705fa476a601c039249a3e725fdc2fb00721ae43638649153e32645b7cc130c622fea599c1e7192a49645b78b3305fa011c01c91d8966717546498039192a48d467583011f3a1d243cb82bd036e31ec91a8c9f195e2cbe146828f0516093c5988b2f166609041f18a9e836f06dc9238c210682337a5b7d235181e300492c82fb16de00e415184c702ce1b040a8828f05223e743a087490e861bf43cb8701057a47ec31385ff0c021a5c24c85b5093e171c0cb873f080e010400d82df066e0c546015259a46a32f4690ccd517fe00c417f8c99808e47622fec49f0bf932561069251192a31346448215195532561069251192a3104622820f189132561069259192608541088c9a9927494491a8c991a42325c01c817905f6131c3a487430f2e1c0415f91fb0c4e18042ff85c70d2e324c1d98c94a4b308349288219043e))) (q (q (ReplayFast.packedGroup 6 0xecc19e8cc099fb01148ec4cf7807a3de2669c3071ef1203e4079153183d333606d85c10ed5330e093809485470a8c62f4cad884210b45ed4c798b7217a23e5c0451b650a8e15187cb215e313e04281ba8f970a8c68f833b006a343425987cb0f3231e462747cb88ca0a8c234852d0672008c03280131a3e0cec01a8d0d0e461d2c04a923502421f2a627c465054611a4296833900ca347c1ad9219006a34342598cd3189e318e390874902f1313e19d8035012a049c6564bdf858245e404a42a397be0a8c6898d0d095a313c67a806b0a3a0d1c6318cc318bd318e23184650e921d143908c629987344c68684ad189e05e2636c3011049318e7d180950aa2315e090900098a713540228184989f00d462f431586020c5261dc60d0ffd0a8e5ef91531a1a314c61d82a30962313a61dc037189d0a8e5ef8c5318761e64686872318ae454c61181b50545315e23184650d2e31b422a833b024202540358c569877314c8a98c23189e30ec636833b18c531b623184650d2e1142631cd0d18f2313a629cc5322a6308c686846308ca12cc01a8c630d2e114422a833b024231b43cc8c791986322c656806b042a0254902923498f30af41808c0898db00d4259925698c700d468684b322a6318c66e91e31875318e01a8d0d0966314c6318c3b0f321d2c91a82211999318e68684b302ce314c8a98cc3199e31b464582a70b82086491a87410e7e149c0da8c7898a7454c68683b118a206d41518167096600d462987410e921e5c61d8cc319ba333c6368c79054e16e4293873e987730ec6318cf7076e33f2631c6b70d8a192482a4c53806a30fe2598178987743bc67a42a388ce11a46278c6b18c6315c61f82a3096200dc2dc83b721de05ac293878f0e7e13542698c3b20e6314a628c5c9044a314282ac341057a0be482a524382c61b9414e8fd320d52f868bc82bc873f1bec1cf873e97bf308c6818be11a0e2f7c1da8d1a97bf2f846838cf507d22f7c5f08d0d1a3618c46524c6d88ce11a426a84d318da41cc65f4bdf8d6e1b14324846517bd31d6233846918ea41cc6774cf981be0822666c219190d2f865f08d0719f2348c35f9243249a340c1d98ccca49b0d1469180850d7e118c0a98465199e0fa46668bcd084e04f452a5243810a0db291cd09d0b3d33e6691808519ee33e4661834b07660db4231815308ca2f145e38415027a294a5f0c085210a0dc467a8d071a462f841f48d0297c30214842833b02a62f8409e923897c3118c232924317b610b42b58be0a487118c2328427086615ac5f4524187c617fa91cc46308ca29745328a55084a15ac5335235896605f21d1c3e9074548862e480df044a082290cc35f1a3d200631988351001482e02584d905bd47ee01e84c9244147b682486388e631f64398515b88c6119434b836908a1454e1b1910789924242877c3410581435e231846514c62f8420a8be4a15f11942349031810614e419c50018ce211527e8c46508d20ccc1988013091e1e6a1d8c46708ca0ec27dcc03923c60b027bbc34b05813d662e486029b6302dc8984d218d7e1adc848908509921a6a68bc15d19ff30648474c398dca3f4405b857d200130ce5f9829c985b1b848468c19a13a16825f9d0af0f0d018e91d8062901f30646198c391a42308c6168cff09622fcc38d8799101e0afc68b83b30c4e48046174c39984630b46198cff096230e469083b7057e1e6438d8bf29847119c2328c1a983334846198cff0962308c60c4d238b8e40c2611c20d1f3a1d2438c8bf2983703841d543b185620ec25f9c46708d22fcc7de805f184601148398c1a9a4300e460c4d1f88ca11a468ec52d0661345e258846708d247ec61190731836135427d8cff86022fca344c6d70d1133ee21a808f02b21b5413b910722b533c62098a5c99db19bc08e826299d7014486b4ce988b610942ed847119c3412431b4cdf8dd23ee23c8c79109f1336e0728f8499af012c0c24cd58d8616ca666c393081a3332668c6630805333620183e9068a2f12660c3e9178932f62968334997314e419b4cb7838a3fba657c06b068e0242655c4510226116264fc1130815324e035851d1925326626982ff008e0b7a64bc6650d35325626982ff09f5324e1a3831e991f1aec3598c8d8bf21a6a644c62307a53206035851d068e3ddc18f4c7d806a00c46944c6181b608540f98c611f3931ee112915298ef12fc01c817898df42641604c698b8e319e1fa903498cb12fc01c8f9c85331b7c14c883d0c6d31863b3874098ab056c8ad43a381b617041d14c518d2e31262638602986f0cfc28e8550986301940d84c2b801607ca41ec78b10791dae0f9876b0e79309636f8637107a1e2c14e4c1d8dbe0a72608c48f093e17ea607c0b302be43ba606c27116f120364068c5a981706e434d4bff8e9a0612406c1e3101a12fc25e920b044a336a5fac49909221442417c015004602b2406cbff24320a341478e9717ea462424c85b5093e1244106880d19aa30746668c0b18ee05dc3a38745103a3e8c6558cdb0d821ae441781b919ae1a6c42b867b0a3e40541da85e706763344313813b0a160f7c22c482f8b2616b466b867b0a3e152a406c28f051a46241068039105e00e4147828d231208345fa84910b6a126474b9219101a30c46158c37076e17a47ce86270e921e5c60782be9817) (ReplayFast.packedGroup 6 0x58c23a53498ad61ca29a3c529268b159c254534390561a0298dc6bd2636158c6469050812f1b74305809681cf039c1d753419aa60bf4747533fa526087c99ecef31e260bf46b9533b82c24a7299cc1610c1a4a724dbc9b704ea09dc4d749b7936e09cc4f1533785da014a99ac017004a02b2999c2e700a548c60089230a663147c5fe532f8d860f4a996c2fb187945c62169170a65717c40fc8226a65301fc98f5327893a128c2c852ef855a4bba5d0ca4316f609c45d04a3184d628c2992c4e305ed4bbe15792ef264702fc1c54b9f8dba1b7c5cf53218176014a98fc53303612e7620d8b9ca5c3130c970531d89c60bba98ac48d26294c6e2f8903c9473099c139827514714c6600d81b0a62f13049705315891e1642783c9a5124e09d478353138c1620da977c49b25dd4c462988334a61f01d40398156a61b004400980ca8797013c17941498c160b4c0a483caa61710ac5795309861e0f6417b5307a13a4ac2982c0eb00594c0e0fa8236a3db116c8f69252a60310a42098b58a15310b485491c4a5fb0b4c97e8474a5ff136c28752fda326440200fc01f05e54bee07580f323a54be606f9202a5ef33b422952a984864aa241bc15b04ee20dc41e92dea5eb023c6d352f3889a1a7a978c499093e1642972c46122061974972516783fa459a873c43321cd4bbe2508590a5db0444975c1f504c14ba60b7817304754b9e4218684a5cb1f7c40352e389b61432970c4db0a15499e2c59266a5bf1b4c2ed8636812713d41208092a5bb07e411b52db8cba042c1f84dff9bfe0bf46fb52d58dae4b5296cc26b0ca64b5e2ed868499c31b742f0842319c14b56214846ca5a717842ee8b10a5a30e4c20552cf9f0a102a88ecbc3177217845aa4bd597aa17845af47bba2061eec88e52cd816e0dfe07f837ea1cf1a14873812ca597179454f52c98bba176c54a5171a2e247821bfc2d30c260dfa963ce9f1d220bec7424ce199c211b21abc2b506ad4b161ca8f34a1b7111c86d52c383ea3e7a960ce4706023902344d1710d114afe07f83c89007200c84752bd8dba2c9295dcdbb0c6236fa95ccd2b1b760c046d247bd8dae1094847437f8f7a0dfa95bc42d04ee49d26d3c2b50862369a93cd2791de51c560fa90288dff1c5437f52b58812100c08b8f84a5671b8423a52b18dc211b20a4c14906fd37be18082ff1bdd4abe69e8df1060238228ebd1d700b148f6269923c858300e416052a5a54a35c2956c25702ad018e0188062a5573df46d446738ce61ffa954c27324e94a9e08e8115075d2ffe5ff8740a4ab00e492a5211a4221d12952cef125470bf47884cd789b2335a950ce851a9e0bf47484c6382b609dc41b413f8fbe1e0a001c03518c6000a099cf9b064104c6098813f0265323635e86b519194a7e56c8241156549ce9398f3ca53b1b7404b469988861a6294dc11d04c94a660288feea52734f49498df0a52f18346745295867e20923abcfa5106106163ab8184a5270bf46fe527d81be081a93ad06b1fa61e32939cea10c623d028f6c65d20b1025e8f684748127183431c4003812e000c0495049a09211d2796c835104116663fb88230b313c1e2ee82431cfd37267838f2d068237223c8c79105791a8e0b786a2a47700c491d4ccd855233325fec4b917f931862e08c6099b7348c66d41ff82e607fa7d3c4b71f4d49662079258998701a46614ce98da633a28e2c15d238943b637190eca1e7057c8794eff85223bfa935c4db24f9359e93a8d66a4c7038c939525382ba49aa8f8c16124c5474625f91f0a39f10549295137806a05e2877c03721dd337e1468cde9a43113c6904f77806e3dda61bc4b7186d0536144814ca23b02dc89b51038216440a86ec15f223940ee0b0903aa147106c851485988362162238c45b08e1225e25f889698fb00e463e50cf84e247427b1c665239d25760ad90dc92a3110c867480b82d6202a3c6c6e50f1922be2328f62912f00e415e4893912e224c4a88269115d224e13582771125225e4a0895d04e2225a636c4b118d94a461fa8336a51f3e2407b528d89b613743674cb789c232da84ac42d21294a2e0d28ceca513110488a5287a11e464c1bf52858226101a941c33906d54a0624d84930a1549fe2988338a4fb14a426084a8a4f7013c0ab437b816a0dea6adcd5b24f649d417f8eeea4f7359c6ae4d5ba4f6359c6ad527ba4ea3b6293ccf1305f63cfa93bc4d5030949d618082fd1e1d359e6b782fb1acd48ee91d8058a4e7054c0a892718b9a0822937c469017e055a936c16f055a13ac7f9526b882a423a3e4c7e90f9149a613382691455289e1338269144d43d62ba80b50f121e1c39587c1104643d406852678b0e12a2932c43d221a11e2931c0b323424232930c0b50aea0dfa92fc5c90bf5497604083fb066d47c601c91f0a4b707d411a5253820a494a92cc85122be11ba92bc15d0259494e0ae812ea247056c89152518dba3ca2926c3e9068a2952638cc7118120bfc62f8031249630fa91ac3e30c010a8e1518c288f471e8c3a4521980460ce2601cc0305e148160188c3e98e33394234846720e631c28f1c46708d20c1c1774c73984631ca8ecc13b08a531ce233846918e641cc6735179876e339a857d23b00bd30be3a68712901f0a8c4078c2ea0ab478c15f4c87a0aa084410d8c86a0ab327410a8c849983)) (q (ReplayFast.packedGroup 6 0x4f7e17191aea7bb1b6c8e387f50fee20d4411863327b71ab42d04025804a0cda9ecc52d06714ef69de8ae2a7af0bbc98e93d589ce1b3a9e7d2d3279d4eae8f293aaa7a713247bc5341a6823a4a7a3c3b307723d1a9e8c0ef01d20a440608157021e438a9e7ca9f161e179459453cd89ea2a729e2c16f03a14f0e2258751278602ac22583e107ae0f7c23c90bb0d66464407885ff01d24f348d78ceb0472080c1098aa1151a2a549e28a9ea79b457422580ab07c20f5c1ef90bb01de03a407885ff23224f349e78f790922082410953cf88960dd41b6855b22d204f40878338a79b4f3454f511ba23608ea9e6ca8f152e2a4c0a48a9ca3d347a457753cb809e0bc29e4c57726dd4f0e055844b2786435409e53c782be0a6a9e2c5db1d9e3cec135841922d22cea9e1d15d0dee07829d5cb9104ce2dfa87ac15f0dc643d414d45bd8aee070c2de936f8db64dba89ac57d226a4eac0e1482188320e547a241498aea1b6c27a85a11042209c3ec87c10291007e24e801ea3d32a3c5728aed138647a456553c185ea4efe0278752a77b2c3c27a8b0ca77715ac35042c9807e0b229dcc53506614ede35e86b10b654ed627f85051fe54dc636d9370a7670a4c0f053b18dbe44ae0b1912aa0c71e2439a9062a75f140c27e8ff2a75b36c489a93ab8f821d8a638cc711a1943ae37190eb052d48de0b38045246e05d268bc6e11a2d4ea61358a02a74f2aec503826915952e865028add04e22ae25c4cb8917412e8e37086d717452906213840f14814e9658c8b230842284a508c427142105062078140a06706ac8194e17897e385a5cfc6db173d4c5e2d29316a2cf19bc8b351018afa44020bdc03102f54e8e25c9136a5bb187496e50db8cc6436a9c6c62304714a662759298873f0aa41cf476b82da1daa89ec44f2279136e35e86b509b64b8434d85f927194c9e99392b2a5c3169497053a19d4236441a68e84a73f3e9415d539d869636429cdc17103754e665048abd04d22b329cbc997133a0e544c653938a620cc29bcc07f04ae038c08f537389b616425cccb99147e10545cb47e9886e1fa43c952fb867a36ba979c42708362c62030c1dd00c14bbe1208aaca4731b8491c92b0a13f1b8484f859ea52b090491dcaa304d22802030c06103aa48ea92acacb15da09045534ccd999a4db291dd2ef201a4bea8aac1f520ad16663708599211d429e91d8ad89c73147428f8e38a0eb416c5744fc19596490c5744d7789660bfc0238fc09a7f2bec5668241155134de66690c29a6b349c1808d8a9a672b5c55882411641336e0b18cda9a632b5c0ad8a1299b705745024ccda14e4da2646d0751979302e1dc83b31aed28462078a108127319425f803922a9018e25d8e1880c307749c981b9191a302c2fa92e3013e02943cd85f1014202640ec809305f2083406686cb01a606cc0ea830f25de138c1ec83df19b64dcc979937909524c149888517008208940318061199a34e2030c0610e361e646f88e171c164a5470140639e06018c92a8d5c999b385c69b8d311a8234fc69a8d3302d2135466652559fce4952882cc65220a225a822d04511ea058c4685393991a302c2fa92e3013e02943cd93930125302e35e86b518154e5634d92250d3d4e4e0c9830e9c2f12dc2588e169e0712cc25c84bf1e0513962728feea073382c19f8e02a01f16e48074c8d8ace3232025c04b02d201c481c5391808e3d3a9c7c5b90bd54e362fa8510a5c3136c960c4c10a1d48ee562826914291b26022923a8127029404942cb87a60f92049c1dd03721af435a92c103b206cc64680a10d361a7c16593730bea4b8404986c8a6eb09a49ba46c9814203165658ae315d2281c8348aba8127028420680850d961b249c38d5b0326031408086c327164e2411c929f25621b843fa8fa1106a285c502809314014a7e94f8b24a7172b5c509826915854bce47288f1119a221c83488c699ff1b8467f52c18d6a11e421f81b925e6034c36586bd0d9206cc04c869b018a08947c492c09fb7161c7ed9322a7133a146a783011d3d4b0682b811e9a8b4b046a253879aaa3b2c1808eb6a70b12e47e0c0311f823e727f8c3831fe14e0e2dc85e681cf174c073538187060dba907c069241d33361278ccc9c57011c0228e2aa6ff0904921537d84d2253a9bdc5f909994de635e86b50d3632342f89266a64f1b8460c52fba64e4bea5f9c6e317e643129bbd19322694bee97d80d4a6eb040c62a53738d7a1ad467684530d3d4dc695984f518314dbe27a85a0a5e71af435a92f2a6db1b8c14e536b897e49529b4c6e30b3d4d9e9589365a13a1672895d12b2115429637090a4a6c7058c23ac6e508ea3f4c85c53618bea19222cdc6e30b364d7e85390c2a6bb182c1e34b89971209ac13b8a3497132e241348a6aa6b702941b75347834a46c2994c58d265217c49a353598f661fca994c6bd0d6a1a6c64685f10b113f5e8cc8fd7222d4b461a08e94a4a3040496850ab8dba41249284ee78d961b2429981b1265201ec0ab4ee582c242aa6d1c5db084a461a423cda31dca211c1a7834b1dcd2dde1378b76a157023c21590aa93d711241ba49d993d609e44ec47778eee433a9abcfd519114d560258186a6a71af435a844f23992916136826f14894d4620b92e4a3d31774369815f048647a49a7c83d1e514d36294856ca697) (q (ReplayFast.packedGroup 6 0x512aa72c53d0b3d21b64368c8910ed269e36e846c934753944d186e1134d539636d86dd1341538e0b090a4a9c33d5c0e854df9e723bb4a6ec33f1e39536e0e988d0a9b3224464488a4a9af0abc1588cd0a9ab15d485254d3a9a610cc216898aa9a7228c21288aaa9a3158c22854cf83ea089aa66c4412305436605a8341069a43647fa93e4a99709c48f054c98b1e0ab415780c90721531e75683011aa153160558372a98719148b151838226460aa60c42f082e267aa5fc58307113dd60648f74a97b24d46448984a5cf194485186d30bb61f7497354bb8a92427aa5ad4b515ed2cfe13b8a1e9473287c51c8b3e94af10cc52b54b984d6368a9d2cea31c1a086c7674a1194224e92a5bc6950d1e1b3aa5aca09256e2bf2a59c26b23c152c615a8eeca95f020419c54ad8852108c58845298a5214ac36754ab884a2bf282ac4bf20a952a62b4855b0951529e7648eb7069636722fec48f0bf93e4e19f8e949e07110c7c94e178b8e0eba6fccf031c2e37e42568df6a94b17b42f984a8a50711549415055807241525bec27916f9325e3768c96a8bf517c6dd54a385ee125c19c482d905a17aaa50c0bf01720cd2a4fc037293b12c426a8790a937270412089bca9332b5c1208ab09857093c61581a2a92f0d7c90a53258b064c92a39c10528e552568c993e28eb7188c11d473b87ea039a1cec75b240d0aa602382a90dfa1bec1ce91fc8e13011c26982a9005e12b40b580690a3e122c39d879d0e120e648fe54938b960ebaa48c4990922142aa47c3f9277152361fd813708a5522e2658602a913171ca43c3f5075d4f3e10693cea90b3e7c83683e4a907186411c5481884e490aa3fc1f520d951f60ac808f203551ee13490c48eab15443aa9020a8f3040c138812ea8ef160c176838ea8eb1bcc7f25357a6ae3e7aa39c15d082a40648af83f0945f123c24f8602943f287c51c8a45145d3dde055813c9c9f0ee47bb41e583ca393a89cc46722711f8e2e6820a8f7f12442b6414386261974085910307e61f8c0a187bf06f951c60e58feea7b71b6c3c28787106a208c9ed86388fa7423c1e087d30fe551be36c810508423152a36c41106260fce847915f07e546ae13490c5020646aaa35c48d0932180a9b2d365211951a608984471fc206e409e4c198aee1b8460c93e2a8cf127c1048236a8c34b245504bd5a8c236fa5e4cbc91be62f52a32c0e71911512e19d82ab28963faaa31c4b302ed5186779834d1e81517e777834d1e7951762968336a5a336449688e84a8b70db49ec8374a8b35094113545781ce47bc11340638962018aa2acafb09ea2be2a29c34d1c15514624b848f0a19513e24d84930a19513624e84950a19512e25084930ad94f160b893c4a89312e41b393a2a88f135427c50b18c8a42c2966c57d259951169a2869aa887147c2a84a5394a62f2c2168bc68d131b5c344447d8992485223dc069030b510c23e847b030a0682a21c17917fe1d042408f7d034151062599205225a32525ffcbff02f150fe94c80c91a75461e216815d230d3f4e9f18fd326d950f620c8850a2ff106c8bf47d78fbe1f5a2c6c2910b1a1b3aa1dc0a1027950e626f82eea83b1bac23c411b82365072a1bc4c70ad950d621f8478a8672124a18c83525bd50be1208836a85b17142e39284a853047487e83ad285150ae08e94298cde0982a13c78b0535509624a84a70bf5508e26582c6a843130c2fd541f8b160bac1c753ff855e131c9ff541d822e00b2a0dc58325fd506628885b2804b00942545417811e3152997d32f071150560a7840aa827198c205517d87120e2c35e917ca1fb047487e54118cce19ac254540f8b061d4aa06c4bd076a19f4110938ea817198c34e5409817e0e3aa03c03f1ef1186e26e861b095150161e683f52522127c1d45403838a4a62a00c6790a9d334e01f8cd2a7ff14b425453fd806e0c743d482bca7f7169c3674323806a1f92038c46108ba01c42938322a7f31bbc2d953f7870a0f2a915c8111f21426664085e521111e8e3d1922a863b118422e831c8f93117422d93f68743117422f85b9074110de22e845f0b720ed421b87c9074110de22e845b0cf20ed421b483188ba117c1db85b9213220c29fbc679086d426684c83a0a7eb1bf416e53f380e601e43a9431b88c2117428e831aa457118422f922a863b01ac18e53f18dea401a9f7c04705b9041e2e083a480df3df403781a3020e1bea9f6c44f27754fae28e832080bb00bc02e52cb8f4a47ce3a59204862b011418a519b8e9a466a89ac575084e345a88ec67b096a152a87dc0b722693d562f685f324cd383e14786190d9d37fe2ab90fa9973020c65c4d3b80a234ea6f7c50309fa12a26a0cf55032d2ede5db8def1bfd34ee27582f2976f350469c82fb1a752d4624b848f0a2126ae2e68204931f44746f98b510bba2eda496c4bd23e5248649089911356178449649219be6263c2ee89209be7176c96545cb8b9e172c3674dc7876a37ca6e1c3b71c1d2f265e58b570bba2f226dacdb51b8e36ac6608dc2a22f13840ca47118da6194c88b87110d094fa62e285c30d9d4d3e0af86df269e0a729f3c65108321a0283fc6d7084a1794329907f08d9426e05b909a8c2b185c30a84a8a68b15649a250778dde41dc30a85ed0c914f962ba859ea7c314049f053e38dc2471a9f0c5071fe5) (ReplayFast.packedGroup 6 0x4fb445640a3855a0ac40a08997191224f4306865d08b6103c14282af23da1ffc45687f108e2058499780a311011826384833b134619c414288ff054218244c38865133654dc22d886312fa5324a7d891110f615dc0b093e318321fc485284f109e61ffc32b865b1f65218e22d9537050a15d443187ff0c96195c32d88c5114e30ee8349558918b15d4432833b0ce223149a587f71046058c15090a50b4213c49a848c5889e4d2446848638aea1fc440f904727c6229c43d94e529e118264d1828511fe0ab4158845d0cba1824a76898b2a521ffc402881f0efe218c61d893b191226541ca88c4987711744d1952911fe53b440287db131621ac4ca8c3b07b2262c4d188ff05564a044b384f510020edc7774c3b88ba54a4a7688050efe1ffc40f88c5a2fe0ceca92897f05560abc1b5853d27c921ae1ca92be90c70aac15682af056215ac997836b132a10344284609934623fc304886329f621ac2ba857712f2242c0a0840f29b621ce9bf953c90d721ac473486d8c161834a5e486b9346197422e828511fe0504207846d0fe21ffc30688c490c7197422e828511fe21d40a0840f10da183443187ff0fe2269a431c5750aee21cca64886a8c13042c32e845d050a23fc0b093e30fe21824305925910c518269f187f108ba23fc15682b10c12261464489350c1a218e3ff85750aee54844bc4609a7c61fc43ee816108ba0cec338840f07e60fc41cd8c3b10c6182430687ff0aea15dc4bd94c9121d18269f187f710461fc41508ed70ffe167c61686090a3a4d462798fb298774f8c3f882ad056230ec76b87ff2563181c1e94ed78aea15dca9e94c92a7130ee9f187f102c218343ff85750aee30eca6d82411fa530ee15682af05624cbc485470993460a1447f82ad05624ac4384896d12e625d4484897110e2050422d840f0cba423461d896e8e1323fc15682af05624d44ab18709131a26844ce8141265e265a384d3512ac653244d1828511fe1c2422e865d1dae53b44c595290d5e201c20b88230fbe4dbc42889671dc70f644ca4ed78cba1174a6489a3050a23fc15682af082211b43fc8ed72a62201276bc60b0c1a54e4387886c8e130a1447f82ab055a0abc158898713362444a9b887b0846116c23680b3183215dc0b091f10fe21fdc84f8fff0ffe3d941a3834d0382195c0688ed70e123b8a9a8c9a3055651b4a6d93510aea050c4c3899b122221ec2118161232a47c484f80851fb951b64d1946d0286261c4cd899d10f6108c2368163232a1fdc84f8f652ab94d464d0899d29fe2452958d4fb2ac64d440ea92b12acb15d42be8914a56311844d1828511fe050c4c3899b133a244421192b10fe21fe47ff9537100a0764468905b04a236c2a9bc2ad0562182c3069536a6a311844d1828511fe0ab4158896d12e625d448489710282103c32e896f256230ee64487f1187624c20a1d3510822050a9a8c28511fe53b49a8898aa8db1aac2ba89a1133a058c085946caac7268c14288ff12f225fc4c0897d08b60504207865d2a7a11b430687f9100a15dc485937f29b5558613a80f1153d557e15782b1081632ac201555d868e47227c0cf811929556e2568fb2aaaf14f4aab5559853e23429adc2ab055e4d6aaabc08506dd55561698f0aaaa70edc6df5551876e3ccaaa7c1b906d9553636e9252aa971b7492987f31fee057420a81050255541615682b10c165412aa4d06f0471551e13a82430f1954ae15782b10ffe479c328952a8ed30ab4158860b0c1a1da2aa2c4930936144297ec57d25f9550e3068936900353b4a97952909ea2002a76c2ad0562182c30694ecaa83117c22e8992aa4f02d40599526aa7f076c2b6544b8676009c00c82af03b60764056944aaa7b0ab41588933191225ea436c2ad056221b2a9dc1d911a1418613890608213042484b55058c1a5412a9cc2ad0562241c644890e918b0ab415888eb19122312a6cc2ad0562182c30694d8aa6f264c6448938a6874d0c3f94d378aea34daa9ac2ab055a356aa99c27728dd4df69be88aa83e717040f955318ade0e22a97c2830512536c489552d85a64402a95c99b21fa253aa94c5750aee549e4bf94c9122516660ae85750b31248e07889229d8b0d0476255259156113c4b95523915603c44935521a99224328acd159278d547e04791f0aa3b15dc4c0551b929243f44c951a980d6149c0d14c6fa352433a48cc1530d9d1da648c8c8912450e8e01c84bf067a31bc1d141f381b6093c0f9876920415466088825caa2f086c632551588be11741d25513a97e15b28e1c167097214748e18f9c9f7312fc7dc4b3f83b6234251ccb3f147154462b5836aaa1f00ac00c80f688f700d423d550d806212e41b38178a1531b5c854550b8a3a0cfc2a65509843e0edc04949098aee15d448494c912d54d5626c9354aa0f1aec34d5505927e32244cc5503850e0a2448355018aea4dc2a7fc4110f75028ea7e80270556113c051945aa9fb110ca6b54fb855a0abc9915413855e0ac4a0954f98166033e0b080cea34305848d0908ea9ef058484f444b889602ac1b6515f885a057436b90a322be423aa7ac1dd015952fe15682af297d53ce21f94d6a9e30aac15780a3089e0dcaa77c45b08be11844bf896587ae25ea4a1c2af0562250c87e8964a9db24ec6448994a9d7322449854e985560abc7f554e7855e))))) (q (q (q (ReplayFast.packedGroup 6 0x15ee0a0844b029305042bc88ff00b6228c2ed84a50926028c2fd82ab055a0f7c44c954524f105060a0805b111505062bc8141230605244c5899b0832175a0a4c14111ce460c47f8579094a124c05185fb049a00ac01384a10bb61094388857b29b6082c0d88e6f1c9a093c76a4141855e0ac4051814108a2327c35888ff0af225b44b987111fca23420a0c40d11fe15e43698653050a11142bd814110da262c49a845b029105062068445028223fc2bc82ad0562175c958840d0e6e116c2ed86d30ca60a1415582af0ffe210c340853d0f1b02ac1b747378e22536c15682af05621cdc99795652a3a242a39bcb3f0e23194c0b194b88baf15e447f85db0282194c2528493014617ec15694ed1336117408585d721a21c444d094bf12fe1cdc1bc8f128e6f1b4c32982850ffe210c96c8b3e8e23176c369880107b2259a2ebd4ed0da6194c14287dd0efe210c40292d92a5223440ed89a0828315ec2bc88ff0bae05044ca94ed133624ec37fc86b0fae50f20a0c57b0282175eaa088ff0af21b4c329828510da262c49a81498bae25e437f8789100a15f448694db04d605222bdc8ff0af21b4c3298285055a0ac464495410af621b44c585d712f21bfc402857d121a536c135905a8dff1fe423645d7a99253eca5f890d10ea26349f1857720b115ee15682b11912550447f85790da6194c2528493014617ec14282af0bb615ec4ca94ed133650f41ca877f1e4e3c5c40283792a5225fca5f89a08af70ab41588c89028305042bc865311fe15ec6d1816102c654ec43b457b84de248a0a0d5410af223fc0a0857b04de03c4492457b8282182c2ed86d30ca6368c342816102c6210c43d94db23ce53ec488857d12f9112e15582af089515e60518904829710348c194c0829309043c6405b8146016c482412f84d20a6a02dc121055e0ac402d840d29a61084219898708061ac423c405b80b623fc0a58979025e05740ad81591316234443a83d707be077c4c2896102922632097c14b29de016c4bc886d04e223fc3698803025e2434a6d86ff0aea15e42bd942700b6218413888ff0da6194c401833b054221343428fc32996175c7da46ff8da6194c1428710825f09c43298103050a0aac157857d109e201c39b882b025e555ca65414b80b621b447f86d30ca6200c0818285299253eca5f890d10ea26340ac80b30aee1bfc0a58711909e1cdc83046ff855a0abc1588f971316499499783892a8215bc80f405b894a124c05185fb0206200c32988ff0da609c42ed87110d0a210c3ba90cf10961cd442487d5024200ac00c80f721ce0f041df8131041a056406d803700d205ac19d82a1055a483c6a18e0105fa011c37f805a9007028c4628653100625da462c0a3122a2312401c0a3122a23fc46288030d4a539c59f890926e9245648a84350862264248ac977086625b2462c8dd11fe200c05194e7167e1b7c9ba88c51213023c0ee8882918b048405182ab055e09c4a2588d102b6443c29e8fea9007040c09080270032021405681d911a21b7c1348c548147200c05194d7081a0ac445794f3049a0764822480381460ac44578803111521ce37f805e9007028ca7988ff10061b7c59f89a29007028ca6b840d28260404a79829f11a2056c134880322b221fa3ddc08f1f41182615582af0ad65312051c0a30dd611e405190bb028623bc47f840d0c1221cc3dd897511362cfc0ad8269118a22061eb896e8f77182405188ef055e0ac43dd94c9110226041eb8313272e3c6a440c1d70f77182420680a3217623bc15582af0f76245444694bf1216440c3f387370dee234489180850ac63faa3ddc609081a028c85d88ef110222b4a5f87bb113922064398609081a028c47788ff0dee23440ad8269110252fc1eb88c50f7625ea462c6df10a2509c3f3488191a209a436f810b055a0abc44093230f762602440c8d1282e2202439c609081a028c0a188ef131a25b4a5f897903ae1eec4864609881a028c0a190bb11de23fc15682af0db6182443688730ade15d41c4897890db23fc15682b110d921ce4b6865d08ba0a1401382ab00320ab415788050ffe4b943bf881f12f24394a649323121a02b47ee91ea8c1323fc36d840d0146050c85d88ef0cba117414282ad055e0ac4304889b29b2219440292e50efe2274428932f1149219615682af0ade15d41c4889c8c131824aac48639b4a554c6db465b8db60ab41588909100a182c30694eb12dd1826134840d20c643120a1c2ab055e1124a8840a391de050c0518609167e1c2483587f10fba218c88194bf0cb5218e38488ff055a0ac44b6814112de32249bf89308e13103c208896c8cb723fc4bc814110e5050e30480a312e6196c47f86df297e25fc0a1857d03ae244a32dc9731316105ca6d8913297e1eec4bf4609814623fc30485610676042c12682ab055e0dac1b7840d2a4a113c0428b3f0dbe4df462a46098ac223fc15582af0c12196c451954d082a1fcc7fb836f010a448c59f465b8ac20aac157865a8c13158415582af0c12196e227836a8c13103c47f81410dba52fc32e845d050a0ab41588c3b29b222744528c8911224dfca6d888d0afa1ffc3f8846c814723fc15682af0562268c3848609131a26844ce8141081e265c644893d014611b43fa88350cb6536c48a857d265e260232dc60d048249d431b82690baa) (ReplayFast.packedGroup 6 0x181c30582cb07b224da1f5c8ff11ce241421289a70ffa1e2c3f88fff0fea20d40a582b70042129401582af05620834aa394db07d6081c2508907125e43f449c8fdf112245bca8c44a18c1a08fc96f43eb91fe239c4828425134e1ff43c5954711a2536c7f286b32a91052e47f86dd08d60adc23088e700420aac15682af0562176c2f085df0bb224844a9950521fa267c20789a70fea1fe43ec814b062e128449f82870af60edc1f58ed906f220122bdc2b1055e00844a990fd1e5e03c422a44a185620abc4a990fd133e0a841568c8903ea26641ca8f0b0792399c16c80fb0ed511360258021055e0ac44a290fd12e10ae61ca83c9028a425a15bc2b711ce129424985fb004223fc15582af05620ae42268ef31e6a0ecc79d84a10da615ec4a3897f21fa269c4be84550fe604ec415836f0a7a4f9a2bdc2b9094a124c2fd88ff05560ab415782b1297e0e2c1c4932f029e15bc35a86bd081611549cb80f102760dbc7f2853d11a248e478344a1855a0abc1588953130643f4997899f072a2662226c2b711ce008447f82ad055e0ac42ed85df0296254c4c189a521fa5324a7d94bf0712267c48b8883135215bc20791f102c2320484f42b991ce129424985fb0096008447f82af056225144bb897321fa176c21284511e750ade15b82f905560ab415c94bf2502356a15cc8e7094a124c2fd802111fe0abc1588983128e176c87e8f3512fa0e544b242b787ae077e47384a5092617ec01088ff05620f7c4b487e112c60e544a1404b8096239c010849305560abc1588ee11e36052c15b82b91e4631ec7328e0318c23b0a0a5c2ab055e0ac477083b71e35028e1578f228097239c01088ff094a124c15582af0562012c05183e721fa53cc2fd89530bb63bcc15a83df1285028e025857b297e239c19d88ff094a124c05185fb0296176c0ef91150276115a0efc2ab0e22196a0a5c99f0626260a051c04b0146052c226857b0676009c00c94f4829715ec2b194e8814744542bd404b91ce012c20680a329ae052a025c021055e0ac40ef90fd129e012c250894705620abc87e8021115e225447f86dd08da1fdc7b2857b03ba18dc047886e8c6f077431b404b91fe008415882af03be43f44a786dd11ce0cec2528493055617ecaaf89530c96176c0258ef28c6f472443741df8af652fc0ef44a1a97e15ea0efc57b0676008447f84a50926200436e846d0fea20d40ef894712fa12842298451167e199429385d50c024bb4499860d048218da293c6652079128647f86dd11ce129424982ab094217ec4c185db0ca2012c78044a18042251c2bd86e90cca158c34f41df8626077c49c88ff0af64dfc59f41df8626077c15682b1191200844a5857b11ce0cec47f84a50926149c25085fb08a2267c2ed8f3a8a4f23fca9b88e706760aac1568453114e0f941878eed09de0edc82744a18cca54dc9768b3f094224920efc313055a0ac4644899311fe54dc36e846d0fea20d43ec857b06760084155935d05a6250c293887b1e5e0c3c22984ef03be1cdc31c4527856223fc36e846d0fee3d942bd833b0556472404283470682149ca688ef89003266c189897e8fc3176c79a473791a223fc12180f111811c461a08ef28cb70aac15888628af70aac156944f2a6a0c3c46c414b86762454217814b116115e67418d928a4f0aac15782b11e4a3bd41a08dc08943090c67041499d720edc76841418d761a72051c423082e266a02dcf230cf63b0a010c02111cd012e214833f26864b52010c1410af2129424980a30bf6093447f802b0042009c25082a10556126c15682af0562176c217857b0416016c29394db0362065c02588ff0af20504217857b00b6149c46884a50bb60cec24980a30bf6052422c45278e2253b432d414986760aac15781490276149a32dc6d30e224b6449d8849048250c2293cdc920823ba41a38daa8293124c250953e80b723fc051805b0af205042bd865b299a129424985fb0e6e0522025cf2b1e8a3c0478c8e6f1c9a38dc2e080db056e0ae426c852700951cde2ed82ab0c16183439b4149a99a175c21785db0da64b64424883525be090449c83d7029224da32dc42f0da65364448944b11a20904a1992d88af720042bd82ad056232240a08579085e23fc369865300b60a143f094cd114a117c32d87ff0ade0ab4157838910ca2274456857d03ae22323f0c57b028215e447f833b0146557c3f088d10e2223d2400c57b056215e447f805b055e5364a668c9f29da1c4446887e18d623f922bdc229028215e447f85db094a124c05185fb055615ec3058737aa6e3bcc1578f230676124c2508313067e54f4a898f408af70ac40a08579085e23fc2ed833b094a124c05185fb05560abc2bd8f2b1e020d0419f8db503723d322bdc2ad056232242bc88ff02820cec2528493014617ec22b857b0276539a2bdd4bf0af623ba32dc6d310864b642ebc6f711a115ee21785db0da60a140a4897b22064b942be87dd121e210c96c94da829310bc32982ab055e0ac41ca943d1df63c9c3ee833f10861a020a0c8ff0af21b4c32984a50926028c2fd8285055a0ac40a08149299a15ec4b689710bb6117420c85d7191225bc3058821287a1f843ee877f08ee20d4421865b100a18cc34089750ade13bc29e85b28baf15ec4b685790282052447f94cd12e224c430686ff1101)) (q (ReplayFast.packedGroup 6 0xada291c17302e2415a252c019275e3d82250c6b31fc9126e2c7931083e3061c24181f089270f34675444d8c7a190c367444b82760fc603c90f087df236c47b854912010fae30b84ec879302ac9cd43c78b5a3faa1dec27514b10dae00c86690cda37ba014c017005203da18fc0331f4d0b6620d8433084e2fa2169c27116950aee0ae815b02b227a215bc17302e219bc13242b1885a1a1a157c40b080a198c22c42ad9616283456892b716210aae3718c32854313042b641df82c2406a0a5c6e522550066249801902950516309886a803352fc0eb81df00320a84372816307b6051445c88eb25fa2382150c01907c223d20efc493167e052e24d814505f2143ca9a414591b20f8c00c41438dce4d8207ec76f0e85028e35e869c805716e41db892c804309dc82d40198296006401082ad05560c3c01582b7289d0086015801903be0082013c5e104864d3a010c02b003253f40a18021004e261c45184151315009e013840f084e229a013c8ab0836266a010c02b003253f40a5814311fe009c05180fd2a5e53b443f88ab1336549c771810502b21174010893b10d603fc3984021aa1e00ac0108143129e496c8aa81c520dd03f636e8471208e058443340a3828623fc4c388a32a9a262a013c8e70146009c1ca802b003253f447740a3829600841ec85d702960f6443b88a5020a050c0a58ee302c21fcc7fb801900560aac157812b010a15ac1b74027804223240a5802707b223aa013c7f50faa1f640a188ff0c160f2407f8027131624ec1df8143131623fc2ea85e1299e249a013c02b003253f401388ee809715d49b44027804e028c3fa87d911fe182c1e480fb0bbe03f40a582f900960ac45978d6a81f71f541de40a38fe21f743fa87d911fe182c1e4814507e219541f78523078e052c17c82ab0562228c775886111fe012c15084bb05761e3c7c1873f05b20c7c035954a804f1fc43ee87f50fb223fc30583c9028a0fc432a83ef0a461b741e3883502960be402582a10c66134c0138861014612c483d82ba814700ac338804b094a0a8415582b11df63bd4610955b1df1009e3fa87d5077d00660a582f90286012c01088ff004e0a841558019055e0ac44a2896d10be25cc22690fd0e120f644b780a30c160b4c438816108e21fd43ec87d506d60f2444d8453015a03ec07e8ef51b8200dc04386fb0f1e0af425d83be85a7052c02583d9014625bc0a18973089a1c2447f82d306d61fd44d3436b809600844a28111005623fc305814312e61134384896d0fb21f5443589310e2a246c2f083be85a7052c02580cd11fe0f644b7860b0146050c4b9844d0e121b7415882af0042251487e82f905560ab444d84532a9a3c5477a8d750fea011c7a78835097612c431942b78ac24d6a0a5c04b0296237401581df889e18220a5c88b0286012c01088ff055a0abc158814b128a257c87e845303be322449883d30c1a1acc015804b00422514332814312e625b447f869d0d3e17542b1904f09ea25d20efc14307c9052e0a183e502964a0415582ad1ab623620a5c2ad05620f4c36186b30056124c24d85612831050e1eb802b00960ab4158814312de028c0a5896b07be55544af414b8056050c02580a3297e25d40a583df12bd052e47f82b105f213d49408f308147012c4b68dd5089900ae01582b1055e00844a990fd133e239c0518999072a052c4d282b7055a55540ef40a38056052c1eb89a4805700ac22588e711fe176c25284930bf615ec1eb82d2805723fc15b84610da6194425284930bf6239c2ed844b083234541b593e7108615ec05183790ffe1834305802b07d60f5c49b444b86d6239c47f85db0da6052c15b8461094a124c2fd8021055a0abc158894f2a5e53b487e899b27ce3c4c421952b06f23c8a1b5c2af0556112c206853d11ce10641b5844c8897112c015c4a5092617ec47388ff0bb6128468a80a3056e15ec1bc86d308c20f5c16986510d0a00ac42187ff0c16550a169c2b70042175c16981de8baf0abc158951a8057128425284930bf6239c47f85db1a2a028c15b857b06f21b4c230868510861ffc1eb804b004223fc01580190c0e182c11b894912de07d49e180f68af70ab478944a1829623d2225c14b0cea0fac225893b02961284468827504ee548a250c14b05620abc010894f21fa266c47f94ed2a5e1b4c15b846111ce0ab414994db122615f440287db10d626547f283d90d660b2a225c5d707ae09dc47388ff0bb60adc25284930bf60ab42bd844a87d7239c47f85db056e129424985fb055a0ac464483eb09421bdc46882770af73c4c0ef82d301e22292250c5d70897012c13a82771236112c44743eb855a0ac464488e711fe176c0a584a5092617ec01082af129e265487e92c51335052e1f584a10af60ab415884a1191223fc4738905084a269c3fa883502961b7423582ab0c6613bc18783e48af70ab41588c89004223fc303860b0ed24c0c4a4448b8c9e193424544a18042232447f88e7120a10944d387f5106a1fe436e82b708c20abc15890fd09420a1c30692df0482536c2bd88050ca223ba2bdc57d1171128615882af21fa23fc4738905084a269c3f9882b02961b7402582ab126224e432893e70d0a14f425094db04ee1e3444844a191fe1b7448288e7084a269c32887f908d60adc23082ad0562540c483857d100a) (q (ReplayFast.packedGroup 6 0x58483e487d83ae49122fec4b90f321e4c3a58fa318ca510c10686710bf921ee24e84e109be21e6029802c90ef198c34d48758d861ad43244871843605da437c429297521b6808936e90d7138c9ea48698e9a49dc37d81bd186119b63368144803300649e8486780325292432c0192951218600c934490bf0064994485d8032511242dc0192821186e00c861a8237006408d48518032452a424c01927c1210e00c93ae9043006483b461580321852401c0191ea9200600c93b48ff700646ff47e180324c6a3ebc01926091f0e00c92668f1b0064935476f8032474a3b5c019237d1d6e00c90e28b1300642c441ff803207fa39bc01910b51c2600c9050835f00640d746a380321a8a343c01920251a0e00c8fc48cbb00647f9402d803200b2254c019095118261af8d1c8baf1ba48b6459b8616143a014c02906dd05460a88918856f057415b457b82ba42a225dc6d90e110e8e1d983a2894f0a4c51c44a386824ff223ec1631fa511d6372934a87df031ca3b43c98976393a031c4bf00c50e061ad847c86fb1b945d140c1803206f400b80c0856f1b5c8b842b19fb65022118c6d925b107961338a4483bf15844f54049818e4cca014c375088a0ce2012c025009200a485d88f0804b012401286e90052158c7f08171037602140ed81dd0462077c0f28411004a076c118905b119907961be88da83bf005c4ac88790dca43ca012c38103be07940148049002e0a240b9816f02e20ac405080250376436c29e88cd11ee230c47685770dc61d6c1e4845d0cba23a415b88fa879305bca4142b18052077c0508171037614f41c08231002e233447b857721d608f415888bc870307640ef437d80520f2402442b78c16145212ac33b027a3d7442390850d41009600c804902e200a405081bb0ad6129c24a84a3093a3d740128447287508c60148231009205c40ec817320ae231c12a88cc856303c4014423180520794118825584ce03c445e4231919a076c0efc23104a904a637081de8053221c014886903ba0764094817302e2012482b88c7119a23dca3d87890efe1bac23c840d087e2394476885107ae23a2129c6eb224900a6066802904a5095600b81bd03c1094e0948049002e06f40b881e10ac618240dd402986fa00a2094c12904630a7c024419b882a1fea094c8cd03ca04a4134888682530794478816321721e2439a81290336221c2bd88da8337066c024412982e201242b181bb010a04a444341e582e605c40249057118d066e2b587c2816f099c05b416584a611d412a414d806248da05bc23d03c9012615b8165002e012405b88cd1202231c15881dd0f86194c47b853d21da24040b288cd070223c41188163221d02de02482b702ca005c0de81e10bae02da094c103025102de0b28893119a240446388870e6e1dbc05b404982ca233415b8165002e06f424a84a302e201240f0856d0376028444983ef1d99012615b804903ba05c448088c70562236c43486d90e121e0c415814d037614f4a5983451b3905364348017010a43ca024c2b702ca01240a688cd05622404463819b07031254251817103ba221c05081bb278615b20cdc165002e06f40f088870ca61b642eb928911da21a446d93c7083a1e243bf90e4829b0adc0a6819b0563240413588c6829b05340cdc16511990536480804903361e0c415814d0463221c3b588f0833742e4478414d8db2012415b801702e20534343853d0376021482d894d11520284607887c829b194c82d894c80930adc0248103118d01260b282b70242224c4808049029a1e24425895d12b6066c7fb87f32331066e0b8894112b6194c36b91c50e5a0ac20a6c7f902ca0adc0908893120201240a6919912b5053639a814d129a10b492b414d8e6e02de2168433131101264808165056e0484449878d002e217446688c711ee1b640ad895d0ca6040c2bb91ab0e6e1e243c08783033610d421087c11ffe1dd441588db11da433c93287c311be14f423080b7029a0e0484d859b0d06479c02484af04611f0e00b81bd02e231340dd478d82ca048444988c702ca23343b7c6f50e6e103423c473792ba1e0c41586d9020605c4a59872d18a90ade480817302e209740888165056e233413b8886856f05940b9817104ba044412f864b056e2334476888702b61084a37872d221d05960ec81db0dee23c400b817110d223dc48081610aee05944638737110e1dac8f8872d213d1dae2068413085223b446d876982263dda39bc65302e209c42168103212a42dc396c53d189d059642e801702e605940b895190c224664443471582de08d223ac19b04610df6a3a8173053e516200bc8b5002e07544344017802e22d40e988cc802f005c0b08475116a1cdc05a8715116a005c3b4826904d615d448088870ed60df43e187b90e5a1fc440f876f23924234025834f11b51dbe0b78171089e4d4c05594e08ed70c4486d88ed0626236c22780ab0ad60dc23b4c1d711ed1c5638a88b48e6f1bfc46f47158e2a231a00bc01711e11cc60af936c8e2b05cc0b8825d04be053c35e93c4802f22d41ef81d7092a12742878016803f10f419c40178dfe007c24a80171ef2356c46a471182be34da384c26b278d1bfe064858f278919b63eb88508cb7184c37f4637887a11e2304d0cd2669175e0558565273515ee215905a879315ac1e442b7823a) (ReplayFast.packedGroup 6 0x14d629a846692fb08646c3497b9a9a39c417e8e7292f3349c6c582fd1b191e4601b879092ef3adc76582fb1d7925ce6aa89731d9525d630a864892e70bfc75e4971a57636424b7cd351b2925b62a98fea92d7259435d814292d305fc00085cd046614a42544967855e114a4b2c5f512c71b9c34d49618d761ac4324495f8272055a4adc3770aa525663ac830e92a73af46aa82fd1d6d253e34888cc8f2312c43c845ab8dde19942ae861508ce16ac2c08820929b21440ab494b81be00b24a4ca75159e4bf4569494781a6055a4a2c11b080d250e0d6853a9283216c2014923924627fa49fd22d02e924f6a41823909ba142a49dc67f0cfa3d0249cc815280104ce28e8132926f095c0dd49358b9a081a499c2392906137428849318a6a0ce23aac51f0ea924be74e8e750cfe3a82496ce0b1c0e19fc6f4440990b610221b5c28d06d6119a491ca6f15262a844918a9a924f020419b49258982525a491d377233124861478156923733b4073491981d603cc06040bd817a055a335c32f0cd650541c8452fa06e14bc1b744638866118a160c4bf0581245e2c4891581820742489c04d02ad244611a890fa71a0eb2486c82d026a055a485c07f02ad24263298271230d241e19a83330a6a101a482c4b902ed073e55a8a89153e0904546415382a6073a480c15324f521ae0a9886a915b054c45644a582a61292226c153089923fe0a989aa8a53054c29448f782a6524a47ac153236523c60a994b68033054c00c48ef82a64ab2472c1531f1d1f8e0a987e28b1b054c2c648dd82a649c246dc153261d172e0a985ca919b054c9f448c982a64f5a462c1531a8121060a98e0e905b054c947480f82a64a32367c1531ec11b360a98cde8b9b054c2e640e582a60392362c15322651ade0a988408d47054c351468782a61a1a31dc1530c7516ae0a985aa8bd3054c7e6446982a63e22233c1530d9d055e0a9815688cb044c223813c88c71b4c96b43b195c22b7c53b8ae9157653fc573431582a649ec17940058016001404842d9a36e2312166d0290bf50a8e24c84910a1d054e60482cd05f20a8c62f803102a61adc23184670d8a0f9431386491192308c84388db097a3e743a3881d05b217a418a88cd197d0c5617e917885b30ec42dc82fd19cd0b3616c8d0708c6119418a845108a634841518c5f0062054c2348c650e921c641668fbd11c90b360a98c5f08ca118c18a82d91a0e114433882cd02a631943a48719097e00c44708fbd18e511a62328463062a0b6468384510ce20a8c6528c5f0062054c66e83b1097a3e743a487470e3220742f3863108d10c5662f81530676441418a8cca88d334344648fbd197d0c5615188dd1a36317c0188153097a3e743a487191f7a3392166c5b910590a8e18a88ef0546119423182d91a0e1b3418a845311de317c16684690c8a03c48b1849f06623fac40746cd85b2341c23184650d9a1a5c322845501e217fa18ac33b18be0b3440783151995203e691815308c61b14464864505960be48828cca859b00fc2658f7905f20b3440748ef85b2341c231846523b123b63a188eb8e0230f2474c1c50375239e248850c91cb054c63a8cdd097e23860188cfc901f054c6868c71101e05ea46fc4990c012376233846923c60c1c2468c0291b30d349b5480f9f7e1afa366c2d91a0e456c40746bf8062304a301c67b1f4d054e46c8153195232741108c4682a7236446e8c850d8a054c638817f04723a5a0a9c4c311b2237464285c902e6083436686bf0d6e054c3628e97244208e41318c7b0c06221c0d6886691bb32d410a8c5e91b7305466e82fd19dd236646d88dd18e21b1446c823909c24ba426182370b9212a435f815322e6488246ec6c502fe08e446c88db91b631ac10e8c4a91b7087c10d8cba91b33a5c6438c43041e312a46ac4e10a1d23462d6902c919b332c17e8c089193119c234830b287117ae11081770e8e1d1440e8fa30bd6121480a48c389ea285a45ac8b514a10b6646182d9081a1afc35b91cc862b3434638831518d90b6646482d9119a435a16cc46308ca0b64468840f083229aa468c46508c60b64533842514c92336464846308ca23346788a5e919b118c2328cac9193230c20681531eed230e20686bf0d6e119423488c30d3e1a7468e8d23220e2332461c8c308c611944648bcd17a610645e348cd99ea340c6608cca91932324212840f179d23164628a5908262952464cbcb08262f12462c415085a2f3a20ec41d16bd230e4618cf5067a332c46288c319ea0d148fd8c289187347c46148c79646177459043b18b7216ec66783b1191523164618d13068633d2461c46508d2400c7e888c319b20d3c60f48c386920d2c61a48c1851a118c375866510d522f605a9130917317942198684916b28c451d46138c264afa458c4a1260522b62d793fa915717dc2f784a891533e048fe482d897e00e41db882c883b4c045ad841d16d1229e17a8d5a914b10a482d46998cc61a62451c6e10b412276059887e827f108409f489b8856547a44cc4c30c05225628385010951224e37090c69123023c7f1488f823a19bc975488d823a19bc8ea83ad04c1222e73c8e77076639c2443c17f205e13846384883818e00b2440c1611b45099643081ad191e12a20e7c26502ae073c841413f820a425c09f8c6287e704140ae83f290ff)))) (q (q (ReplayFast.packedGroup 6 0x2b340a58af6970f2e1c53143459b2a3cac1a247e18ac61f842d94f1d9dda44147034e69a20a391670283b71c19286e2bb8575143528f67978e451e3a07cc73443bd877a2d0c511827716bd0ef61de8b9304f228f21dec27307793ed665c838c9e570d2c97d4ccb99960dba78dc38d20e53a0e08d840a8de31bc437585fe9b1f2a2c7958a9a8af33a0c2bc8f1b067a363a7d3c4b3225e05e27cbca8d02962a6a5a0cb5302962d022e9c5d319113e4e948849f290d31360718c4d04093e3e54f93cd151d3e26a2a8ade9f0314d419b4f779be2514c6c04f618dce19227aac66508a93b6e76d889699c31bb46704f4fa5e2233229ac5310a693d365b2924316893d161fa83aa9e572a8415b89fe9e4f3c8c1a08dbe868b36941a28ee09e4b3bcc9b58e0c9e033bbc7808f1e945f28bca1b459993fe2a4c54e859915353b9e1c491af1dcd2dbe2468b6e9e373a0c6c54f198ace25d278bcee3054139967328ad89e2b1b9c4ba4f078dce1a724cec28f13393c061a08dba9df73bac1da8ef29df31b6ca3e4ef58c321daa297c497091e127c2974ee9957a2b341358afc92132bbc55d8ae91212281a771c497091e143a76fc3590aa53b5e76b92449dbb32e4a1592449db73edc9054ed7a85640c200fc01f06e9239e24c88e69da32b04568826b162139de5688b1104ee2832001c4b300052dd613b8b7494c728cc531826b147d230e4618a149ce728545938b1f056e2b12737c7c3071d399627a8ada9c9f4b7443247bf893e1efa1b5c6ef06d50fce20a83f2917309e445c457d885615f25bec4b92885217e012885e947319a45be466b8db628e22c3c5870cd53936375943488970d842254ca98ba232a21d7c3f506b2123c19b802309220eba707c0250951221e0bf88868913117c8c242a982b245620b5c489055101be0b5806e9c03106c97348ef851e23ba6ffc42b1a2d37be137907e8ed74ba43b54a6b885e29aa6eaca590afa297a4b6c33b12d937267c98ea0803f007c1b74c1f983e0dba6e0cb0b162215ec5064db5804a1d6a38ac71514d136ae1a89359211d365678e8db906823bb26c6ca91159a090c57d4d7586620ccc24b801b1fdd350e6ef90551d09174e2e992a71fa9350611a823902e625fa69bcea11d0a0d2474e4be5961e4bbc5684ba181c6055a5bec1fd04bd1dbe012876e96f7281c577827715952d263778648967b2a4413a8afc95932b245be4aa395722a8c1208ac6946b28d459e8b4904da2dea59ed26904e62cf251aca4324d228d2564cba104ee09a45644b7d94324ea4502457d886210d45f2437f8afa0dfa598ca9b164609e450942d385a62cc20f2c1e516f92dfe1348b7e9a6b210c5a5407f80fe06c2698cad3159e2a949668a7494b311ac8da8a58944328845a0827716a929665298425084e2962693c6d72686423a691cd6d1dda0c0479b4d218e12119a68fd4c71d11346e331861f8c3e119a15bc271056d34566eb8e051c0637440f98de89a2744b463b40bd922602f47f74d0d8dd21a7a683c0810665340e4898fee99fb14142544cf58cf635ca4bdc97b0cf64d02678c8cd22c533be94c830e99cf210c3228b4a99cb19945a54ce18cc6119a66fc6bd0d3d33769db869e904320844b546399ffe426a14bc60b0dbe0a5c41e86388e0b145c3824cd9896e4e7c2a64cd5a7a630ca455d2111f3920864108617028521d62bf8581115621d24d5d1d5075a26aa667c17f0322221e0008886854f0a9c8e14ccb8b66401c93f4cc185fe34f265fcaef15d210b45034cbb94822e6265ad1c1141932b666d8d309953096c071820a822b098c08a893504bd329626385fa993f19bc9674c9d898e318a645c0231979321e2138425143131ae6408c6b15ed32162188a1299033204504842314193206213930a98eb2b5c5908ac3142631ce36f937498e30c3c435930898d72c6420f8a1298c723342fd4c5fa73a3a7262ad4b515993136146815698970094433869a988f1ba42d986bd2729310e01d882c987700c48eb4c398bb62b4261aca17140209045024c338d721b2c2d94c318d663352617c35d1fd930a601c949c984702041fd83389843123424c85fa983f0ce41fd8374982b0ff422a4c138a6e303e14784a912fe173411b4c0996b6490c5a14af1959a2bdc5788c3914f1300e565936315d12fb6565814b15d12fa65478acb047a2a9a5f3ca97151229bc9668a9297c72c8c9b18adc979f2aa45788a79259a2bd25e6caf726c62b325e5c45310ee11625e3cab715ba09045944bc589ba18925d1c05310a12d2e374869a967f17441134ab5971a052c5d54a6992fe08da532c03f27a529861ba843d2061295636e904b238d29165618653164528e636e86d317d9265607987d68bd30a3423385e9132927a635d89e894633a143188ef293d741e43248619032d27a629d897e935719bc94d49a9919a46724d2c5cb1f090ca619487529347240417a49a18046032a0c7c913031d267e306942e933b25fc233415383ea054a4cdc04d0329266648082f0932f05740ac89ce932b19a4254461fa272187c254499386020bfc76d8edf076a3b72440c16111021aa46744991985e017a4c6c86710e9262e148886b200926267a086311e7903960728f84930f2f8c5f3842d14c12616536842514d1260e43582f29303353c74f82ff1d2125fe310861d0951) (ReplayFast.packedGroup 6 0x254c3038c35178e34cc15d8277254a19ec8268ada8d8b16b42c9820d0656025c19d8bf50c3736447428ea11bbe00dc73845e9951a27fc13b8aa08657025c2d681d703b616a40ee85e907ca4e3419580f10276073c69b8d94865743c49f9832b11b517a60d9809717ea16b40ed8593067602ac05485e907ca458c9c681cf1ea63da406e80df0426097430d86a1081a0d847a68e3d1c722ff46f08ddd1bcd186e1f2938d039e2b2473a45e9804a02a404e80ab0366025c5fa8b510b5a16c42d483e5271a03ac4ca83ef03fa21142938ced250507f61f28bf516a2130ca1090b10c36137c43d82cb02aa346c8f740978b5a16c42d484ff0a0a17a43628097210606ea04bc6c50bd207f41ec81db09de07741e38d8d012d1b162f485ad0616141427f85b10b520dbc0dd81d7206e21f492386c5206e173476b45e983fa141427f81d703b616c42d481b3007627a40e78af5051e08d42f480e911b927a62d689e903b607748548d9493d307f41ec81d703b602ac0548af51ea6037c4f48213151a2a6c4ff9481152927a60ed85b10b5207742ea8cf12266311464d41fd8b5a27a40dd81fd13d203c428284ff03b616c42d49083078e303c69f90ed0469303e2d485ad061616c427f81fd0a0a420c1c481db225527a60fe81d703b616a40ee80f121e201d403993f311b62484195cf67194107f62d6850509fe075c2d885a906560dbc0dd9037248e23340fe432b8b5a03cc07580f10676083418583d90a0a13fc17c81db0b6216a4012859303660274897899500a605548228235047227a4607907d044a145c195903f1e3a2b245088ecd19b23ada822c50509fe16c42d685a9004a1f8c11388cd18c612a440090450a75242e03d890aa2ff38ec6ef93311d4145e648c81d0902b153c40a8904a2e714748654c73941a2c3c5608c7315a145c69c683e4a25b4e845e48ea2a21f037c46e50eb85ea268c00d811e93070be49db9007186623246ad401f85f21bd41b79007186230cc4c185350036007a73fcd73076e35aa609c1bb18262cfa73dc08f26e939c625c8f9d0e8a3e8c2a78e750ce219eca108ea294a3263c7388a511cfd39c69d08b7b221d1b16362838e83fb06ec113924503fa40da6a6c16108de1fcc3fb87b31eca0d5487580cf062202bc3a94c838662211a622cc45042a320a0f5ce711c3a353473d8ddb09aa481489681ea931b16cc012857f0b0226326c5c4591b1545be4ea89c104d626fa8a5d42b08a1446673d8e711a9a0c048a54ea9804a21d49fc4e998dde00941b588dc9b932a845458a9b203e27fa20ec2131cea2b24055809b1f02372420e8c08901b19140428b3f044e20344724e7d82c2446259fcb3f10890d9e28f83669ca70d346b042b7939e26b44ea82b7137d276609d90f0936f031c99b49b1936e27644d84a2194a2288271ece991ca638f475481f31cf945b603e8336a2734e247104983a76e356c80389829f4b164c9c493a122b52ad69508ab49d5f3e9415e4b3d967a2b32710c5931d3e377c2598e2118fa05e23f0c0250dd21f82756caf715fa282415b8abc9c431d0c38084f909aa387a6cbc07d02ad364e15b8a869aa33a247568d51227238826c5cd8b1b260d2c1a68eae9b27365c1a48d92a2b73a7c7428e1f293e36428acd1b119da4ee28a5ce7b1a9a39c470e913980665272899ca9f151a26ec9a78a96a26316cc1878901264944be012912e8bd300942f486bb236144be2f486bb22051b160a786c4a25736542a98dc8a24b3a148828dde9bc73a248828de2a21f376c8828e70a20740cc12f81fb04c600b40a78052a1ef075c94c50ed9b1a2bcc57b8acd141207d48348abc9ecf34fc6998c352082320466d808f08de3d9c875c0cf239202cc53d50e79242073a746c8db0159362e7468e89069e362a872cae7140e2b2ca998aee86cf12e41b38f9ca1c72334a1050d79ce20d2473e50d1835a12a2422c845044d42a619d90a9274204ec69b50c795962a3c1218aeca15337241f893a0927312e449c8178a1374f04a1c509796422b5c1218a9a95eb073c07b801d01be438411a4097938a2bdc57d8af502c2025a841d03710fa32e492385cd28553eae25c8faaa0ff48440bc4dc99b923a1283ec1b306c227a411c4fdf9ce24dac6ed424b803a3f7a07ec24b01fa3e7283dc9c315962b843888aeaa0ef06540e850119a764042837cceb24b5418e4bf9059831608e2828c03f10592ab65588b21047e2a6a11ecaad15a208f454a504b986208e2823c08f289141162548bc50a694106a4d89d2a05f137c4d1501fa1ee466280dc38f018e4382809c80f095140469c682ef200b139c11c4ff58b1e03240e84ff3831625a27f1d40706dd3f7e00d811f122508ee4bf823a9fbb08dc3864fdba7ca3fd49304fd3844239d27e8c91321c117162e2868d11313f362bb90a49f8b137c2874fc39742082262fcc5f1d090e1e29a833508020e1c0ab4b8b84da09e45c54beb8f860e225c9c7e3041612449a6429da6da0a745cf8bea96ef2ddc5c94b8184ce09d45c04a5194a22e4413c8a3a9f7f01ac7214c0d8aa606ea5cdc72b1ff524c61ba836f07f224c25c3d1bb1641298e5c38a63181a2e6a7decaef159609ac55d4a5184ea09cc5284fb795de09dc5034f2b99da11525aad1e527562d5209fc395027d2ef6207842517792986530836e9b2b)) (q (ReplayFast.packedGroup 6 0x284468f441d83ba009400f85030c8a13f437789110eae02ac07881db083a42a459e8c9a9223007c322850309fa0f843779483004a1d5c3fdc6450c7e00942d4836b235a20346e4441d803e191431f850309fa0f840ed86ef290600942d486cf06d6216c47f841c812f4e2469b8ade803f009404b801f03b603c448881cf0472187431087fb1861244604b91390372007c04b813b01e2164c48886e919b924462ff891112f34f3ca308a9e92233ad47478eb31c46354c6f38eb106920c04614455d95ee52ac579407581d203bc09b80c102ad007e04b801f00ea076c2b182f90dd24e246ad90070fc240440e7407580ea076c4bc801f004a157404b904b122115762ae855513d317a492a491180ea076c92a897880eb007c2b1807483bf33b48b3855313d101d604b801f0dd2401c1ef81df03b625e403a8a5108a6198c52b81cf046a08e448886c30376154c87e92630815295e04b87e1003d294689f869f0472198c3308c831a7d27a608e942b03f6327a0efc1db12f2007c03a809703be27a48b8925493d31584374900706ea4edc619844318e2006c665499f9d0a0edc74d48c9940a023c4e0432b8866284a00fc075012e0774012801f11920cac9c481db0aae157c2f48d3f186a410404792b88657232400f85a70a7a01d404b81dd004a076c2ab855f03ae17a4710925507be0caa464c565003d0dee4e989bd047e26ea00fc097003e23244cf401f86f6007c0ed807503ba267c1eb83df23d2495456f8b7b13862bb45778a0715c608d42ed808f044a36824cfc01f03b601d422c885512f72b3457b8afd14122bcc13b906486f7025c9c4801f03b601d41bd83d707be2b945768aef140e2b2c9898ae286f7362c62a401f83b625ec4cf809700ea007c0ee8c3106ea0dbc6ad8239081a0c441688d33208230d45e38e7d06f61fc43fe83250fba1e2c869895d15a9267e04b938912f70cec04b81db00ea164c4bd83df186208e492a915a92f725e404b81db00ea0774618837506de08e4206831124aa0c3c22a82d1064a0dee6999041186a2f1c73e87f10ffa1ee43c5837b12ba2b3a4bcc09700ea3882464c3d70dea260a2bdca5914ae2f4a03ac1b9012e25e446481dd0366076c04b8075010a30c42bd823902022f1c61a904102b22f94219812b1fee1fcc8cc91151a6523260ee81b3012e076c03a859311920a3467688db21e20cec88c93890b262dec6a883df14220ab24bcc6e900ea3372464cac92232435c73c457b812e4edc618826304722b245518bc7186a4e1c08192550af60f7c69940759192025c0dc81dd21e201cc03a8c3302ad23260ee844b007610340428097004a0cec1b493b7186230cc0d9823903b602744bc8101029e0374a07890d005a1f84029897b186a41045e3815902563fdc3f991991a660f5c1ef86f5119125ee04b8593271244641668ac907be3caa4bcc097186208e461993b7004a098c4bc81cf0fc226545648901270e0c3c92a49799866164c9c4911915924e9c37483d9226124ce36e90490dba18ca447c07b02ad20be05991a28eaf197434d46c59202055c18a80c30059186e480815700f600b22f4c97f04710dfe26f90b08657410469f8c351a66023c2158d4c859b2b2c5768aa715de281c4cf8ae285772b2c5bd8cbf20e9025e04b83df0b5a07740ed8bf5059a458c19582bb1eee42a45ea81cf043e08d454f8cf92592149c55042bb83ba16b404b83d707be0aec0ed82cd06562fd48b18593004e36346ef8ea1225a19c485d854f1f96206c8fa874b274625e2195c2cd0576025c2d8847903ba04ec4179202859b025c1ef8bf503b60aec2d88479081a16b40ee8593041a03c419581bb010a43c41bf807500e6236c2618225059a24846638c730bd242a415a92548bd334fc8bf437fa1e2310446d432b812e0f5c1ef8bf50b6211e481580eb01e208345a881db057616b42c981b3065610fc65c8feb0c3634fc11c8c8f12650cae2d885a92842115c620822706561f8c5e28fc88657075c11c888f0d7621f403f840a804f2e345d289ed175e2e9c0138b4c8577025c1ef81db22ba16b415d832b219a2fd4a1083d71f9647d41bf90c712a64cfc2f4437f97ea50845288ddf1d424d0473a897b04422a82195c2bb012e16c486683df17ea50840eb81db22ba0cec23c85ad0b2606cc054920315ea037c109917e8577025c86683df17ea50840eb85ad004a0aec0dd836f14c249140d59247044e24dc4ca80c702ad0aee106809707ae16c423c843d07be2fd4866942103ae076c8ae833b0b5a16a40128593010a06cc1b0809d044e265415d838900a602bc8bf90e512a60cac0fa8ac8865730d45e38277154a2b3c569837f14e90aee26f93bf05dd07f69d08ab4812f16b40ed809717ea0cac15d81fd07ca458c9c681cf274244b429382050d42084c2068c0887df1d5c2a741fd81e603ac2d6809707ca03c49c682bb0656076c2d885a9004a06ec1f78d3f1fd6215443e808308b207f429343ef8b5a025c1f2938d057613bc0ee90a915522bec4e2933915ed0aee195809717ea16b41ba836f07ca4e3415d916324fa075c01281bb10fa020c2938ed728560fbc3ad8454857716b404b83e5271a076c362925501e20cac1ba840d06de2d442d885a909de077401281bb10fa020c92380eb01e61f5c0fe83ef0a4e307c19c89011f92) (q (ReplayFast.packedGroup 6 0x55c65480f31d1a1eec06f91070ace06bc0da8d95181625648bc4d95a91a4b446ca41af8a1a410c47384df00a606ba3ddc291186a34fc48c8be502ae10c40808d3f1a664a7c82086e10f7537869d28fd31bbd377613493629bab15642b3906310c137267558e789b8f49f48c490270f7d35ee5188eee95eb2bd46bd4dc3818207824cec97f133a073411c4d938ace1564012897f2656218482c81e097432e8410147119d923b3c7618ec7076a0fa43884d8b85fe3c322c5d2e103a10b96172858b0711357e5648d5e9acb46c497b4d5f9bd235547678d5f1c4d2d1e5dc8afa96731d4c1c5858b05e913961c6929909c9289e59c8a27168d102660d81130811357e25e88e09ab3049c9264c0b81464d32031cc0b00c637ec2578df69a93220c1c74d37851a080a194c02d11060ca22ddc5bb0432323266ecde9024e3602646d22302ed26669378998942328445514c8784e6357a5f7c03100b1092e1258fee85f70bec6a44b8b9d763b0417e8d5894af295c69b4a6da48a3b9a03dc07b0197013c065447b9c5611ea51bc6ab213d288e0e98926930f321c551442b944610aa137cb8b14da09bc51b4985930e2614213843317dd2ece539841f1b2627f2525c9fd011e29e220fcc8d15ed105e20b8a47174a106c5d44417882e2ecc20f8a48882f105c2188a4a9773285c04789d293433f2c41689a101ed2d7666e8eba94cf04f46e2807e945b3c6c18749dd945a2ee223ecb5d13ba2d0c23e8b5a94af295c5338a60814f026c053802c9a371a2c34885f11a3532f63488bdd9e9e18025ebc26714052dfe5a28b7904da28fa272c38b0712031c2724409a056306c24c840893f30f341d6471197ae27e45cb871117b92dd65888b0b15a243fc5064a1f80fa32f245ac8b516fe287c5ba4d6385160a340f24a1f849a09c445a42d3941209e457e41e585a6287c25381e485a7129c1698a1e9abf09e456e4d518aee20125f8ca1b214919ae33586d70dc22fc22c8c59108cd220e06188829a9b3cfc77983011ae534de77690551c0d34be67c821299df410c67740c59ab60312051c6b501451f8e5d087e2991b32345094d1d971a09cc5234c8d939e2c7c5408ef916410506359814091ff441447f4c8b991a34721d4c3a91f0a322c95a4d1f8aee15d453d4d1b910e218266ecec51b4133662608fc4999704dc0ab4cb59de63834793936a8b23221c2c84c8389ba23c2639c4bd18e3488c7ce4c559e3e0c046b44c4d9dde3cc41db8f3e83271d640c9899c988b13545ff4c33901e40b2614c5d12361096e0ab825b1f85302e03184bd09663c125e2cded26d63aea5b5ca6314a6302a488cb6b12222f12609c5cb2055303e6ab8eb906023b4a605cdeb20aa3ae2604d1b9164d2e467a38b9097a72f4c219843115f92f4e50c842f14112f166e38dfa97233bdc1da8f0494cf10bc218841714cd2dfe5bf8b9096d738546e18df496b33d2c77e83b71e8505260a48ed4967b37ac8828eb895eb302c6af83b51ac92ad65b3841316c510465b1841116ad10ae5b28a25085610b45ab856b16cd103e207842516d529465288b59081e2d6a554c1d103c12a8e65a8b0a945b104c5d94a2b99da039c5514a239456108c2138425144615ac5164a2b945610cc2188b6d0ad62d6a551c25f04ba173c9534a619e5e3cec1db8eec922f28e40fd891694a737545294a579e3a39a477d4a518846105c5b449839306039a4c6cdc519f1260e6768fd492eb17344324927953a2a6c4dd8a6f123715dca71491187720ecc708490981ce4a2c7ea48ff9c82397c77081f31dd51b1e35d86c30d8e187a43ac52d124d20866268206901b46bc3ac8ff48ff73fd43ac8f748d9f246c90b466d90d612a22d5ccbd068913f60c48018894b07d498186bb04bd1076757854c855b123424b849919f229a20f5cd2f1ac60d3c694401f803e158c27e4097951627fc1348a8c803f0ab42d381db003e07ac1f083db07c6025c377948313061072156c1eb03b60ab404b801f0dde520c01284a50aca155c2af897507c60f8462488cd198e107411e82b5167a2f3227ec1eb03b60ab404b801f0dde520c1ed83e313062fa2252c1eb27f2007a1b5c5550b550ab6252802501e207ac0ed801f0dde2084564836b0a7a15942ab855f12ea0f8c1f085d508b23ab448482ad056a3ae4217857d1431129600f802506d607ac2ab83e101e2159443a86ef0abe18547e48c6b104211641f181db012e520c4bd841d270e52c473b436b803e3aa40f5c5ad03d50ab60ee8a0d13922c2c5889121158107ae00f86450dde07ac360869b03d60ab400f81d707c20f6c0ed850909fa025ca41841d06d6491c0dd436b8b520dbc1e3909b07122f3a0f5c2ad003e18fc01285a906d619141f083db03b6140c27e80970dde520c25286cf0b52009460981eb047910765f480f105750ab600f863f004a16a41b5864507c20f6c0ed85090a0613f404b86ef290620346738be9047a07ac66382b5235a2a4405587fa83d716a401286cf11fe216c1098aa115122a6c54b8a8b153210943364097812e07ac89c40978372025a0fec85b081507ae2d6809783d6025c7d241eb803e025c1ed83e103b618fc28484fd004a06ec2d4836b10fa0dbc84d81fc812f007c31381db07c60f8420e81eb055a02ac09d8096855b1bbc0d9898d055a0aec5648ced08aa) (ReplayFast.packedGroup 6 0x176c9a748699a6e24d2202c907080919b6294866c8b8703c422c4591802200746ca458d8a52164223dc45b08be11845ec432b930e0cac591442990ce18542c64403860e0e2a16cc2d9167907f6610921f03f90ea61478d63039e326a15bc1611b5507ce074847c835f06bc5b28b6d085e2d6a0d7c1af16ae10945af41af884610a45b3407597222d6200cc1af0ad215942b5833b03e608340dc81b50a7a00941f183df003230842fd921f24be234481180f301d603c41d48fe50da21ad419482b71ce6100c1b1835b128201d2201c33b0a7a0be4187888705a20d7c7ed8f1d130e2c021d4cc0107c617ec81183df05f2078437c81bd18c607345648c291aaa37a46ce8e3f1c4e0c1c23d41af945a441c1ec83e303e606e40da8025035e131c5fb86970ab21a2c14f869110d217c407881e1133a3fd42c483a91dfe100c1a28d3f172501d6508807483e707cc1f1896907c607cc2b281b900310b666f58e59042239e20f9c2d9098e06d41f192010c0217fc2e385c30b92158c14f8691046e07840e78291119a163c6458e5503e50b6616c8a2d8b5a075c8838a2c945f01f47374a2d861e288e94c801e85b30f8c16c499f95162a841358a8c92eb1a5c51749698ad617fa4a5c4b3182e13ea124c7710491249e5fb94370c8618f4294440f956a103c5b6841916d124367868d6d1c0e510479b48ff8ab21a5478c48879a2a23fc61445238cf6148a434c16f1a3521962a99158818f031c8b5466b88d619aa42ec28b19c11d760b9894a8d5305a443441658d5205920a9c28f02a51c460128ce68bd705cc4b445a380762432291c4b50bd50996291826489130a1c2444579804a2172204c6e718950dae08e8c9e84170a341b54075947a3b2200cc075035e0d6c16280250ab615ac186830706c613241ec83df0a7a15e40e986f90032102411383ad1766082c2d14409883e10ac0c54019a35e0f6401280f1232200647ab813d0812014c0c48113039e1c422bccc0103c23f9435886b5071215e44d08227075a100c2d1ca11031515e6078841f124d082e2d18b3f0805062e74e8d6d1e763cdc7868db91c0e00bc31884bd0eb901d603a83d907be06bc19d80250ad6156c2b481b51fca1b4435886b503160834078822701d603cc1d683290416364c2f4857911ce0c2c88188448af30be44cf912484170f6411383ad01e603ac078820d035e15a42ad856b07be0cec17c853d004a0d7c22a8d9319da102c2f4820b029e046c473805305a20adc7399125146215e47ed86311609062e1ef853d083e288a03ac3df035e0cec17c80250ad6078437c855b0ad206d41488075145a062c11380f31232055c5d98ca910ca245c5648dd490cb0a440e6888712e9062e0d783df05f200940f0856b0df2156c2b4833b10ca062c2f481cf083e44920c5c291039a17340c54865842629a421581cf1bc5062e01288650316073c5b54a2d804a04f407780e9021e044c6e3945a80eb06bc2b4855b07be0be4012807508aa4a2c516820d044e364c6af4a2d83ca06bc1af83d9004a28b42f481cf1ce9375620f8c28956b2ad45b24dc9963a10545904bb3976617a26e3c58f065336541944409881212448154d97a4fa084a6c9d009061e13ac6c98758945b402451647118e223a8c74e8e9b076a3b426cac2e71a91364e0fc886494633bcc8828e0c933f267c78e91051dde28c44c24d599aee355a0f9ce3b1d2a39d474d81f31ca1350e0348fbe933f37c47048e0d0c62267a49fc035127d30a675b91051bd1302e428813c976707347f9420381be080a5d1ce5b1d1d080e93e8c2904052e4e73a8d911d2a3a746ac8e9a96873ed47fa40e3840e0814071902694a31bac21f940a90eb21d46cb945c882329442088b64966b23d467c41af85b203c40d74a579eae2e8c09e499f9b0238147228037201d25661db938e8d47350c4cf8ea28af33bbc7048c4d20a90b661ef82d888fb05fc00086a285b3107c29e8a23037206bc20f910705b213f409e811310ea15e423e44fd83c201d6148807485b306e40da81af05b21efc0128959131a3d5c0f081cf09fa446a4acc0e901de04dc0f080c121cd24266f3936b1d1d1b1e5af8b4304d62cd216cc1af05b2159c0da910701de03a4148802500ea028c00c891500a2410c187465f8d661b1a20fcde1274a087410f8de885b30a7c0f041af8a7a06bc0e983df083e197c4ac81b508b224245118ced05b20d561aa8dc892b3441c32f87bf044e037c1ec8f8507be116410681b5035e074c17c853d083e261c4848ced14ad242620f82b71ce6246c5d9465f853e06ba1aacf3b043a3b220d7c3df035e1efc1ec902b08b2441c5ba8bd314c106be0f0856712b200942ac828f035e0f7c53485e91baa037c484818b0cbe080407b8013133a072c34a8157023e250418883551bc23e5a1aac53d1b1a425c66d8c8108de1fcc3d9835511922ee49b18243012d25665c9895903c12e4e0d781cf07be1efc5b5d27d04263e5a4acc1af07be3f2c0da87bb042646b406f927d20e2371c6b28499029e028c83b47bb839e3e5a0d7c1e107be089c88381af03f207d46c9845905f20f648158b6b15922f4c0a441af87be089c3dd829101be083488382f901e624641ec81571d1a32a40d78b6f0f7e1be422c8b930c4a119c9459033093631ac2bc8f1c835f0f7c11382911232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75480680d521aa02e405d818b132a00fc1618f6f16da08d43dd85ff16ce32f4364406183b2009405e83d907c60f7c17c81dd019a077c16c80a50132027c06980bf188611a40ea81b9041a265402080c71b2a0b9c02486c30d6a018418782b119de0e1c44684c301ca28f2069c2d9004a026405e80d3132a02ec0ab810103720754020820d014a02140ef81d907c60f7c17c81dd019a0b3451e83fd023a31ac8018bd887fb2524564938b0d4232047d085f9244230d4677823481a70b6404f80d285b3077c0ec8025017a0f641f183df05f2077480680d521aa02e405d8995130e40ac1fe833b28b60dd4856888d0bfe079467c821308560b621fec3fd055e0d146358d8d1d39077e01280bd07be1664052809f08a6077c93783fb018e046a141d0391be1034e069882c83bf02f41ec83df08f600942cc8099014a114c042840d03b20f8c17c81dd019a2524205820d132a077c02080bb02ae07540d981b902020fec63a8a3d12d2336c2368fa1214e3f9c5f887f9140a283c50b8a031436151c6d982830c1620141288dd0881702f42cc83df014a114c22c8663013e07641ec83e303ba480c4168fcb1ed2045c20589b728a252822ccc0bd07be403406a90d5017602e4012899507b207741f18987205626640ea840d03b226dc27794511fa2530c462853d0ad215ac0da85990bd2115467691ac918b0dbc5bb8311118a107c49149b7804a0be4187930920e6123424b88df0bd2073c351499988a60ff415749878932239c984496994122bdc6408fa092932e7c59286e11641251e61a8fa11a65062e05e8307061a0f641ef80d501724214848848f09220cd481582af08a631ac0c546c983760dc4818888d24890ff650f8c0c818b372450b40bd817a031416481dd198e0a34148828b19420ff41f08a3087fb0a3c1458b0924aa0ad469f4297998e00040668c5b097e1b2460240c583aa0312072ca631712296453040c583b203141f083db017a07740668949130e0a5c04280992212034c0dc80251886055c1068995020201044a382a30c8a039480583fd08b22ecc51649479ab637e44b58ceb17420ad4516429783ba02f406283e1130e25241ed90d5201a26644b482c9056a30046ad8eed0c8a18fc3238b6b08a611644788876818b0754062829703b202f4884809903ba144c06680d3037206cc6fc8025188611a40ab820d132a01041668947094a047c7268ac9270e28f24a3cbe524aa34fc95782b518763572166cbdd1d4103161f28297013202f40ee81d9004a034c0d98947188604044ca80c5136e0bb46258c8908024c8a062c2cd221202142898c17149a404425280c4949b495469f8c35253e34cc6008b690dc63e8214bc1dd0a2602f406a900d03b2293401280b901760b241eb899514d22fa46ad8bed175e2e345d38b4d1f120a5a64dcbe917db4e8450f92d0949b03548068a4c9613144c147828b277a2f9465340bd814a07547fe80bc918b110c85642178d7a1a6a05ec0a501aa02ec05c90d5201a02f41f083db03b2077446282a30c8a18fc7e88239004a265493e8216918b02940ec80bd07b60f8480690d514d2035405c80bb03ba23144c0c025132923164628d5b140e2b2c54782731805231601f8b81118a1d74a41821692d32c2c57f8ad114fa2c245718cdb0dca4bf2166c51312d102f60ee851303b2029419d80cd201a435406a80b9017629341eb90cd14d202f46ad8025132a17fc5f4898f1aa63acc7478e9309624e4205ec1dd0a2600fca03875d091a125405e8995046a073c4c082cc95f34b4c2ed8aa0949b02ec05c81dd0a26076401283e5132a2be45268be9839e431c5c8d0111ab52be605d80b903ba144c01f875d1f3e073c4b4cbed12d23a7a518c98712920ad45858ad1141a37745604a2d9cee37024c3cae915be2b2c5038a7715d6300c66d82730aee3f346ff8b7b151e14f4277896a91ff1a5c47f4949979a2bdc5048af914f22b344bd939919b609cc7e68665152214f44b242179462261c5f4823d042e25245164b699cca2da2526c3e50a26305c5f692c712d20f341798e8b11be29324a4ccdb17224d8c370894887fb258c35083fd08a52d3668e8b4c991701ac9f5496992d23992461c8c3140d26de4db941f0321321699f8dd28a1f127424a850e989751947cf4c1796162b8c57f8b0f141a2c340ae95009803108c6424bf7a19205da5f3cf371ada3c346bb8e0697bb377c6a784b918752f66a6f8f1c82a31a4c346815097672bd461d8910974337c46ae86c91c512e760b7805100592e4e75f8ed31ab237aa5c8cb1f15b2419450a4b879e2235c47058d771e792e06265940696ef43a42294b5796ae081a5b6c18f017a125c38a48c5807e501c3ae848d20da23125b5d31525fd1eee11382130f75293675983b71d4d237e24688de947728ec52645d38ba63e7a51dd36314752da689a8ace96cf132c2ff869317b9290e5ce8a4296bf128411c4b5b84ae2e824cecf8d13392d666cb898696af4bc44344b3d87f6341a55acceb03a23fd498e4a3194622fb2534d0d51ffa2662257c4b3095e12b470d4a3d9bd235549c28ecc947313d49ed4a31945a052c6984a2d95022c4c55892cd1601267651c84a8930f2f9c547496982962e1a4a0c6c10d3519ce2ca8672926b2c7c57b85491645241e546905b153523465c08b76910f) (ReplayFast.packedGroup 6 0xad405089bb02c2108c23787f50fb20be416483db152e003c87c8a89290633ac76c400f952a039c54f839307b62a5c1ca8a9907320be41648aa10dae2a4415a80a113760584211846f0fe61ecc3fa87a70ff211ac22d88bf11760b5c16a83c50272022402b808d0df6003c18288090e7a13dc3278571198a201202bc0a113762a440448a9507260f6c54b839515320e6455086d7056a11ac45f88bb00ae003c39e8543056e0c44a3a90fd014904e65508a91152a0ad41ab83530a920c4454e90fd03b60292073ca91152a0ad405089bb02c2108c23787f50faa1e9c23582f90c4e039c1818a1f05a204e457c904d0776181c1c982ca82730be431381390a25039e54a8a91014226ec0b0842308de1fc43ee93cd0dba175457c86e901ce149c54592db20ce2a62073c6dd0c6213bc5488a95056a108c17c82c901ce3a2236eca91014226ec0b08423152a0ad436e87d281cf2a4454a82b505f20b2405089bb0846058423787f50faa1fc43ee80e708d6287c9e685d50c622be42238a99072a2a5c5168cc71d02332ca1f801e945b0b441e986bb2079287e3138a91152a0ad405089bb15360584211846f0fe21f743fa87d50f4e0be450f830305a2039c1f282cb1912181c94e8a55039e0a7c57c40e7952a0e4c1dd8af9088e2a6407392db234a2a2a50fca9108460be454a82b505923bf2211c4231529286e01285f51a69283e84487490e421d047c180350a3a01ac19090cb012a0f9c62b49b7897216024ccc0a11d19264e2658cf68aff15fc2894987897a00c410f8f9c92f716b466c48ed8966481417f88ec92d312cc927494f808e0b9a38fc0691ed61c7c7d19207012a09c4a214949929209e413b8a8c929327fc13a8a0492831df413f468388ce11348b28682926b4b2c64c487ba71a4a649ab4687a16a4072257c01f03c102ee31a80ba81db162498f40bb8176132c05f9085007e02ac22793531ef244fc7ab80ed234a0dc40dd9245038a0c1c1c784ed206250b481b40ed8b92089459a40bb8d424fb4848848f007e1a1c0dd80b9017e243c25781550c0a469406f80bb01d912be3508ccb1eb625021c8c4af09723cf2063c56b21bd02fe06381b9072221ec32280f1017d248e0d98aa890f7031c343c13b0d4107a63599506818f028406384c109861a840dd848f072207a466580ed838e248a063c391018e02840dd8687053e07840e381a7126a143405f80f501da21ea49ac29f03c206ec0e381e919961a82491c605192e0782063c391018d212605080188d0f0e4434380c78ad6028400c88d519b207a406387bb81de1eea343c29f01420e440f481bb004a07840d481c5038e07240d386150d0e137c029875a818f006406347578d261a342fa880f0a191c46012884912c91b36349868d119a404a31ac56b220d141636f863487231ba42b18025072204e4400869f0a0a13fc848813703ae1d5c2c2c28f199e007a1c8c5630dd20094055844f27da4d4c7ab913f0d3e130c366865d0376137c0eb9245072216122c0c04505cd04e62b186e9004a1c4409c90850b021a7a388c5630d4233945a5813b0d8219840dd8605199504e6227921b0ac61c442fa81388e23130c2bf45858ac61a8489f83a90d9a1614055922103763b5c1b84585804a1ba42b1869f10021a84a1180250dd2158c34f88010d42160626188430aff414c00f41398dd23f840ed802521761c4436593530b0a0ea405c85830afe16049c98867027206ec0cc8feb1b1a2bc209cc1390eaf340c00f4711921e1ba47f090bb0e22140c28284c319ca2d2c35d86c10eae443c11b47578922007c3ac903505951c464878923126a1ba4012890f12461d5c3889164926b1ba4012875710ce33c4919801e9247138400f490f8dd216ca462c4b920fd223e55a8f7490a3220c0ab47bb804a295a3b7c035245e44da364c4bd043e31c231cc6971939169637484c30d1615542d2894f202517a67e391d5232d166608290a086270c4c39287b92165151e18990b289771e2c25d450f8a1e1b8495e450f963e1b6c590447f8a3e068a23dc03717c244a2236cb231586284c215cc6f12b9102e25e8c8c88073bc477083431dd90ff61a494dc87531ad466f432b86562a8a1c3c87507110b9e01890ae85b303bc0748171005a214444742cd921e1b3a03acaf5132601d2095c159011e04aa158cad924862c7a157c0451b990a5e356929c842f290452141df89c63fc20c5cd731e7e0bfc78940e5890e11fc2a840d589aa061a069c645017d031e2898ee30a1e13049708f170c2a23c205fc8e722c502964cf81af120d028603080a1014902f68d2914a81771dbc66540b98d6a085a052c06101aa02e405d8db4814712e486493a2813f1994375869a813321ac17a4061817a0f8c030828b0d721b047fe80a503720a5c84290910d36124462083a880c302f41ec83df019a0764030830d060e026404280a5210a027c05f840324de0e3c1588c4302020fec051888d041a25ec5168ac918022e4a04fc0610132029405e908523f60c1c18683df013e1a840ee80cd083e2e1c5f38c811269027e04c80a500c2027c3cd848f185e02f401283d9092240ac84291fb010a0c1c0ec83e307be10342298459055e047408d887702024c8436881d502fe31d42368fa10fe227f431c8a0a813302f403081d9004a0f641f183df03ba)) (q (ReplayFast.packedGroup 6 0x119e00084668c6f1bd431b4193a4da064a0abc00102ad18a600086e90cc6203a2e8cbf52841157e1128f6e85af11541b08e8282532ba45778aeb0ba218e44e1816102522aec2af8667203104a63428ae90c72270c0b085d115de19ac094808505ae1ef457142d795da2ba43f88fff0ff2194c4e1816115d6116c16b86291a4e16548f3860b0c1a2b94553938d02fe074c26b8a768c531034209914915cd0b5e3298aeb0c520b5c0e98a768d0b18e44e185d115da2bac5778ae90cd6116c4618cbf23321fc43f9882b0cce2aec142865304e2478434286290ce5199e46b88d303a6184453b463983b217465778acb15d243fc46185d11f8203c486345d195de157e2128ae282532bbc0948acb04d6300a094cae915de157c4618aeb03a629dc094876915ce104c8f885d082532bac5748f890a9204a42e8c1d91385157e216815d23323fe4a3c40e381c6415a2abc0130f550e1e11c8d3e86633a7479d890d0c623cda086c00101d203bc09b8850801f00040dc800f22d216bc2d3911507c218e40ee80190abe159416381d70b5a158c2ab8a230002356c1c3833115de2b8c57685db1969003e0da856303ba00642af85570aca043400085af0b4e170c074845119da23742e889a90426003a2e8c001004a1854456885b0cce51ac2e8800e821b06e4086813c8747077400c855f0aca0b1a086c00103ba00642af8565058e158c2ab81db021a044c0888f5d026a169c2d7834501e21b1c93188f707463b22534ce651595298e00085a91d310a5e9b884f5052d295e2598c4494ab17c42fc84a8929b00044a649b7870a0dba453c0010d661aec3618263221d085617c88a682fb08540be433d87fa3c8419e8f388747395c7638eb71bd20e8c761498d931a3dba493c583235e406a378cc9924191b760478a068d97073487043af8de211e2182c03f00760dd216bc2891aa10b561de8ec885234504187428f80021a5c4934155a80e12448fc4001851e0c1416a800119aa0552147c03f02a9000616b8000851b12e41734001980a3ff400c8d0f05f200044db8c5a85170d641d741b7896245da0aac1551a1205546028cc7036e316c36e800082ab316c16b8cc7051a1b2c0aa828f05220a2c18285ad037649147f5836f0ea6328469f936b07b62f3a526c5c723f1291e7f58bc9267a009a520c3cd1481290e1fa8cb8921f02e44874a419e8a008ca024a3d9da63d2c33d8f48946330245774a2f9a3e4292516c5770385088e8c08222943f4e645e6452989521974294869e90af207442b49fb86763c3c4bfc30705910ebe1d7879b002600547c946b9808e476a2c2c07d11060cd2299c5331e3e0cfc77786b9067600f46848584849308a412446b99e3e0d0c79b45a385f24422299c6b91b7505c616b85a2826712e4099408d8a660232076c17101d9250e25b950a8b3312c4996441b88361662447c0c9111d1b060788b3484b71b0412d47d38ad61f4a48bc04d28e123460129102853b422c14e461b82e6245a0c9c16f032517461068d2e883b12dc20e45bb82e2186a08ac28d0229018603090f0893b12f42dd425b8ba2096a156c49d05591b1e46886c68ed311143b446d388924eea193c32712851abe14386d30c1a1aba4bbc0251815257e19d8b2e929300fc7b44337866e28bc19849238db61b545e148af9c1233046fe486992ee30a2432c94915ba2a841398a188fa7212456f44298dce10a478a47b383b607644f6853d175a1ecc0dc840d0dee2eac3e98a47053e45245d8841317511f4e37b8bab084e2e923d9c6f717561b840b090190fee208c8f581d316591e9e10d91048e7b1cf470484b11be11cf625984bf1ddd15ee2bd8a5288430f6c6754133868e01ac9d181330a3a0d1c3b7842101451b7618085808d730d1c78f450b89824c5c2858c8316dd195e0bf8001246201344af45e386d216ce16b803b0b0b04ec4cc45439a5635741a08d6888473e7c2f5938c877733ac7fa93cb15690e661808d6a872f0e5c5d18eb0872f0e5c75283b71d110e5e72d83b51d0d08ee821945104750d5e0709202860b0a4414582b68607421c00f42d781420b54000817f0d96055435c828b124606e42d942d58d821ae4148828b210e161415bc0a103c109760d98dc503a606c2105cd4928b507b636a86e304f504e632b81ed22f503ee01b8bde81cf27ec82d89e6801f003c54740bd8222080c12e402982220a3401283e107b600a407480f101de055c060888301f602f443283ad21fa1144373914301ce0b64026948316ad03ee01483e3004a03a4088828d02ae03bc44180c1059203c46e2847d2906007c09c80fb0d7a4bc493e826082731ac40d9826281f721a40d9951880530f6c1f18111051a009407480f101de055c06088832322111409d80fb20620b64485804d035a520c0da80291fc62e042488b5881f7464422780ef02220a340ab80e9018203c48d895190d62080ca418d0328d641e2073c6ef051a082c672868d0bda17cc31e8d20814b078c836408d83924dca044ce751d9618c47674057991e25fa007ca9105f2003c54d90bb15422a5415a83e10bfe37cc1648ef2801f2a4405089bb02c2108c23787f50faa2a540738a9f00ae0e4c1ed8a97072a0e5c54c88af1542003c15a85e30781015e5488a95056a02844dd8161084611bc07d87f4801f039c54f8a91152a) (q (ReplayFast.packedGroup 6 0x1c0838a4d1a01041e083821118ca1f3418d40d781ae001c01e82c1860e444a15fc07119c505f62588033057e47cc3cc4173804a1e32070c03102f101c6603807119920b743d2871b05fa0b6a038c071000e132c67b80d680e30be406b803d000e132c603807123f63dcc7a8879f1a220cec0708cf2820f035c0038c911a0a089497c40fb85b23f2a06dc2250b92263206bc31d184e001c07d82c11a22036c08380d7192205cc74b85c9044a186425a839d1a16190429a8641113217143338866820f0b046888c27063a0d349b58c5c81b7309c18e82c11a220d3400380d7192217241128c5d22c6342c25a936a81af309c1608d1101f6001c08380d701b63404a44839c820f309c1608d1101f6001c659831d096e31740be8741073a1f140838c691a01041e22e845f020d0b061e882c11a010f4607d8025000e1a5c26385c723de10dc90f83f707a2342a160c0fb1966001c6288c91063a117422f80db0b820e943e7874b1946545c62e40fb99661104682831d056603ec613845d08b6049c1608438888332cc6828c27024e0c741d98d01000e171c8fc8ce3056603ec2208c5d063a309c230845f097e225c23d878f00124fd221bc31d0962001c613843719e6128c25ac301180d10de1af852d2522008ca44431d800e0c7417c8b8119910e76679839d18b90f463c68638879302641e884668743199c288439d88c2324c3d8874b27450d3e7ca9226863b309c003831d19920c1c5c0431d99c6332400390850676301c03887a10f3e1fac3d685cb063a344467983591a0a32cc22e845b024e19fc21d431b8b82036ca8a40e18f5a0c6a038c46108be4fba003c00700e234646888c2701c200ec09d80a11332301c225833b19463174679831b1f36261a145c03d06ca04ec4cc40e19a3201c46888d050516038466483490f920b063f5879505823172070cd05051601c46888d190cf2001c61390871a160d3c0708d00869f117c21b83a106761f1c164879d180e0c1c8fe8ce2851701c46888d190cf2001c61383b50772340466480e198ba301c07090910592124410cc3d920550386018833b06ba33cc28e84ec800f01c468c8d1101c2341462e8679079233240038d010432338c0aac30702a9086633c83c9199211848438d0b126a301a070cd1900e234440038d0118ba0a2c664834d01c20d3c679873b1e8a32441e6821919c61104882434f896a1184366839c8517001c680828b19e6118464987b10e961c8c1a380071a0200d4844871d244d001e3638cc9000e33cc1a787a31a090d3e1a784368f470d643d1400788c2324c3d7800707421b3462e47a3a43a342c1648c0718ba0be418392050f46338a363c0370d8d1c76106812112911b3664987b10e9612d484c46c7869a20c22e5c33b06b60c7467944db8b96268481a83cf07ee119a220c2fd180d0f2622e845b07920d2c1dc87e8873b0d0418e87a921dd03ee6138d0506963322038c1b9184e32cc68c80a103720e7407d801921be317419187490f2e1d043e284bd036a332403890ef0742117463f8d0119e628ac1fa873b1706093c64840719f061bf41db8c7f1a0201c46798a4119c60b7460340fb836a00640dc8d1921be309c63f8c5d196634146648069097a03ea1cec33b036a309c63f8c5d196600d419187410e923e0c390831d198633cc1af8d0481f70d2c1dc812701f50b76230845f008e0bf416e41f1845608440f8425b8d76096c11b416596a22fd401294210986458c26d86cc80df15dc059853f0a8a116c8f8887f211a00bc3f88fff0eea4074516839d241201148f3871d00de05920a1c4c30c8a14320a0c8ff0bea05040a142d987be0f8485d93c301e20b242ff82d9026e04d408881130dee2d2c59642d9a7860f7c16480ef01d203c41eb83e121760284012815711062cd4220813b0dee2be45ab8a470eb60b6403e91b10d8e3fac5aa8b591ab52d562ff898f16aa2d72363c5ff1792009c3638b8a948f2be42ff801b115a0ccc523801f16b6142c64d4b57966a04ec07480ef014200940ab888327860f7c16490bb07c20f5c07886f708824ee45ab8b5b17da2d645f44b5b8bfe2f240138d4d16b316b42854b578bfe02845234b4b90aa21d41a24b35814203a4077815701821d4488a81e0965b1b1c5e48ece961303040ab4af990d60bc24a2c30b061a249c00f43a7805a0e9c4a244ed897243240bc4001a27e13b40004ae789722b9a578c2f90a252b9e25a8de6956b0f5c1dd452982f600c49254001800214a2285c0010a152666000899892170004485468380021a0a366c0010d99169600085a48eaf00043ab4099800202622c6c0010b190b6600082d8955300045ad4aa3800241424d4c001188519b6000866c934b00046814875800221d24d1c0011865092e000824a9343000460949138002332a486c00113411f8e00087e29203000487148f7800243aa2ddc0010b751b1600086c491e300044d248e5800240ba46ec0011f0114d600085348c3f000430f48db8002318a466c0011345063e000818e915b0004489431580020c52435c0011201216e000886a90a30004456444d80021132416c00111e1203e00088e48f7b000446e47ab8002236a2e5c0010b951ade00088cc8d0b0004416466b80024442333c001101d173600085cc8c77000435b4639800218ea234c00108d1) (ReplayFast.packedGroup 6 0x1e640ed8b2481b32bec06780c500de03644e981dd03b21e8206cca85018a2ca4037882f142d033e062806f03a6075c3d040c580de285c23580cf0a1e036405089d3021645349458101163a031492987f31fee09d40958afa84eb11ac06780d900de042c94580c5034a285c287914d020215ac6278fa08217042c06782b6821702844e980d90cca033c592806f142e23f447c81d3150a226c3088afb211a10349a440d980de285c5878427158e033c59280a113a642343fe878b053e2b6c13490b8819f076c56d806f142e2c3c213906b0fee3d940ed8adb03ba274c037846b03ae2a141938b4721b901be09088fd11f2033c59486d708ca2c9413a81d903a6274c5428161051202cc2bb886f15f61da458e8413239647c443f8cff29ee1fc4308802f095a01bc7ff87dd158e4074516810b25b601a438f8045063a03643814275819e2ca456d80f1153e09d482d8425161d11960678b290ac22bec0ed8adb2ac22292067c0a113a61ba454280b30f461fdc3878f65163a033c04284648f474f8c23a87a316491c3e05089d30dd22a1447e88f90f5a2b6c0ed86ed164a44f43088afb0e1e2b1a3d6c6e901420a4c9b181e1001e1eb2374c1d3233e2b6c56386e926c5158623581db15b615940558b0f0ac21034212837501762ca22b0c7b10ac21ebc59447b1864e1e8a31bc63716411ebe3d7915d0c6d1ebe5878b21084a416a2b0c327165209d413b8a9f01e2285a193cb210dca07744e981610ac21ebc84787f10fee3ffc7b28327160a472404287b1142e09cc1348a9f158e199429385f918f606ec41f8199117a2a123d8c5610f5b095456386e981e2099c54f43278ac21ba480387ad0ac21ba4803858311f609a456386650a4e199c19380708f5f416c59047ad817e285a3d4c1050dca07744e9827705511e9659087a500422ca23d2c5610886198c6864637942e2c3c31b90cd163a2ca41eb8b1721461f9c3c5895d0f47076c56d47a19652285c3d087a315da02845928adb04ee274c4ae90f519f61e245828afb0efe499458e90d322a207823d1c3df0f432ca456d8a1721fe2c82310c0a113a50996995930322aa18841324255a34a077412a8ce480ef008c03b89148f3f12f425c8f408f3b38a49aa8ed88e1317fc38447998c22423230ec2350c3a33e23cac1bb095e41723b9c8750ecb32e40dd473b88660aa22bec57d14d6294a39cc855242a0d1238ec6b718911c6e08182a88e174cac4304423a58641ba175d01119d60bac2114709931e3c92366cc971d2e40a2363d30d12191b0627f8cfc8d4716a403845c58b8a31f469c802f1afd1746441802d0ba21d4a0dbc4d3036d18a68ee85d18102055a2e7c17d0fe11646081918a8abb134c7d340db8952036a05bca8f15962a9c05b8aba892b191485885d11c2e18a428943cd89be0f3418591f705de00747c284910b9e2fd4a0d880e88231914186921b2162137c26e8c21219a0b2a015c03900550e8605081b9053e00641d087d30d2e47fc9688411083e1a8c5a083f528ad10462b5869714a221d21d0c6950d1e0be424a841109820e82208c2f90821125617c841105f24b84347880e882347fc9c444058c224f8a10cc6b30d761b0c8d887bc84070b9c25e8ae71d6905c60b881ba823735b46c58f368137253c7064073823600f47b980f1013601cc884921312fe046c0d98219042604d410188a703e608e210cc33107be104208dc03d1331026e039910901360f7c229409ba21201cc1ef80bb08a101ce04d813b01363e6424a803d014248c4056811b00e6055a04dc03d1332424424a84912212026c10c8404885f1574a568b23085e2c2a202c113250a101435e85910eb51abe73c8d571daa476c6f54691a35e29b2341c0311ae119ce766866d8cf23b22320c1a903c118e61ed8f848c270dbc7f58a088c0312e43b745eb8eca0b722e5c7731931038625c80e08b37137c2cd45c5806e00cc01c8d248b833ce433d8f3a8b1b138426085ea8b131a3434984668abf210c4074555875a4e347e3451582c25352130c6b104c112d63d584af803206ea254d085007e17242af8225089e522a0a8c1511829128e98388a288f7062477a4461a1ee007a22fc3491c0d11767668de91b3a283c761440388f20f9219ec33d0805116e0e98a6e88832a7453789ff113610e605089ba886f08e459f4097812e0ea4502826d15710ea61398bd684ab48848a18255099612342e480df053e1b040778737038e12ba12ac0010b9203c430040018be60004345802504aa155430a885084ab0004012868b0be617d437386830002009434586970bda17cc37386c3002e200c336858d03721eea076c0250e11005e0de80170b110006014863d000206ec05d92210dce3f842f685f30bea242c07684670d1a198412a909306e6013e72a8a90800300942f685f30dce04ec09a83a9017e026c0f981570eb6013c00043f78d161a442d289a2800f001c35743d1800e19ca1d9c0070a290e760038f8686ff001c8f3431d800e1c2a18dc0070e710b76003884e85b7001c40342bf800e20120bec0070ffd041e3ae823681ff03bc4a640d7800e03fc14387f50fe21f6438592510c2501c626186b70951001e03882bf06160dfc003407180e2338c6038c5d1a16035c6648301020e0b6c68083b302f90b6e5268006820f035c6648c5d1946)))) (q (q (ReplayFast.packedGroup 6 0x50a0c5c4df20b905c62d886e70dda028409ec4e103c207143ca413787b20eb207bc0df009e03da09ac4351121044e34d83a10d39044670380931dd9043652c857d0af503fe027833b01fe2f4c5068435162103fe07f810d0862042c585410f80321a82086c0ff1426042e206941c81ff0cec64040ef978e280413b8aa481d31e3440740bd834e12d2053c1eb014d02ee3398ece814f34b47298d7880ff2d4482989e880f70d0c9f5404f85b2028407880bd009e51d40ed807b00320a7c0e985ff07ca21ec8d685ff0a2625e4085407b80f6009407480ef00fe220c060814f009e51d405e80f105b204ec05380ab10d603fc05f80bb021a356c18783b0821b1bb47f040ff8bfe25e42178f3a80f7028401280e901de01fc44180c1009e076ca3a80bd01e23d5c0dd860500f64914247945101fe436c222879b12da0c3c6ad870881ff03c405e807f009e06ec302849f19f2028401280e928ea459407780c1110601ec07f9035053e3f9411a82130d662a2454c8aa115162a541e9865b152d01fe02781d301e205c40ab8113021e04dc05e80f1009e03fc5af918928ea0b6403f912722ca1ca4109840f12f22a247588e6d045638da07fc04f017a03a407881f30376074c07f890b036103fe24b81910942519a027c0bd01de03c416c80a1022204340f9804f05f2006407f81c503c2299c09e8977091e127c29b8113008233e491a8d0d0426103c4cf86ae81ff0284027801901e203bc07480bd021a04d40b8404f809e003c07f4135829e030439b82ad031d03fe027810d03e6044405e80f105b2075c07f8a67092e127c0c88cf9290903fe0f981ba809f043407480ef01e202846e1804f03c207140b8404f856e03bc9e9810d01fe07cc08880bd01d203c409e8977021e044c0c481cd2312082c5a5804e821b062c0868111017a03bc07880a1040604d49e98219231206e409e8f57021e044c0f081d11fea49fc1a2836d009d04d607480ef01e2028409a81e08407043400782030375062e08680a1031612bc101c0ab00e6007a0c5c0a103c2028400c810d01d203bc0788135818205c2086c0e901de062c5848113021a04d408882d9036a02f407882551702080c1ba87728407211c1b9820284ab04340c582d901de03a40888b09026a044c0da81a9017a03c42b094af04aa0dc4842425586ea25b4101cabd159a2a441338bcc821b062c16c80ef01d204445848113036a02f407886a10c3a46b4207810c831706cc0888a670142190424780ef12ee3d5c0298cd3003d04460508111001e13f2088c13701e203a4901802503760444456890b0eb5044605080e901de04dc0788111017a127c67c8b0903c2103416c8235003e02eca4591ad0219044607880e9240604dc0dd80bd0c0a055a086c99f120d02f60c5811122ea00a407480ef01e20b640908025017a0a7c7f285ff0d661ac46ec826104c61d6c47a825d036a06cc020886b115a0434057840d0472155410382cb09220be44bc8203059e1802101c0a1018a402c4b68909155a0dec4d381610fee3d940688b2f05ce37ea0c5c11101d203bc07880c1268e214c4908669104102f605081e1001e03a4078818b017a06ea0c5c02901e202840f0800f04aa17fc088802503561d6c020886b115a0c0c4bc8c31031608e40e78de70406354a05ec0bd08fa086230ed18f047118067a08f231c1a11946df45918c3a08e210cc0e901e208d410c823881ff03a4077802500a234ec44180fe8ac303a40778025110601244a6420b804a082a2a3c6311c1909b6136859088cb0d1c3004077802601da046c5a901190fae0a78aa887a30d1c507423ba89a08ea1a9c59707a107f6a1281fc853b0a4c14e4057804a015a193c02513390c761068d9684eb00ec4cc41d98dfe371a0b2c32509c9042e7c78f3e81b30fac1ed82f0819f33ac00f40c5818a01bc37b8b20818b01bc59083df15b6031459286e300de2c8406c90bb142e056c085829b0f12076457d8165081a033a0ecc06f1642433406c4165821601bc59080d92176285c576833b161e10c415a8eb921be508c350410b80de2c8406c90bb142e1bac5768adb04d22b1c7b1866515f6042c89d869d28462c3c0508bb90372369a085c0d900de2c8485d8a1715b609a45638f6315f6103421f8b1d020a02844e9812b00de2c8406c90bb142e2b6c1348ac71ec62bec2068b0f087e2c740508bb913a62bb415a80c5164a1cbc39987b91eca1ed42a390dd06a62c145428311034a0f5c44740d9818a01bc59082d90f41033e4488620818b031450b806f05b22c82062c1d7019e2ca40628afb03ba04845dc8adb04ee1b644e990f31509031609080c4819f048406780c515f5033e0378b2107be2b6c0678b0503ba274c0908bb900de2c8457681d7150a437439287b92a5a0f5c58b40cf83ba274c0908bb90ac601bc59086f527e2075c54290dd0e4e3fdc23c806f164210348918ac70a4e0f7c0b240c58c6e01be037846b018a26145948a17019e2b1c06c810b164a09d40ec89d284eb194c0818271216e4254042853d22c23f5a085c1db01b3031459480cf158e01bc50b810304e21b5c56d87a103ba274c7728afb00de11ac06289851652042c50b40cf80de11ac06289851652285c06c80cf15b61e84085c7a90f4a2c72067c0cf150a01bc23580c5130a23f447c81d913a6) (ReplayFast.packedGroup 6 0x640a183df004a191426181fd17d60e2c2e3814f017e259a00cc14302e2080c0a183df098619140fe868d0d26199c04f80a100320c347f58025036616a429d829882e3050c10184ff0aa6028400c830d02e207540eb81bb24623fbc00f41d58286080c27f80250c8a111c0ea417182860f7c0b884508287050c0c884ff0286009432281d4828700940a185a5100234320a1c025013e0c3432284c304561bb41fb814325c6215426e833d10ba01e446e422b8142009404f830b061a19141fb945110aa07848d78fed067907fe7af8d7083ab304414c4171817e114a04fc09f06ee1914185830d05f2130c63d8025128a410c0a192e328a2239c0c8823b02e21374172833710ba34fa0b8ce851d22377c76d8e1e827b15dc071c6db0b41027e0b8813d004a027c322830b05f2130c63d8e55096e130c8828d3d01c6209427090430f260a642c9870482e304f4185830d05f23b646ae8df102df011c146413d813e212418682f91de23b343d38e0a81c734f46fe8dcd1bae209426c822b23361e3a04fc64510920c3417c8ea11a9e027c74a851d1d0a00cc25b82bd0f263e8c18f854d224a19c42c9820d2101027e1868e850066154c71d82f90c8a12dc4128793013e36447f685fd1bbd027e38f8e74802b444c20880150929008e01180e309821a842218023044e124404f884503ee138448b80bf0496055c0eb81d5085202f408f40238922027c26080b903d204f4350840d017e34bc0b7820900461b4c131416f813e124469784c1017207a409e84c5091e05bc05f8fdd03ae07540e2842903760be444a8237222e073c918833b224904f627080bf03a6217412540e3844e027c2608491017e008c10480e314361c4420740e3853e028404f84c1091e038c09e81bb03ae4c6465b40e3817e09d2011c4c1002a008c00e90e1196e075405681ba813f13142608491091e138405f8665085e102421881710366028433286a1085e1b446ec8c97013e149c0f08d65204e0404332825f010a1a842068c97013e0cec05481ff01c608344a39124886313842608665091e10242938af0885f19942bc440f8a2602fc4b286650cc6089c06f840f21c210a6289807783aa01da207c01b009a047c0ab4407a846007a201c1e320da2dca1e9cff702550b8e171832522f905060a0896a87631a9435585a086e737a46aa8e271d9600c40228a5686db013c4a443439b7e25f46c042fb9dde38a46298d5c85db26b44e7842d13a90ac679b811b187a3c3214ecde91d6e529c9c3936a853316c43514077809e031c05c89630d421994373887700ee11240f482a3081a074c14c81c5039606ec04e815701ba047a14cc4371a5e098e04b890680ef0a7490e81d304c646bca478077038a09d40dd4077853201da131c26328710a761ea8bca80ef01dc7f58ade8533254c9cc8feb00ef01dc87840c7809e1b9c14c8cd925824b84771861709c2199c4168665053e07842b581b50372031c77f83452732254c3e94299853e00940f085590ace3c54345842884c733ac5a1425ba532356a11fc25b108108c6829870d0dde4b74076884082a7054c17d8d4a82a70bf41808e62828b15ac098c0190a15044e9c682390d66186420140218042013c50a4021961a0084562823f00422b140988b15028a03143058b0d02421bdc85381131f5e2c6a089c1450dee031456c8021158a02844e88b0d1c9a2c9c219823109762132010c131162a0514062860b161a02844e8815900422a742f081130dee2b6413982430531044e0a280c5161a008454e85e102622c5405089d102b2048458f850f084e11c495487f50fe62b643ea882b077e0a7c1c98395164e2c6c1a188b8804304c458a8145018a182c58680a113a205640908113164e10cc2ed8153163e11c48af904d0fea2c6c27787d9004222c4559888d285243e422c835905a2356c1878aea82a7044c5938131162a0514062860b161a1bdc56c883704ee4a7c700930324b62c6c35d84e9023a054a089c263163e1bac14f8ad90cca04c458a8145018a182c05089d102b2099494f8c250baa044a131c29f161a0514235842704ca4a7c158414582622c5458680a107c22c7c21382ed053a2a74a3a947f15b22acc83587f50fb205141318b1a86870474337840721fa1aac22c8311064a4654581429d961a0f8458f842728ea0a72176cac5161a0f8411fcb1f203e2c9c14f906915b104c61eb8b0d163e109c0988b27047e2a741ed80c525520a7c56c429d95b209cc82d423f82622c9c14f8ad9161a2c7c21380a113a2056483587fd0f160f6c11f929f053908fe0988b27163e0a7c56c8b0d04ca41a45624131963e02844e8813102b2466480f8ac50fe21ee454e8b0d004a4b0c559823f07260f6c0629297253e3f9435986b107a60b440e990331506440458182ed132908fe8cc87f50faa2c34213802128ea03142ed83be80432c34213802115b104c658f813104470f6c0624131961a179413c8427014227440ac888108e2368c11f87f50fe6193c3448ab30eda3fdc3118223208e04c2181c1a50949098e94581e084c3062411c425d867616aa12ac2cd1dd508662ba86e12329082e82d846c840b0f4478f41fd995607f422842038986034c3ab819084034a6449341f3893e08040d841eb8ca608e411a860703c61ddc16d41d1908a08120c8c6451842)) (q (ReplayFast.packedGroup 6 0x49141268cb901d23bc46f881b31b4a4e8c3a28fa31d6e059c0c5854f01ca06740938afd14f2094c3cc8af6833b03340748ef11be201b472081b31b4a4e8c3a3877d1d6e04f49d9827c831701b472081331dc23b742a9924501d23bc475b86710cf63bcc6f8806d1c8206cc2e280bf1d2e08942ff862704760e1447741879d6e03a4778867b1de609e41128a90826703a47788df100da39040d98da527461d047c185c50a3a04cc0358465064213b47dd8eec81c302fc03680e11c81051614980fc827b37c405f8eef1aba164c0368e4111da3b64a01801e81c306f40e282fa817f00547798df11d0a087c05f862700da39040da81b31d6e3bc46d285c50cf631cc24285b921963bac19d8feb1486215205fc0bf09c238a46ae84df1c56133c6f8803101d23bc400a8ef3097a01b472081b301c22ffc75b8da50e8e088433d877d028a13bc28980c500420be409e40bf9be200547798d5d01d23bc40368e411d6e405c3a3877d0cf608840d98da5028a14346f8806d1c8203a47788eb70366369400a8ef3044219ec80b87470efa051425e84ef0042144c06282f9027a02fc0e285811c5102fe00a8ef300da390475b867b036636946f88031097a2a1c01180bf1c5227f40228bff0f96120404784ec827b15dc09e881f1ffe06fc80e87ca828b06cc00a859303ba075c40a83c7248a0934293827f011e2752074c06d036a3902036ceb700da3bc474281991be2086c01281871de612f40ce867101d23bbc6bd9463081612743a184830b72397c38084fb1dd6356c16689830d9e13ac38540e9833a19c46f881871de601b47788e85043606642d684c1028a03a454f9043044e102c2dc825481d306740c3806d1de200940a280e91dda51d4783866501fe02fc2b5939881d316b43388ef31d0a37c4050856b0d1e04c46ae80310d9216d4074414580da3bc42d6819d0c4e062c77680a10289062e6f881871de612f40368ef11d0a13042d68627208621c43a3877d0e821d340ce8671043621240dc818b1b4a1e740938241050106760368ef1033a06e46d2419d9be2061c77984bd00da3a1410d8cc5006a01a419187410e921d1c3a18f7d0e4220743b88701034636a4810819d090212142908525033e3bbc6bd85e709ee1b5433e83b30b3e209c40f87b71ffe0d4404a87ef04ee135c1178246833f37c40c38ef306461d047be81a320423b846d48517033e1d24390803500da3bc415089250385068e0cf8021049e397c128824d033e37c40c38ef306461d1c3b8881d0e823df403484bd00da3bc4742821b198a068c3df81d1045207bc29682a11af6091c0f685770ae206820f7cdf1030e3bcc191824d0346093c72f806d1de2067c3df81d1045209443a38771103a1d047be84bd1d0a086c6628ee1101615dc146824703db0a3414a826b076616dc2f341a380da3bc41288df1030e3bcc19187490e421d047be8069006a12f4742821b198a0cec04a8cc304d23bb41af8ee1101615dc14680fc833f37c40c38ef306461d0c3808035097a01b477885930b5a3bbc6bd823b09ee135487b8e28830f01b47788e851be2086c00a8eef0e7a518c3a087431efa1c040c38da5033e36a424081a303da164c2d385af09ee1adc3138ca483db01b47788df1030e36940cf81a31d0a086c00a8eef28c61d047be8da90a2e46a477085c50e921c84263856d292e070e19d8cc31dd9068e6f88e850436005477794630e8e1df4338869704fe049c776419f849a093c9108e5e830f01b40dc8ef080db357475b8df104be00c425c8e8502f21d047be90211dc20a6428f819f0aee068c0368065001a00243a3877d0ece1d3437e82e51b4a00ec662821b03da07bc72f80df03e208b424181871c5243ec0e18b9d1ffe1bc476c422d9be200c425c81790e821d3401d81670e7e08b47778015063d08b606a84d31c522e7476c41f184523a5c18f41ef8436068c036800b0012067c61581ef03e208b42df85eb03850c7e7428df1043600c425c81790e8a3e8c3a3877d1de619ec80a827f067604841f880cd18750b966f8803104be481c7be8741240a3bbc00a8ef30fca3ada14ccdf10062097c28f84b902f22314a86874106763df490381a31b4a019414c81dd00410a664ec8eb70cfe3bb212fcdf105323bcc742821f120a1d147d1825f1b4a147c75b9015067603fc2d98eec85330a6412692208533397c1278eb6851b18ac31786310739097e0cc872c8497356c18789c284773b647778d5b0ab908ae85991932119080e17f852883fb377c6188b490a8e03120ead147075a089a088ca610221064624d81de82e322d461440e39d2a364475083d11bbd034e282883d1839030e25c88aa80e31a4c2ff40198aea038a00ac01500e200640b8820301862124069417181a613fc0128171093e0a620b8c0d3002a01c401280190d8206cc29740d38986191400a857e818706cc1ba4015861a0052038c0a10c8a130c03892e320860644069829f22f20782038c0c300e1050e0ab80eb023d030e32285a90b622404050802509fe0a6431d85ad0cc214ec00c913f06c212ba038c645098615fa00cc0190c8a01c4289409f81862652038c019216213842034019861600941ef81430032027c0b8845908a61a3434983f50b0e199c0388a550b06034a0b8c143017e19146088c21004a0a64101409f8616) (q (ReplayFast.packedGroup 6 0x2847b0890f018a107c14584af05160c1c14f83df0146078405f91af1dbd026e4248ecd01363b2c2568d5505f237a4183894f1d7903862568f8b1189026e6aa83091d7a011c76682f91bd212e41738d54801b002c0018671001a0c3418380e11aaa3b2c75e88491d9a026c1f185ff041a038a070c00d0016000c183830d05f22124497892d0436038479e8d710a523c42070c21b0cfe3cdc6b682031e19026e06a866d1d9d017679e83091e210036001800b007e0c3400680e100ba132c91282cf01363c7c6dd80e51c11026e001805d007e132c167922500160384006830701363c246d68dfd01cb0f7c1e8409b8006002c006803f00ba132c167922501c219c417c84d3013634ac6b48d3d129600d4072409b800601749128f710006002c01f805d09960b3c070809b0406380a04dc4d30006002c006805d244a132c070867105f2026c6c0923d01cb0a9c31385b50bf5026e00580e1040631646ef805d000612a4005800d095a147407e90850676039420682f9013503f626982a50c5a3254454880907860f1430791471cce05b439f409b8a3a01ac2e58379005e19dc33a867b02fa0b6c3e887df078203f4471851d09a60a94256809b0e7d03f601792488137011c1528f830df605ac08493ea80bb000c005800d01ca19ec1868f3f095a0c1c789915300ba0be404d40e581c20c1c1868d551d963af4071c2031bd10386338841f041a4902006d153007e3b34006820d01ee39ac1078ea0801b0c1c8a98f111ae20c3479e82031c15002e001803f1702421ca0382c927a6123425584910676107c092800b01aa0d941ac800d210e3a844c480fc801b035419d867b1c1a36fc7918601120a00d41e8812104e21d043a2871f087a3e0c725903519263cd41bb8c611cda4de418a80a28017000c0928b81007e107c164833b280e124425593d3210e002c1b2835901c600340708d811c12380c28e806b202a204440b8f83103a0c841f390351c0a4e0c3188dde81c3000c5c0803f083e002c9e982c906ca003419d835901c6501c2559087120a1d147d18551090a14742058f1f0c623a52006cb81007e4f4c164836506760d640719407092212ac8438e0b1e7a05dc3a086fd1ae200340aa902b1e220f0c8fe400da10e49cc072400b824a2e0401f841f05920ceca038491091e4f4c843813d06e2059c0708f411e72382c79e8323024e00d43a08747127e1df4004800b001a01a413f8e49049a491435481c51c6503860128b81007e107c09293d30d4204f40708e0719ba052e0278a1881c32e04164803f27a6501c248816706e20cec24790872746432c01a87410e8e121c28f877d01c23cec79f8e4b024e24fc13f8009001609343549245038a38d2070d3a30e8e1df440e87490fda1d0437e82c9067620542c990cb0a3614642428481280e12448438b810816189c0a58a3101c1052e19d9087007e0554815903507860f9c1ff832d074e01040a58f371e1a13d4170414b824e09fc140843b050a0a340a541678676421c6df8db91b0236ec6de8523120a0ed43a08db70dfa05548158dad078647f4695413d827a421c01f93d31e7a3ce41648f7f17023d04092841f280e124425581770e821d1c37e881d281a3ccc0aa902b1e220f0c8fe8d70827b0b241ae8b81083e0ceca038491095604f4706835d1c06381c7c88811102e1bf440e81671c0a0ed49c74167a10e38240aa902b1bfa0f0c8fe8d3c827b24143a28fa316fa154428e81338366390a092cb81007e107c164833b280e12ac9e990871aaa3b3c7658de91d9a05ec3a28fa3024a04cc3508ec9027a36741ae8f911d8504f67658ecd2196121440a840b0b26189c518413386760d941ac8d9d22e63b0a092cde9170200fc20f8d55210e3b2c0bd87451f461d2439087411f0600c49e98ecd1d9e32c4164833b280e124425586791d920d941ac845d1b3a3b0c21e8465195e01ac9f58fb1206a056476383ed0b7204b4153872f09a20d4a07ec41f1d4236f47908e0b0ede00d413b80fc81cb102c2dc8db7081600d424285b909da3cca071cf411b7e3c8c8b98e0c81c33cfc79b940d1e61035649d85c0817f038c4b889890c62081470440a39ae63c4c70682031e7d02462568e0a80db00fc07b406783aa0db202ecd7119ea355202cc1f321a20822002c2370e2a41b489f8c10800703a4778806d1c8237c40d98da527461d043a680e11d6e37c402c800300da39040d980e91fd649141268ef11be236949d187470efa3adc09e800504f60a4c15b4005800603a409e8ef10a920082001c06d1c823adc0748ef1000a19ec77986710366000c1b79245049a0dd42e2813d017e1cf46f88c691dd6318472f8259044a17fc313823b03be1132002cdf11d6e001402cc21b1d0900160368e41036603a4001836f248a3bc46f88da52746093400280cd0e8e1df475b813d276609ea002c0e91de237c40368e41036636949d187490e421714048800901d23bc46f8806d1c8206cc6d293a30e921c642e280591ab9000e0748ef11be201b472081b31b4a4e8c3a28fa30e921c8438c87410f8a1d3437e85c51d6e02fc77781331dc2154c65c8edd06ee0f9c0728003000a024409381250246061c00480671dda153c0518a430b2e1654242851b1dd60e941e1848901aa38a46ae8c9900ba3b6417c8cea81cb01b472081331dc2) (ReplayFast.packedGroup 6 0xc8c7d48e0a817700e400a841e8073007c7048ecb0072086c74f40398176003c0dd801f1e7a391c70481dd0b26035401c8367067614cc1a4807913b23cda06ac01f1d9602ec00781bb1e7a391c28f8e090972164c001803d17fa080419d81868177003c00f8f3d1c1206cc05d82f901c102ee00f8e0903660074005409381aa02ea00fc1d70342007c277859302f20074001800b001a0be4049417982f202ac19d84ef03b607f40d0801f0b2607fc159820483ff068400f84ef001e164c001800b001a311c04d8a19190e20520bcc1fd02f213bc00781a1003e02440ee859303fe0acc63b82050e860cfc1a48701288e13e4267820f1c5a112c71741ff80e6000a0bcc1a105f205e401c800a82f30684007809102f21d147d181ff0b46000a0ffc1a1003e13bc00781dd0b260acc4a1820518aa0c0422581fe841f4a647f786570561081663b87451f464dac7d58d44840344741108bfb103507f60d981fd003e068427780e083fb068400e823a8343003c0fe820103423dda100c00f03ae007c04885930402002c00682f90a9e204c3808c3d288e37f494c8dcc840307f40668d3d005e007c2c98301083a12043c841fd83fa0be400584ef05664aba0fecd3d03fa007c0d98dd10a3e003c0ee8593000600cc20e82830896117a0fec4ef1bd206cc6e881db001e007c04882b3188e01cc006833b06ba02ac7018ac9049a1d5200fc00f1c16003c0fe801f047507f66b880310966003c2c98c3f0e861c04a2381fd1c65007e159801f21ee003c78882b31c1613bc6ad80910b26344c61e41fd801e382c2c990f711da3c420d0c33b210a13bc00781fc81c3164c00e8003001a024e06693a30e861c043a28fa30e821bf425c803501c2153c2a58d6f067627ec29984810a3e011c16f895b1c8d007615981d7019a007404980150342288c99e41a1801e23647a040938566075c00f825b21ee0684066401d8baa0acc0eb800f019a0074049801f018a4a646ad88d924e5068625f800f0b2644dc46c87431e7a23ac78840938baa003c00e8c311691007615980930a120072049c2b303ae003c066801f040206849b5833b069a3fa442a93a11aea087c1fa9551012506860eb82b3003e4a642ea800f0b26033495092a5267e0d348e880c50bb6205203fc1db00fd061e7b98f3e812312cc04841459382416c4e7401d83ae0074386801e803b1864281801f028a438400e8a63003e438400d8503028a08c40fa91270409051600f857f20da1c32066c0cd1b7e08cc00485931b02036c63b87430e0216646d682b308c103366c081a10baa00240078dbd0b26036c15985c51b0236747d6867b030e03343a2851d0a3e0ee44318fa31b5e36146dc854f0676290a066cfad030e1d1c24288568013083c6df800901b6360425f82b30b8a34ac1238d91045e261c6d6874925321c646c180450d7e2fbc17c92b9019a144c0f086270289091e6c0820f034236fa107c00901b60acc00a92b91b7634ac6c084bf12d216046d692991b0506861108d9c8013002431381a11a56036c6c084bf056636441248dbf043e261c1238747257220741e6820e849336443138d2b1b02036c15980152572091c10d8d9c848f360406d84bf056617144708f9d1b061d1c1248758834336b400486271b02036c0d080151b7e3644695822f85fa1ae20d0cdad01b60acc6dd8d5b09a6036c6c082b30b8a3e9a004c1bd048e002428980db05664ae46c881d3045d00260108849061636046958dbb05f2036c25f8dbd240a1604173936b0e82360c00485411efa500c0d08d84848f36046d6824705f2093c00a8dbf1a56011c8ed8d90849f036c159830e848f36b46c085131b7625a4695422f8216431a107cdbf01b60acc6db886318f1036e1178da501b6002c18390871b7636b46958d9d1b0e364410782031b0108be6c08da5210e36946dd824f045e0834036422f9b76369412384d3045e002a127cda50686002c1838d2b040636b2123cdbb047625c44a5423b85f2002a119c0151b7508be1838dac845b023c8ab415ba8ea144a097c15b025d0826329846283e7496c47b410ba4aa24640f981570202013c05080c513862b2c5038ae30dbe0824116826515be2aec0858e7a845b1b4c224856b044a17e40024209940e2b2c5bd873b15dd07ce92a8ae9009e2b2c50390ff15de09949d3936283df07bc55d407f83e6009403f84c5003e495486381d7004a01fc5a88209098608cc1134209898a000c26180f10956077411c930321c2008c020801b116a06c4102923112be3552102c00f037507ce92a90c7001e30c43f082372606078c0278a0715762bbc2158aca83e333ac80282f483df2bbc2158a0683db36246cd8d9f1b4254246be41dfa17a3fea0eac2f91ace002a007c1d503ba158c424856503be0e8c2d6800f0372076c5bd8a0715be453c12541df8aca07542d691071ab5075687b83a3003d070e5c08226836f025c1b941a387c6067e159800a833b183415f418b8d660f3c47841878cf6030a0bdc2b31ab63c949b58e091bbe37f431881b682db000c7058de91c1a0a0c6e7860282d73c2c1db8f1282cf0acc80584b70962005479e41558bb640920a0cf891d3d04f651b8d26824b03f45744109a6be167207ec4f501890396012814081c703044a640db807e036a05fc003001621240f486a1210e))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0dc81b5029a441c074853d08b2381c79d8e9d1e6e18c40158f2f1456363a086c1b9036a05344249107009e043422c83450296348c3d9414d801e1efc5b782a1050605cc295880e82970d1416a41479f42051c8d040ff82d60bf473f407b802e0ada035c8c71535012e010829b20b61e243c3872b0f82208c035804b01c610940a6406b960e109457f404ba0b603fc8e490b3009600bc0a5806b08260d3c03d41df8042077c0eb8a13141628141be90be83bf0afc56e80e3160e077c86242bf857e07545678ad7016a10b443f42bfa18a43fc3c48b011736046a158c6dd02f10a9e00e85131e7d0a9614480b3063509fe234827e85330dbc3148c1e84b7497412d8156828b0fd4633849f24ba45b40ab40a1801e25d2028c0a100a100e6050803880b302840a24025804a0162065c0a1019504c60508130851b028417640c78142031a05ec0a101790a2e0128a54821f02840874285804a21e2141c0a10f290a0605086c684ff00942e8427d8142190213dc0250abd09ae05084ae84bf009416b425b804a1612073c0a101cd0966012832884ab00946a44251804a197a127c0a106f5093605088c88497028482040278142009a124c0250d89091e05089b08477009430f42338142265a118c0a1089508be01293fe844302848f4421f804a210a10bc0250c29083e01287d6841700943e14205804a1972100c0a113bd07fe05089d683fb02844f141f78142276a0f6c0a113c100b6012802c83cf02844e541e1814226e20eec0a11389076e05089bc83af02844d641d5814227020e5c0a1137d068605089c6830f02844f24185814227da0bcc0a1138505de05089f082eb02844f9416f814227ba0a9c0a11369053605089c8824702844f3411b8142273a07cc0a113e9039605089ae81c702844ea40e1814226ca06ac0a11399030e1958ac90415008e00a802281772bbc503843315c502b628e878f0f263e0c7d18321186e0f9c800409f801e0a3a037c243018901960a98e611cba0bfc6a3405197622ebc4f68ba7110e2e92026c06517762ed420c8bc080130284004800f03c20a7c02680bb0185013694c80251fca1ad41c7804d013d00260da80a103a6072c0e68051001e00840e681cb03a606d442480a11a760354263806f00120b1c0018d5b04962b2c57080ad15bd03564248d3b001e008403791070012002c0ea85c5049605ec5658ae1015b1b8c86c4051a35e01bc424802500a213ac3ac8ceb08461c2c7cf81f7015a1324263849301aa03849c389c315be1b740f640e181ea038a06acac91f7a3ba448980ff1a4502b6007921509c901be012806f071e13ac727875880df2124007853d1a7601bc4b9907a80df15ac424820d00aa2b2c0788fb680ab0cec0078d5b1ace22bc1c0836301b6046c0938d43127d00d605081b5001e008402a81e10dee00d44dc8577053e02b201ac0c30dee003c0048021041a00d44798a81051215dc05980f128ea3f9450980c501fa1acc04393c90b7a382476582391052048c558899710da053407c831a806b003c010816100de15dc01a947501f901be007806f0041030e37b8849001e008429e8a771386246c57440bb801e008468f86f70a7a02b405d8b0116461b5406140bb801e008468f816100df4dc4a3a806e815b003c010853d139e2754370859f104e1fe48cc80f11359015600780a1036a008429e81bd03a63fd41b980ad017601544e089c7139e15d40b190a480ab3fd40de800f0012008401a80fd01ca035201ac0351c12391c6b78e3100d201540c240d581aa2b3c583827701e2282a06ac00f004214f42ba80d529c62b5a06ac00f004214f437180c39fb60b440ea40bb9092003c010853d15962b844e18ae902be5352056cff51092003c010853d015a2b2c57089c302be15d466683e1021502b642480ad1092067a056cab51ab5025610b8b988127314c7654079a75a335a032cbbd13b9017684e92b280b70d345794039a2de051200fcb8f149e09dc73a401d80ca00e4007859300b6033400a80350b5216c403c801f000600747038e0b1bd2383433d83ef09b6391200fc05b00f2033401a8039001e164c159800b001a0be4184801f1c1634f46fe854f03ce206200fc2b3001a00e402d8015001e002c03c82f9019a00d405d801f0b261e7c0bb88150e9235c40f3805c80f300e419d921d001e000c00e8f7680b7025400180c300b60cec2d983fd00f202b202dc0c3012a003c01c80152016000c02d88191036205c3cb874b103a31dc6f48e0d1a7a19ec412841f12b24a4c1e68e0480b7003c0ee85931286153c049844b00b5030e0078039002a025400180651e72382c7a0813b04ea0cec9b58fb9254a0edc1e68f32815b00ec0ee833b009e02b204ac0650072003c15984c500163e6417c83091c0e3ce46b6816f1e19019601c801500ca03fc206800f01261a8457e80ab222a0caa032c0ff019a00d405d800f081a00e400a80930b26019470688151e8100d601a802f1a79019605d800f081a00e400a80930b26025403287230e42206c3a4940102ea382a04ac0cd001e164c0938cdd12723b32032c0bb001e06ec0eb80cd244e025403280c3049a03846f4894101a9038605d8039002a003c2c9879f1f3a1d1c40a877d04fe3b32061c00f0b2621f40d88e031e42145c06140d5819a003c2c98747102e) (ReplayFast.packedGroup 6 0xb2462f8af305b228241068397002a1bdc445939923aa031c74494c71bc5031e093896f082d02de042826a814b01140174069837a062a017c51f00d200bc02f88730e261c5c7be873f0e3e04e423f40958182062a044c2b5011101ee35682aa80ef0f8c00080c7017201ec063800112c651d415b8961000201da03dc27b0bad000600a807b07c20024373869f0bea000403d83e1034602942f986650cc60814a3a9221055a0f8c04b80b7181e4bcc04a80e5142501ee34685ed0be651d422680ed00f502962f985f500021b9ca3a80a502c6039c0978123022a2dfa097c0a50dce039c2fa9475108208f473a4123822a087a073c5f50be617b410580a3014a1b9c09794750bda17cc00b80ed004229f4105856f0002189c338812302a60f846568b0b20b6039ca4a889b113a30b484f8b9521664984256851d192a442c2a84153824651d42f685f301da0084105800102a628fc52d903b21ea297c1ee8a48824717b42f980ed0042005c53e816328ea00040918153113e228451f815f043e1b8c0d683e114bd06b6308908e824751d42f685f3002e03b40108a7d0bea082c0518163000209cc4aa8b7f12ae048c5ca81ad03fe2c2a0d6c1231ec6094c57981ad172d058e05294750bda17cc2fa80010dce28941008b4502c609a459b8115041603b40518b6100421a7c20682631ec6094c5798b63035b0c4c11641159082119c08a81ad042d098e5b2891f123a080400b80ed14fa00840ffc6111125058ea3a85f5168a080405286e707c200245b2903b025f103434f40a58bea029409783e116c904bea3a85f5014a2d140008a250cca2cdc134866316c6080420a903a814b1994a3a85f50002029410f8b7e814b51d400083e1195a02943ba87810ef21fe4331816300422c2c861812319764232052c6630cca51d42fa8001014a0f8413140a58cc6199432585f5000204bc5bf8b79172e07fc7e780a516e1098e5ed8b85146a46342018fce843f099c1398a3283ff09b48c68a5c82c7087c143412f88ea1ff43c585f500021b949b183a9025d039600093630752039414985f526c600041d483db144e058c2358a1d24b228a433185f500020a4c00486e70d3e103413140e5852617d49b1800107b6289c23a87f10fba41a4072864b0cc6106c59d40e5800217d49b1829307b6289c2ea846b00121b9c34f9069084e039423a87f50faa4d8c3728293077e051c1ca808f1676110c9cc40e581ca41a40ff412f944a04bc59b41518d7a0542150ca4b03c108b60ac822c841309c4104418b803a0ada098c6c3031501c63218070801f003c0984275809e09d2147c00f0f7d0a1e00793b685071bdc004425f84be116206cc3e301b10976004905e84b30cec39c41518d760542128c00912d9081e02082e6833b517c00183011fb105ae1c682b681b70f84004408981b64424001402b850e0672004c00f02d613042cd800907b600240b584c10056003c424855b04a223549c681b5002a022416541af8006353462683b7073105ae086816a8113022436781ae82d700ac2b58112801302240048112809b0e0c12c40098012212411d4009801e0adc08688490982501c00788490982235404481b5002a081c026800902d6097422a80f5290606bc151861b03a10976aa7802a809b003c106816b00560d6c81893d90c1201f41dd804d098223542c5404d811205ac015833b1ab6013478e4207a35e33ac1034009909200ac12e800f037215a446a800884bb003c0dc8513006904360dc810c82d706d4676816b109200ac2b580e901e20cac7648ac9047751d41f2416b8056110c1b18369088a08ec424856901d205ac2bf810c82d721240da800f02d6074c1dd8ac912a60aea11dc02b06be50a20d7c22702272124074c00f022603a437b802b067615a428994070bfe1c244bc8d4c81d3044c05181af01d2081c8d783d719d506be007802b0df206d415b822f0ad2163c8d782eb1019044e089823b035e00ac051855b0ad2085c32486f3045e097421091ae84bb044c0d7802b0ab615a410b823b0c921bcc074422f801e08ba11dc1af0056003ca3a80a30ad22354117c207056d06be0d780a3040e1bdc0744207836a3fd20d7c3d519d605ce37b80a3001e46bc15b41138146044c2c7800f02d751d415b41138c861c72051c1b9109205ac0518c51001603dc20f8011036a260c0898a8f01fe2a52089d01105e6126493e40a382d601b4424800f01ee004c051802b0ad215aca2d8f590bd2107c808811302e623546ad40a382d601b407b801304ba0044424800b0b8a0f5c05182f1075e13040bd40a382d601b406f800f07c20f5c16c847918f61bac20f80a311aa524449e820681473f2c1788d5b131e028a0b5c16b05b20f5c4248a65035e39547e582f1001e144c6ad8a8e835f0f840b540c7801e031a0b5ce55001e14f40b54173801e14f401081f716a614545a7416b8042053654984390a2a2a6a074c00f056d02262b5802a80bb13d49b3402b909206e400780cd005614f4063802101123e2457b81dd0b3a058402e40898056003c0638513220e03a41a5804f036a15642b380891a460ac2044c00f004200ac06380c50a2614f4147868f0d2a02241f28d65053e4e2c11d8cad0ade42920a5c3a11d3900ae0dc81b5029a00ac086c009006900ae027800f16de1efc086822f083e)) (q (ReplayFast.packedGroup 6 0x7b20a1c1431519048e54d8123151a52040918a9b0c4e109c54d80210dc2363421c808f028d048e5488a9b0242074c0914143a9022a6a0a0c51b0ca219547d941338266074c0a0829f1541050630682290c4e2a6c0ae8021084e40643f9882b19d208241278a8b14de22ec45f8610826704cc54d40d78fea1f6487c82d107160e2405786bd01ad04ce54682412901045ea3a8a8c81d30c944a886990886334408b82e317f1036e0508aa0819b314c0228990814724640a1401b80362eda050d0cd07be003a04dc11d229901fe313807700fd02461b785c280ff0794a3a80a080f30a7c7f286b104bd01ce9b5800280ab000c6f48dcd1c1637f406682bd0f1e1e4c37e874d0e3e01e4905403590920244106807300121bdc0dc81b5019a01fc06d805514ca000c04d87d3069600d40a5409b809e002404881b9036a01fc06d8073041a015453285c501360cec007409b8006002437b817b02e2131c81185fa80ab356c31a910700aa25ca03fc07f001102460398173001101ce4bd8073021a03a2039c0090dee159c2ac80090dd6064c086822f0145019e1fa8b331e8a127c90c403d812200f46ef80311a9d00f68fd814100e6264c04881330566003404d835d067600f469e8d69043612e428e8bf6807b47ec0a08073007a0b0404881330566003400a835d06760d940188e0700ce380a099c6831c1502460a08993007a0b0400a82b300e60d7419d836523f6003404d81331efe381c7018d3d00cf38246fe80912456381c37e8f8323fa0f0c0338e0507d248a47bd413382663cf46b88f111d42086c101413389da147428f8132828301cc159800b060e02fc843836501560cc41ef832a814b029451640438dc2494c3fb88231eca1fc43ba8fff0ffa041420a81610aee226c05982a5145a4074a7c889d23d630b402184d5095a00ba098caab1526099455f404b940a284c656804b026104fe54690ff13fd04e66fc800302724dac1578d3c8273000c9b58b2f1a7903f607e8020825f0054032c065089e1a5c04181bd06c206ec47481d3034a06da041c29f03150196118800100ca04e41fa83fb028240a40a2808307ca322474b4083828a000409c813f07f6050481486970d2651a404188df025e162474b86231f960bd20a2c001027204fc1fd814120521a5c00a808322ca0cd42e48291070a055a0a0c0010d2e1a4c09c9469027e005404181bb22ca06c40de81c503a606da041c083037504fe11885f10bf204e434686930d2e06ec2a9903710b61a447f2801c82730194027845280cb08c4224843f0d2e1d9200ec01d00c904c600e81de80970074025412f803a0642010c01d004104a600e827c82470074220411f803a04a208ac01d0a1d03fe00e88c281f700749de40f9803a29a2076c01d1f1d039e00e82a281cb007447340e1803a514206ec01d173d033e00e90428197007437c40c7803a2f42058c67b1d9502861378a9e80fb284403e409f830e03840c28177027e05ba04cc0770779020605880d080fb21944834065a5160ada02dc07d019500de1a38c8a804f00740ad401b84220192007c3e100360f5c164827501f6003c3a88479075e1bac08988551792009c99e91f51a99003e04f8477003603ec13a82c907c20f5c00580cd001e051401b843f07f217fc0898099010203fc02d92a48103044c2ff900b131e2f546b980e71e2500de13a801b05920f841eb8875006e031c37b90c7274100de43a8275019a002c00d80fb05920f5c01b819d1fb20d348fa92a2806f0b6422b801b01f60f5c07280ed05ea230406e8081023d003e13a800b06ee006c07d82c907c20f5c16c8b39029e00dc21f800f01da031a007c0cd00160b247f592d10682028400780cf1e3d03b61eb8c1b05920f8400d8af301ca233447288df035d00de06680370bfe044c8058fe917923d047918c931f061e3c15e933d11ca353204fc01b01f609d416483e107ae028c178800b013e3fa40b380e5087e17fc5e48d731e264cf4073c047165d0396579800b05920f8400d83d71836031c6ad801501fd031e37b8026813f09d400d80a301f60b241f083d705b22cf40ab807d05020cd4199849716a2459421f8215131e2f540e9802680370f5c16c80f301d60f8400d8477013e096c24b849f0a6a18940638b3d02ae246437b818a818f125c2988255065e33ac0f9409f803a01fc00d827507c20b2416c80c71fd64b44780809f019f002c06685431e4e0c043188a4f011e03e2063c07f07c20b2437b816b02820adc69f8b91021501fe1f08051803a144a00dc3e100364454289401b80360f8402886f7006b01fc08582b68037006c24b848d00a209d41f082c907ae0b6437b8d5b19d6139c6a08be5186a031c1c3401b8592356c37b801b00a209d41f082c907ae0b646758035099a089411a8be5186a34fc063d2f50495006e16483d70dee006c6ad8ceb045e0bba00dc2c91ab61bdc063805104ea0f8407580f305920f5c16c824919d60bd4067814f003603940a1925b2276096469f40e5a3aa21549cc9386818f014413a83e101d603cc16483d7075604c45fc902b0932124428880c70dee29441478d5b049233ac2008847070d031e1eb83e1075a03ac098823700a21d4492a405184ea0f8407582c907ae317c06383ab17f240ac24c84910a220f5c37b8a51159a4e2402840c784ea) (q (ReplayFast.packedGroup 6 0x4d417c80511d3e010c0c582f900a2006409a82d9014209040238ac91d95011e00c806f006e0c0c0778eca808701f400c818b009e32b406281350042010c0238243006e01ac35693271426526402e8bf280d7006409a8cad00420be40238243006e0144765893329320176181938a808f01ec069404380fa006402780c50086011c01b806f00d5011e02182f9004201f400c818b009e031409a8051008e3b2c564928b142201fc13b867b00ba284a03fc01916462f1c9d8404780860084062807d01ba00640c5804f195a04d41818ac902120a6c3c48735159200646568be326c619e450990611585010e2ea82f9004201f400c818b009e32b40628135001201440238243048200dc3508ecb03d2103403f906b26e21fc435585750fba010c50580b51401010e0048019048600dc0f4807f0482062c1348131016a48ec021809b0622066c55740b5801202e40f4891904c203cc13f407f8032090c01b949926064e2a023c047183901ae0108037016a01aa03ec2f900a2031409a8ecb022a008403f804f053e01f42ff803716623acc05ac2970bba08cc50c408983a62a1a03fc11505f2008402780c5026a0144765829f00fa00dc598821d27ba074c146808880fb008409a832b03a601f40718a8718322c8a03ec13500fe0224509807d04e222c456140898042128c9ee857703c101fe010867b0bb60174585407d804204d455881d30c1a2a043198f2d2791011e0108a390189010e0d287fa80531b542a4843501b5008e01180ce8033006456b83df00f9006600c80c90051006600c8029809e281200cc02103aa02dc235800900fa048400c8ac9012e00a456a8663008e2b3403f8443159e1a8411585f106220f6495a402980322ae401081d5211a1fc43ee91a706224b6c05b82710fee208c03e82f900521b6c46588cf01da010c53a8047071a2b44567913507364f9418b9350808f00840ea80191572423408183d30fe5006601081d5211a1fcc7fb808919da2b54082801902562b3200cc02103aa00a404480ed19da2b5484687f71046232c467833b00321aac32886550cb20ec49a894f6803300840ea8029011203b46768ad5119e232c3cc8a75211a1fdc4118f6502c201f417c86db07e651cc188838d159e02d42ba9287003247247fd8319062e011c279808b073e492205bc02103aa01f40c580e91572069400e8ad501f242343f98ff70286281405b91ce828700840ea80f9211a1fcc41580e91572007456a818b0052467c56e815515a103e60748ab9003a2b540c58415082628148cf8adc81d3013c50280c9004200a436d804f08e62812064c42715a102260cc81d5004206940a08a7480fb00a431381d5004203e403e8add01422b5c9ee8089006e00a42f08ad08113013c014862701f207540108acb00a201f456e80a115ae281460c8a751196233c56880e902864cec064833b049a02220a1c0290c4e03e4028862b1d3d03a62138f37209e3cfc303885f0b1101f601080290c4e03e40a1807d0a7a052c56982d9140a2b4436d85db0866477c41988391056208c8de868080fb050c0a2814b15a60084014862701f22b2c36d82d9140a2b442ed843323be20ec41988390fb61dfc415882301d208249e48ad5157229d421e807c82970f5c0a14145804200a431380f900a22b342a48f3c82872b5c01080290c4e03e40ea8c3927b900a606281d500ee2b740a1822315a600a4502842d00421b848e387f31fee0584568915f15aa05148308ab8828b232c46781d500424a2c2028a74805301dc56e80f1005200dc55c8def15a1050e06283e115ad050634393e2827f032c46d408198a6020493b41358c4e03f2099c227025f084c01b412393361f8a08bc0a107c217fa02dc38500b503a630582b881b704d4413884b218101fe22180a100124434074407d834a26aa01bc03707be2a3c0108a95006e02841f085ff153e13d403e8df3054d01f606d8037952a00dc02789fe806f2a6c2138037153e01f4a3a8a9b02ba008480c8121151a416c87f8077048e24ac4948611094d01f654d815d0042109c80c87fd0f16045c09181d3151a04bc5468037153e2a6c2138121207601fc945807c825f25740fe4123806e01dc54f4117806e2a7c03b8037153e2a6c59590ff022d032621380ed0bbe051201bc4391536008421380ed019200dc27985df27b903b627885731a2d032654d815d0042109c80c88bf11761fcc4158121041204fc54581d30c2229ba01bca9b02ba0084213901902460cec0a188bf117604cc31387f710463d943f887dd0f723ffc550814527ba13bc076814b025e1544408881b0dfa3e0c3838037152603240c58293048900de0ae821924c23fec8e4803723fa050420d40c98192163c35393df0ea62a6454b831110b104be54d802120321fdc41186e100123f342cf814d14de15bc06489890ea604bc79c414b9536008437085710b3e147c28d851d203a08641f98a6f15261a9c54c4145884e176431893651a2e15c47d94143887204cc5448021153605740a18145052e109c80c87f11ffe1fd441a81530baa3db430386ad0295054e45f88bb0dda048c54d802100121a6454c804308b505165508021153605740a281430266109c80c87f11ffe33a430386ad1512052e11c817f03a6135c5374145953600840ae829703fa07dc2ed90ab07b2) (ReplayFast.packedGroup 6 0x46c0109167285633b40fd8199203a0f643b1836b0f820c44192801a8057008436a811b02b202cc2bb8651020a00a624483d91625008e0278037166251d446385ff1d9d0076052901c8027004c54083df00262a041f0804314ed004e0c58a7d009e27f40f0816100421b8445988b7084e423c3fb87f91eca004c1069475053e031454380ed223e176c09e8a7327ba151429f8595116229c401586750ca219342458a7f0e7e1d3c08e87410102063ca318dca8027078401081610dc2013c4fe8427211e1fd43ea846b006e051ca3a8085011e022c04382a1018a17849ee83c1077e03f427982b3057a0e4c14f825d150e17fc53d8a2f04f20524056821880230054099400f8346010a006c00100160be4001800d007a00ec2f185b3013a0c3c19d80eb173a04e2006c00b07be00344248001009e03cc07585c308a60a7c00e818b0182055ca468a1f1fd63fa484280be801b002c1ef8009009e000c2068001004203cc07583d9037606640078011088650a4009800d004a2c8c07181410111004e0058003000203cc07583df001206ec007836e8023242c0008455053e062c0d280a2801f14e41ac830f0b760134611400d85660032001c00b1092005484382f9000208341ef800f09c2245c008947501c2013c14f815708b211541fd833b02ca0a640d98003220a34f4019816c8023002c1f1800b07be003c0c581cd09c2212400a8023026623a406580df007604ec2d9809d08aa00b400e81890245003e00780150266037c005830b00020044135803b0b6602741f1828501ca24640e88b5f0315004600780150266002c185884903661a44046801301ca00440e881e90471004ea3a86470a02141c09485cd1c1d0046005830b001e1a44008400f802a002c42490870002003c01d80f5037606940c58c9708b20974008400f8002005409994cf01be002c1858849001e06cc0d581a504ae00b40c586cd00920046843800b10920054805830b05f20004106809104a217141888003220a0152007c26b19da234409d8f548017003c008804300ee004c0c5800b002a18fc073804f08b2115400e800900022114130823911d200ec04e876a8017013c009800f0022010c03b8455003a002a012c01900422b2401c86e320b6284c00fc71b1585002e00582b315924e1a009c00f0022010c1ed823a80230044013800f081a0a7ca3a8ae902f203145778021023e4d9405893dc80230084007840d0002062c00c804f002232b403b810b24864db409293db177d004601086e3081a0004027891908aa055c9458101116a28ec82d82a902e9003e1f080a10002010c0108aef1246013c37b83d7001e062c00c843d02162b8c04f87310f0a20d400f85db1e522b92000c00107c2010c00983df0051000601b8001007603dc72a4001804a011c008804f1f960024009800100f6123424b84e309d6137c6a0805b136e036202dc499006e237c18e4025808e00440a78025009e3f2c2ab8009002600041ec83e300c20dbc1c2805b00ce24c4a5181d313163c0c065406180020f640088025009e3f2c01d8357016a01e403892410d1a262c0c540478022013c7e58557000201841ec8047070a48fc17b40618022013c2ab8001008e0e1491f93f6808f0044000814f009e009401b8967149a27e41094011809e0024012840d0026055c4d4810100221164229948d053e047465686131fd62b349cc812d26c63fdc063878321850046012804f1352055c00480130002011c185836f07f611540328010808f013c4d481571f9600240098001008e0bcc24b8298808f013c4d48009002600049c080250002055c0278fcb0012004403881510791004602789a902ae1a1423480370376084c12b83eb013633e415681c509220042012c04f1f96013c01280090026000401b806b0616011c1ba885514120a741398acd053e0b4a023c04f0aae00940048037008e0182035c04f0aae00940048013006e011c13a885500d5011e182804680d7013c012803714122bcc0358bab084e3b245a68279053e2bba035c0130002010c1ed9475013247d49c340478eba3952012c3df0142044c009802506ea003a012c0a107c217fc05a401380020c1c0cf40118022004c0128196803742cc58040018002006c1878015083e00da00dc01b00da0004023814f07c649048b290290c0a00f4135401b80da04ba000c037000200fc889806d04250006027801b0002138403f80508003006c027806b07c2000404180b5807603dc0994083801223a47e589eb0de6062a000c3e10012013c7e585570c7a0004a35819520da041c910803b126e245c0ab406b8036013c7e5806b022e17fc46f83e5032a174c9ab914d134901ae05a804f00d6028400786f7131e0cec5108bc480d7013c09980df1ea602d400d800911d2020c004804f0266037c7a9803715de32fc4c7835500d6116419d8bc5043609e407f8e18816b006c6ad804f09c2010c03fc9170c8e3f2c88b86cb047d006e01b802900fe006c00a8c8480ff00a46ad805101ce520c93e4029809e00dc50380b500fe00a205ac037003209cc9b18ae901420f841eb8220805305e4010829f15de09e40149475018a17745e2409b8b22462203fc29f28ea17fa03dc9b70795006e00d92c680d7366475a8e8f11b2379a02ecd4f15ea2f92023c04f1545010e06280430dee)))) (q (q (ReplayFast.packedGroup 5 0x10c0278041018a00bc1738d55252a353a013c0931aa9002e0058000804b01443239483039a071423d858d0055002e0168025002a013c079800b123208340f1800302ae32a4013804300a20384072884907be0c2c0e886a1235e046408e832b06722f62013c07728ea0f8c1f083db101e009c0e681c90b1e4c74468402d804a08340fa802c805f002411c8057004d00b6027801503c6000c016804300a221241ef81370d420cac088402d80ee51d41f08026804b00041128024804f030c00c402580c6002c0e9800d004e009417c83e3026e02f4017805c804b003400581d3005a246402781570202074c00c8021021a1b8c350802502f23edc50380bb055100960e9804307b60f841d6832b00ea00940d283ba805b0034086804f0d422dd457183e10085009e00680630016074c01382f907be043c0168137017a2bd4017c207130100b60278b74804f07d40fc800d01be002c0e981e3004e013c0168019021a1a840f7402d8086186431c83db04c207c403a4027803204340278005141a2b042158b108017013c000818b0016001c013400b844a062c37b828328ea0a7c03e80070656047c577800b147900ae3d581ba8053062c021810a80470084574817915de281c46988d72332447c55d81d30c22004a00ec0310199001635085f92442001200dc18b000f013c1ef82f90026008414f801b0dc200a401181d7143222244428a0102c251d4062800714060cac0d640078c1a05842bb886f01661b84144865306fe001c1ce83b305ba1c943b084f309e21deca7c801d01a1008e1ef829f0052006c009947502ba00843708577009e0a24062802301c60a340ed886f0c1a077423787f11ffe0dfc0be81cb0ca20354676811d033207046d880af034219ac19280d703cd008e027802302ba00842bb82f9016600ac2169199223e53dc8f8889d0fe214fc045804500be3ffc38992ab038100ae010889b016605a40ae86e10aee0be41448903156e18340c1818100561fc43fb8fff0eea05f47b2882303820ec4a7c80d123d613cc017402b80420cac846402382ba00842bb802300421b842bb828901c60a340ed860d08de1fc47ff837f02fa06fc0e58651033233b406a40298042006c37080130aee013c144800128ea22c47f280c50d6608e40bf83d90052057401580e3051a072c0f384710ca6182c2e7402b804215dc0114029804215dc0eb802389ae42d49f1401b80262c8c00d800100421b5408d80b3009e284c2bb828911623f9456186b303d608dc0bf81e3145a1d7c867401b82360084591804f1426451457b86d502b202cc2bb8ab1004600ac58c801b1586291408180288037) (ReplayFast.packedGroup 4 0x61068000800f001c008804f006e03cc0048017210a37e400682750376242c107804100160b9c6aa80a726d6282469481271ac1002e17c819d0015005e00381328013002400b82f9067600f40394009802e001c0dd8133002a007400083e3009e03cc1ef80eb0036002408a81d903a606949bd8ac9003d00760d1801705860b14004c007026600540dd82f9003606f40e988e9034a071c0e481a703520f7c09f8009051603ac4c082e9050900260038235009e00dc04b81cf00123b2c00e8e1c803f0064195804b00b2416c00f4017800e009c0998015170237e419d8007026600545c08001041a02a4055809d036603ac4c08041004601dca3a85ef0bee062c00b9179173a06341938ac910d1008e0218179140e0b9c0ac8d4f004600a2013c33b0002002e00381c318fa083409980151bf23e743a487970e821d340dd80f1001601dca3a818b037a23a40d28ac91aaa3b2c0138c6d1c49002e078804302f2281c0ac800b00471bdc14f80228017010c07880070386062c01481a5274e3f7a004cd550436353a003c00700da002a003c007007a002a003c00903a6002c003819e801300640c5800b210e078c00480a1021a068c021804f037606941ef81ee80130894005803f0032062c84381e3001206ec4748391025206940d3875d0346)) (q (ReplayFast.packedGroup 3 0x2e007801e8013013c002804300a2002c14f86f7001a32fc08f80088017010c02880190046006c00880ff01f609dc57780a129022ba2002c00b07c6212400240138026009401b4023805200da003c0071221007e00392ae803b03ac01b401b800e379200bc0f3006d00460038dda8013001c7094005809e0f7c00880190316005c01b8919003600340ab80bd1302002414a801d010a007c18180051591007e61a824b1a662f942138146803b062c13588e910aa04a40d2804905324e6200dc18b0022005c01b8919007a0c1c13588e900a6069c4c0401780de0062008c0071bbd002e0e9801a801337a4003c035000e) (q (ReplayFast.packedGroup 1 0x5c00e800500d2039c04a81330c72055c00180131952001c4078b0b004215bc993400b80160032007c3e100110036004807728ea013c1f080050575) (ReplayFast.packedGroup 0 0x100160054277804f001251d40078cad0346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32555 : (runProg 6 (evenMask 217) (s32555,get4 s32555 0) p32555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u74 Z595 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z604 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z606 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z607 74) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1274,(R (R Z5060 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2339,(R Z5994 u68 68),Z2339,Z2339⟩,⟨(R Z3015 u106 106),(R Z7264 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1526 u22 22),(R (R Z5218 u20 20) u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2514 49),Z6338,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3198,(R Z7643 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z618,(R (R Z4250 u20 20) u84 84),Z618,Z618⟩,⟨Z1834,(R (R Z5288 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2681,(R (R Z6631 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3320,Z7765,Z3320,Z3320⟩⟩,⟨⟨Z934,Z4640,Z934,Z934⟩,⟨Z2003,Z5679,Z2003,Z2003⟩,⟨(R u127 Z2837 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1306,Z5105,Z1306,Z1306⟩,⟨Z2358,Z6066,Z2358,Z2358⟩,⟨(R u127 Z3062 127),(R Z7339 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4163 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1659,(R (R Z5234 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3228 u94 94),(R (R (R Z7671 u40 40) u92 92) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z671,(R Z4396 u106 106),Z671,Z671⟩,⟨Z1896,(R (R Z5308 u20 20) u84 84),Z1896,Z1896⟩,⟨(R u49 Z2713 49),Z6702,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3378,(R (R Z7801 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z1046 u22 22),Z4712,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,Z5749,Z2104,Z2104⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6991 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨Z2378,(R Z6182 u82 82),Z2378,Z2378⟩,⟨Z3108,(R (R Z7446 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4200 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1737,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2568 113),Z6538,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),(R Z7704 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4470,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,Z5532,Z1931,Z1931⟩,⟨Z2756,(R (R Z6761 u68 68) u82 82),Z2756,Z2756⟩,⟨Z3488,(R (R Z7832 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z4773 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2162 u10 10) u44 44),Z5785,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u49 Z2932 49),Z7023,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3686⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z3946 u106 106),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1496 u94 94),(R Z5176 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3152 127),Z7594,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4224 u20 20) u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1789,(R (R Z5269 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2624 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3272 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4564 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1959,(R Z5559 u106 106),Z1959,Z1959⟩,⟨Z2793,(R Z6844 u68 68),Z2793,Z2793⟩,Z3540⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z4820,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5846 u106 106),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2981,(R (R Z7232 u82 82) u92 92),Z2981,Z2981⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1286,(R (R Z5064 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2345,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3023 63),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z251,(R (R Z4123 u20 20) u84 84),Z251,Z251⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5222 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),Z6410,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3203,(R Z7648 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z631 15),Z4336,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1847,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1847,Z1847⟩,⟨Z2690,(R (R Z6642 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3325,(R (R Z7769 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z960,(R Z4658 u106 106),Z960,Z960⟩,⟨(R Z2024 u104 104),Z5704,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z6971 u92 92) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨Z2362,(R (R Z6076 u40 40) u104 104),Z2362,Z2362⟩,⟨Z3073,(R (R Z7355 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u86 Z292 86),Z4174,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5238 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6492 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),(R Z7676 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4417,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1901,(R (R Z5312 u20 20) u84 84),Z1901,Z1901⟩,⟨(R u113 Z2727 113),(R Z6721 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3395,Z7813,Z3395,Z3395⟩⟩,⟨⟨(R u86 Z1053 86),Z4728,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2130 u106 106),Z5756,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2892 88),Z6999,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5150 u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2388,(R (R Z6190 u82 82) u94 94),Z2388,Z2388⟩,⟨(R Z3119 u92 92),(R (R Z7472 u40 40) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4208 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1760 u106 106),(R (R Z5257 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2573 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4492,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1941,Z5538,Z1941,Z1941⟩,⟨Z2767,(R Z6809 u68 68),Z2767,Z2767⟩,⟨Z3495,Z7849,Z3495,Z3495⟩⟩,⟨⟨(R u88 Z1159 88),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2212 u44 44),(R Z5800 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2947 113),Z7036,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3982 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1503,Z5188,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3163 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R Z4230 u20 20) u84 84),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1801,(R (R Z5273 u20 20) u84 84),Z1801,Z1801⟩,⟨(R u113 Z2635 113),Z6586,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3292 127),Z7747,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4588,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1970,Z5577,Z1970,Z1970⟩,⟨(R u86 Z2798 86),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3557⟩,⟨⟨Z1242,Z4855,Z1242,Z1242⟩,⟨Z2300,Z5865,Z2300,Z2300⟩,⟨Z2989,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2989,Z2989⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1290,(R (R Z5068 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2350,(R Z6022 u68 68),Z2350,Z2350⟩,⟨(R u63 Z3031 63),(R Z7282 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4140,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5226 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),Z4352,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1871,Z1871⟩,⟨(R Z2697 u84 84),(R (R Z6647 u40 40) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3341,(R (R Z7780 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z965 u84 84),(R Z4672 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2029,Z5716,Z2029,Z2029⟩,⟨Z2855,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2855,Z2855⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,Z5128,Z1356,Z1356⟩,⟨Z2366,Z6090,Z2366,Z2366⟩,⟨Z3086,(R (R Z7380 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),Z4188,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5243 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R (R (R Z6505 u40 40) u94 94) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),(R Z7684 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z696 u10 10),Z4436,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1918,Z5521,Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,(R (R Z7820 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z1075,Z4757,Z1075,Z1075⟩,⟨Z2135,Z5760,Z2135,Z2135⟩,⟨(R u88 Z2903 88),Z7012,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1456,Z5156,Z1456,Z1456⟩,⟨(R Z2395 u106 106),(R Z6198 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3127 63),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4212 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1765,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z6554,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3264,(R Z7719 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1945 u40 40),(R Z5544 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2778 u22 22),(R (R Z6825 u68 68) u92 92),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3501⟩,⟨⟨Z1181,(R (R Z4781 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u108 Z2223 108),Z5811,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2956 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4016,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1510,(R (R Z5209 u20 20) u84 84),Z1510,Z1510⟩,⟨(R Z2477 u44 44),(R (R Z6268 u40 40) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3177,(R (R Z7633 u92 92) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R Z4238 u20 20) u84 84),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1813,(R (R Z5277 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2652,(R (R Z6602 u40 40) u104 104),Z2652,Z2652⟩,⟨(R u127 Z3296 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4604,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1974 u104 104),(R Z5601 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2808 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3585⟩,⟨⟨Z1257,Z4863,Z1257,Z1257⟩,⟨Z2318,Z5872,Z2318,Z2318⟩,⟨Z2998,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2998,Z2998⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1297,(R (R Z5072 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2354,(R Z6036 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3051 127),(R Z7291 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4152,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1629,(R (R Z5230 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6446,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,(R Z7665 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),Z4372,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1886,(R (R Z5303 u20 20) u84 84),Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3357,Z7793,Z3357,Z3357⟩⟩,⟨⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z2087,(R Z5734 u106 106),Z2087,Z2087⟩,⟨(R Z2880 u40 40),(R Z6981 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5137,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2370,Z6100,Z2370,Z2370⟩,⟨(R Z3096 u44 44),(R Z7426 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4196 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1730,(R (R Z5247 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u49 Z2548 49),(R Z6522 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),(R Z7693 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z706,Z4452,Z706,Z706⟩,⟨Z1923,Z5526,Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,(R (R Z7828 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4769 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2153,(R Z5773 u106 106),Z2153,Z2153⟩,⟨(R u49 Z2920 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3885,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1491,Z5164,Z1491,Z1491⟩,⟨(R Z2400 u106 106),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3138 63),(R Z7584 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4216 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1782,(R (R Z5265 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6564,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3268 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4534,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1955,Z5554,Z1955,Z1955⟩,⟨(R u86 Z2788 86),(R (R Z6838 u68 68) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3521⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z4815,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5824,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2968,(R Z7226 u82 82),Z2968,Z2968⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1519,(R (R Z5213 u20 20) u84 84),Z1519,Z1519⟩,⟨(R (R Z2504 u80 80) u104 104),Z6312,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3194,(R (R Z7639 u92 92) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4245 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1818,(R (R Z5282 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2670 u20 20),Z6616,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3316,Z7757,Z3316,Z3316⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4624 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1989,(R Z5656 u106 106),Z1989,Z1989⟩,⟨(R u63 Z2820 63),(R Z6879 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3595⟩,⟨⟨Z1265,(R Z4884 u106 106),Z1265,Z1265⟩,⟨Z2329,(R Z5978 u68 68),Z2329,Z2329⟩,⟨Z3009,(R Z7255 u82 82),Z3009,Z3009⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1282,(R (R Z5061 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2342,(R Z5998 u68 68),Z2342,Z2342⟩,⟨(R Z3016 u106 106),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5219 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6402 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3199,(R Z7644 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4251 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5289 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2684,(R (R Z6632 u40 40) u104 104),Z2684,Z2684⟩,⟨Z3321,Z7766,Z3321,Z3321⟩⟩,⟨⟨Z935,Z4648,Z935,Z935⟩,⟨Z2015,(R Z5688 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R (R Z6925 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1313 u10 10),Z5106,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2359,Z6068,Z2359,Z2359⟩,⟨(R u127 Z3063 127),(R Z7342 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z288,(R Z4164 u106 106),Z288,Z288⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5235 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3229 u94 94),(R (R (R Z7672 u40 40) u92 92) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z679,Z4400,Z679,Z679⟩,⟨Z1897,(R (R Z5309 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u49 Z2717 49),Z6706,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3380,(R (R Z7802 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z1048 u22 22),Z4716,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2108,Z5751,Z2108,Z2108⟩,⟨(R (R Z2885 u24 24) u40 40),Z6993,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨Z2382,(R Z6184 u82 82),Z2382,Z2382⟩,⟨(R u108 Z3109 108),(R (R Z7461 u40 40) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4202 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1750,(R (R Z5254 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u113 Z2569 113),Z6540,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4476,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,Z5533,Z1932,Z1932⟩,⟨Z2761,(R (R Z6763 u68 68) u82 82),Z2761,Z2761⟩,⟨Z3489,Z7837,Z3489,Z3489⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z4774 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z5788,Z2189,Z2189⟩,⟨(R u113 Z2940 113),Z7026,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3950,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1497 u94 94),(R Z5177 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3153 127),Z7602,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1796,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2632 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3273 63),Z7742,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4568,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1967,(R Z5567 u106 106),Z1967,Z1967⟩,⟨(R u86 Z2794 86),(R Z6846 u68 68),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3542⟩,⟨⟨Z1235,Z4825,Z1235,Z1235⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5848 u106 106),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2982,(R (R Z7234 u82 82) u92 92),Z2982,Z2982⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1287,(R (R Z5065 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2347,(R Z6006 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3024 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z258,(R (R Z4124 u20 20) u84 84),Z258,Z258⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5223 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,(R Z7649 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),Z4340,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 Z1852 108),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2694,(R (R Z6643 u40 40) u104 104),Z2694,Z2694⟩,⟨Z3327,(R (R Z7776 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z961,(R Z4660 u106 106),Z961,Z961⟩,⟨(R Z2025 u104 104),Z5707,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6972 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1343,Z5111,Z1343,Z1343⟩,⟨Z2363,Z6078,Z2363,Z2363⟩,⟨Z3075,(R (R Z7363 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u86 Z293 86),Z4176,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5239 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R Z6494 u94 94),Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R Z7677 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z693 u10 10),Z4419,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1905,Z5430,Z1905,Z1905⟩,⟨(R u113 Z2731 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3397,Z7814,Z3397,Z3397⟩⟩,⟨⟨(R u86 Z1057 86),Z4732,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2131 u106 106),Z5757,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2896,Z7000,Z2896,Z2896⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5152,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2389,(R (R Z6192 u82 82) u94 94),Z2389,Z2389⟩,⟨Z3124,(R (R Z7473 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z349,(R (R Z4209 u20 20) u84 84),Z349,Z349⟩,⟨Z1761,(R (R Z5258 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u113 Z2575 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4496,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1942,Z5541,Z1942,Z1942⟩,⟨(R Z2775 u22 22),(R Z6815 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3496,Z7850,Z3496,Z3496⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z4778 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2214 u44 44),(R Z5801 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2952 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3992,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1504,Z5189,Z1504,Z1504⟩,⟨Z2454,(R Z6232 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3164 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4232 u20 20) u84 84),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1808,(R (R Z5274 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6590,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3293 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4592,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1971 u104 104),Z5580,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u86 Z2799 86),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3561⟩,⟨⟨Z1251,Z4858,Z1251,Z1251⟩,⟨Z2312,Z5869,Z2312,Z2312⟩,⟨Z2990,(R (R Z7244 u82 82) u94 94),Z2990,Z2990⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1292,(R (R Z5069 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2351,(R Z6026 u68 68),Z2351,Z2351⟩,⟨(R u63 Z3037 63),(R Z7287 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4142,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1606,(R (R Z5227 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6426,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,(R Z7659 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4356,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1873,(R (R Z5299 u20 20) u84 84),Z1873,Z1873⟩,⟨(R Z2698 u84 84),(R (R Z6648 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3351,(R (R Z7781 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z966 u84 84),Z4676,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨Z2859,(R Z6978 u92 92),Z2859,Z2859⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1382,(R Z5131 u106 106),Z1382,Z1382⟩,⟨Z2367,Z6092,Z2367,Z2367⟩,⟨(R Z3092 u44 44),(R (R Z7381 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4193 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1712,(R (R Z5244 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3249 127),(R Z7686 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z697 u10 10),Z4440,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1919,Z5522,Z1919,Z1919⟩,⟨(R u113 Z2739 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3455,(R (R Z7821 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4758,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2141,(R Z5769 u106 106),Z2141,Z2141⟩,⟨(R Z2906 u104 104),Z7014,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3882,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1470,(R Z5158 u106 106),Z1470,Z1470⟩,⟨(R Z2396 u106 106),(R Z6200 u82 82),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7576 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4213 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1770,(R (R Z5262 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6556,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),(R Z7727 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4512,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1946 u40 40),Z5547,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2779 u22 22),(R (R Z6828 u68 68) u92 92),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3506⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4782 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2241 u75 75),Z5813,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u113 Z2958 113),(R (R Z7215 u82 82) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1512,(R (R Z5210 u20 20) u84 84),Z1512,Z1512⟩,⟨(R Z2478 u40 40),Z6272,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3182,(R (R Z7634 u92 92) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R Z4239 u20 20) u84 84),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1814,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1814,Z1814⟩,⟨Z2658,(R (R Z6603 u40 40) u104 104),Z2658,Z2658⟩,⟨(R u127 Z3297 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4608,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1975,(R Z5634 u106 106),Z1975,Z1975⟩,⟨(R u63 Z2811 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3587⟩,⟨⟨Z1260,Z4864,Z1260,Z1260⟩,⟨Z2319,(R Z5956 u68 68),Z2319,Z2319⟩,⟨Z3002,(R Z7251 u82 82),Z3002,Z3002⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1299,Z5094,Z1299,Z1299⟩,⟨Z2355,Z6040,Z2355,Z2355⟩,⟨(R u127 Z3056 127),(R Z7292 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4156,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1630 u24 24),(R (R Z5231 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z6450 u92 92) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3225 u94 94),(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4388,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1892,(R (R Z5304 u20 20) u84 84),Z1892,Z1892⟩,⟨(R u49 Z2705 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3359,(R (R Z7797 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z1038,Z4696,Z1038,Z1038⟩,⟨Z2089,(R Z5737 u106 106),Z2089,Z2089⟩,⟨(R Z2881 u24 24),(R Z6982 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3642⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3863,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1393 u75 75),Z5138,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2372,(R Z6172 u82 82),Z2372,Z2372⟩,⟨Z3099,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4197 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1733,(R (R Z5248 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u49 Z2549 49),(R Z6532 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),(R Z7696 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 Z715 74),Z4456,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨Z2750,(R (R Z6755 u68 68) u82 82),Z2750,Z2750⟩,⟨Z3463,(R (R Z7829 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4770 u20 20) u84 84),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2157 u44 44),Z5779,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2921 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3682⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3886,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1492,(R Z5165 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3139 63),(R Z7587 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4218 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1786,(R (R Z5266 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2621 113),Z6566,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),Z7735,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4538,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1956,Z5555,Z1956,Z1956⟩,⟨(R u86 Z2789 86),(R Z6839 u68 68),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3524⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z4816,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5843 u106 106),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2977,(R (R (R Z7227 u82 82) u92 92) u94 94),Z2977,Z2977⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1522 u22 22),(R (R Z5214 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2509 49),Z6314,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3195,(R (R Z7640 u92 92) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4246 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1821,(R (R Z5283 u20 20) u84 84),Z1821,Z1821⟩,⟨(R Z2671 u20 20),Z6618,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3317,Z7758,Z3317,Z3317⟩⟩,⟨⟨(R Z888 u20 20),Z4628,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1999 u40 40),Z5659,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2823 63),(R Z6880 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3596⟩,⟨⟨Z1267,(R Z4885 u106 106),Z1267,Z1267⟩,⟨Z2330,(R (R Z5982 u68 68) u92 92),Z2330,Z2330⟩,⟨(R Z3012 u106 106),(R Z7256 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1283,(R (R Z5062 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2343,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2343,Z2343⟩,⟨(R Z3017 u106 106),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z247,(R (R Z4121 u20 20) u84 84),Z247,Z247⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5220 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6404 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4252 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5290 u20 20) u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2685,(R (R Z6639 u40 40) u104 104),Z2685,Z2685⟩,⟨Z3322,Z7767,Z3322,Z3322⟩⟩,⟨⟨(R Z940 u20 20),(R Z4652 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,(R Z5689 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R (R Z6939 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u74 Z1324 74),(R Z5108 u106 106),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2360,(R (R Z6074 u40 40) u104 104),Z2360,Z2360⟩,⟨Z3068,(R Z7343 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u86 Z289 86),Z4168,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5236 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3232 63),(R Z7674 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z685,Z4404,Z685,Z685⟩,⟨Z1899,(R (R Z5310 u20 20) u84 84),Z1899,Z1899⟩,⟨(R u49 Z2718 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3392,Z7804,Z3392,Z3392⟩⟩,⟨⟨(R u86 Z1051 86),Z4720,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2109,(R Z5754 u106 106),Z2109,Z2109⟩,⟨Z2886,(R (R Z6994 u40 40) u104 104),Z2886,Z2886⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5147,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2383,(R (R Z6186 u82 82) u92 92),Z2383,Z2383⟩,⟨(R u108 Z3111 108),(R (R Z7470 u40 40) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4204 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1751,(R (R Z5255 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2570 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R Z7711 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4480,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,(R Z5535 u106 106),Z1933,Z1933⟩,⟨Z2764,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2764,Z2764⟩,⟨Z3491,Z7839,Z3491,Z3491⟩⟩,⟨⟨(R u88 Z1156 88),(R (R Z4775 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2203,(R Z5797 u106 106),Z2203,Z2203⟩,⟨(R u113 Z2943 113),Z7032,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3697⟩⟩,⟨⟨⟨Z194,Z3954,Z194,Z194⟩,⟨Z1499,Z5183,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3154 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1797,(R (R Z5271 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u113 Z2633 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3274 63),Z7744,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z811,Z4572,Z811,Z811⟩,⟨Z1968,(R Z5568 u106 106),Z1968,Z1968⟩,⟨(R u86 Z2795 86),(R Z6847 u68 68),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3543⟩,⟨⟨Z1236,Z4849,Z1236,Z1236⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5849 u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z2984,(R (R Z7235 u82 82) u92 92),Z2984,Z2984⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1288,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1288,Z1288⟩,⟨Z2348,(R Z6014 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3025 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z260,Z4132,Z260,Z260⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5224 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6414,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3209,(R Z7650 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z645 79),(R Z4344 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 Z1858 108),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2695 u84 84),(R (R Z6644 u40 40) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3328,(R (R Z7778 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z962,(R Z4664 u106 106),Z962,Z962⟩,⟨(R Z2027 u104 104),Z5708,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6973 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1345,Z5114,Z1345,Z1345⟩,⟨Z2364,Z6080,Z2364,Z2364⟩,⟨Z3080,(R (R Z7370 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z295,Z4180,Z295,Z295⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6496 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R Z7682 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4420,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1906,Z5464,Z1906,Z1906⟩,⟨(R u113 Z2732 113),(R Z6727 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3399,Z7817,Z3399,Z3399⟩⟩,⟨⟨(R u86 Z1058 86),(R (R Z4751 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2133 u106 106),Z5758,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2898 88),(R (R Z7002 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1447,Z5153,Z1447,Z1447⟩,⟨Z2390,(R Z6194 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3125 63),Z7485,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z353,(R (R Z4210 u20 20) u84 84),Z353,Z353⟩,⟨(R Z1762 u106 106),(R (R Z5259 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2593 u82 82),Z6546,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3262 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4498,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,Z5542,Z1943,Z1943⟩,⟨(R Z2776 u22 22),(R (R (R Z6818 u68 68) u92 92) u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3498,Z7851,Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z4779 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2217 108),Z5807,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2953 113),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4000,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1506,Z5192,Z1506,Z1506⟩,⟨(R (R Z2475 u40 40) u44 44),Z6256,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3165 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4234 u20 20) u84 84),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1809,(R (R Z5275 u20 20) u84 84),Z1809,Z1809⟩,⟨Z2645,Z6598,Z2645,Z2645⟩,⟨(R u127 Z3294 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1972 u104 104),Z5583,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2800,(R (R (R Z6865 u40 40) u68 68) u104 104),Z2800,Z2800⟩,Z3566⟩,⟨⟨Z1254,Z4859,Z1254,Z1254⟩,⟨Z2313,Z5870,Z2313,Z2313⟩,⟨Z2992,(R (R Z7247 u82 82) u94 94),Z2992,Z2992⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1293,(R (R Z5070 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2352,(R Z6028 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3045 127),(R Z7289 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4144,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1619,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1619,Z1619⟩,⟨(R u113 Z2529 113),Z6434,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3217,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z656 79),Z4360,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1874,(R (R Z5300 u20 20) u84 84),Z1874,Z1874⟩,⟨(R Z2699 u84 84),(R (R Z6649 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3352,Z7783,Z3352,Z3352⟩⟩,⟨⟨(R Z967 u84 84),Z4680,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2084,(R Z5725 u106 106),Z2084,Z2084⟩,⟨Z2860,(R Z6979 u92 92),Z2860,Z2860⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5134,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2368,Z6096,Z2368,Z2368⟩,⟨Z3093,(R (R Z7382 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4194 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1723,(R (R Z5245 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u49 Z2546 49),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),(R Z7687 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4444 u106 106),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1920,Z5523,Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,(R (R Z7822 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z4761 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2142,(R Z5770 u106 106),Z2142,Z2142⟩,⟨Z2912,Z7015,Z2912,Z2912⟩,Z3675⟩⟩,⟨⟨⟨Z148,Z3883,Z148,Z148⟩,⟨Z1471,Z5160,Z1471,Z1471⟩,⟨(R Z2397 u106 106),(R Z6202 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3136 63),(R Z7577 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4214 u20 20) u84 84),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1773,(R (R Z5263 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u49 Z2598 49),Z6558,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),(R Z7729 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4525 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1948 u40 40),Z5550,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2781,(R (R (R (R Z6832 u40 40) u68 68) u94 94) u104 104),Z2781,Z2781⟩,Z3517⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4783 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 Z2274 108),Z5816,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2965,(R (R Z7216 u82 82) u94 94),Z2965,Z2965⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4024 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1513,(R (R Z5211 u20 20) u84 84),Z1513,Z1513⟩,⟨(R (R Z2479 u40 40) u44 44),Z6292,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3186,(R (R (R (R Z7636 u40 40) u92 92) u94 94) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4240 u20 20) u84 84),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1815,(R (R Z5279 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2664,(R (R Z6604 u40 40) u104 104),Z2664,Z2664⟩,⟨(R u127 Z3298 127),Z7755,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z4612,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1976 u104 104),Z5653,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6870 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3589⟩,⟨⟨Z1262,Z4866,Z1262,Z1262⟩,⟨Z2326,(R (R Z5962 u68 68) u82 82),Z2326,Z2326⟩,⟨Z3004,(R Z7253 u82 82),Z3004,Z3004⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1301,Z5103,Z1301,Z1301⟩,⟨Z2356,Z6062,Z2356,Z2356⟩,⟨(R u127 Z3057 127),(R (R Z7332 u92 92) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4160,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1631 u24 24),(R (R Z5232 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2533 113),(R (R Z6452 u92 92) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3226 u94 94),(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4393 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,(R (R Z5305 u20 20) u84 84),Z1893,Z1893⟩,⟨(R u49 Z2706 49),Z6662,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3372,(R (R Z7799 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z1044 u22 22),Z4700,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2099,Z5743,Z2099,Z2099⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6985 u40 40) u94 94) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1395,Z5139,Z1395,Z1395⟩,⟨Z2376,(R Z6174 u82 82),Z2376,Z2376⟩,⟨(R u108 Z3100 108),(R Z7432 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4198 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1735,(R (R Z5249 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2550 49),Z6534,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4460,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1929,Z5528,Z1929,Z1929⟩,⟨Z2753,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2753,Z2753⟩,⟨Z3465,(R (R Z7830 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z1129,(R (R Z4771 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R Z2158 u10 10) u44 44),Z5782,(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,⟨(R u49 Z2927 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3683⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3907 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1494 u94 94),(R Z5173 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3140 63),Z7588,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4220 u20 20) u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1787,(R (R Z5267 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2622 113),Z6568,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3270 63),Z7737,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4550,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1957,Z5556,Z1957,Z1957⟩,⟨Z2790,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2790,Z2790⟩,Z3536⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z4817,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 Z2285 108),(R Z5844 u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2978,(R (R Z7228 u82 82) u92 92),Z2978,Z2978⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1524 u22 22),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2510 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3196,(R (R Z7641 u92 92) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4247 u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1822,(R (R Z5284 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2678,Z6628,Z2678,Z2678⟩,⟨Z3318,Z7763,Z3318,Z3318⟩⟩,⟨⟨(R Z889 u22 22),Z4632,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2001 u40 40),Z5662,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2826 63),(R (R Z6906 u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3602⟩,⟨⟨Z1268,(R (R Z5058 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2331,(R (R Z5986 u68 68) u94 94),Z2331,Z2331⟩,⟨Z3013,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3013,Z3013⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1285,(R (R Z5063 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2344,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2344,Z2344⟩,⟨Z3018,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z249,(R (R Z4122 u20 20) u84 84),Z249,Z249⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5221 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2519 49),(R Z6408 u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3201,(R Z7646 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),Z4320,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u108 Z1846 108),(R (R Z5291 u20 20) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2687,(R (R Z6640 u40 40) u104 104),Z2687,Z2687⟩,⟨Z3324,Z7768,Z3324,Z3324⟩⟩,⟨⟨(R Z941 u20 20),(R Z4656 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2019,(R Z5692 u106 106),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z6964 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5109,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2361,(R (R Z6075 u40 40) u104 104),Z2361,Z2361⟩,⟨Z3071,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z290 86),Z4172,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5237 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6482 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R Z7675 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,Z4408,Z691,Z691⟩,⟨Z1900,(R (R Z5311 u20 20) u84 84),Z1900,Z1900⟩,⟨(R u49 Z2719 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3393,Z7807,Z3393,Z3393⟩⟩,⟨⟨(R u86 Z1052 86),Z4724,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,Z5755,Z2122,Z2122⟩,⟨(R u88 Z2889 88),Z6997,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1416 u20 20),Z5148,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2384,(R (R Z6188 u82 82) u92 92),Z2384,Z2384⟩,⟨(R u108 Z3114 108),(R (R Z7471 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4206 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1759 u106 106),(R (R Z5256 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2572 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4484,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,Z5536,Z1934,Z1934⟩,⟨Z2765,(R Z6808 u68 68),Z2765,Z2765⟩,⟨Z3493,Z7841,Z3493,Z3493⟩⟩,⟨⟨(R u88 Z1158 88),(R (R Z4776 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2210 u44 44),(R Z5798 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2946 113),Z7033,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3980,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1501,Z5186,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3162 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1798,(R (R Z5272 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3291 127),Z7746,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4576,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1969,(R Z5571 u106 106),Z1969,Z1969⟩,⟨(R u86 Z2797 86),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3553⟩,⟨⟨Z1239,(R Z4852 u106 106),Z1239,Z1239⟩,⟨Z2295,(R Z5852 u106 106),Z2295,Z2295⟩,⟨Z2987,(R (R Z7237 u82 82) u92 92),Z2987,Z2987⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1289,(R (R Z5067 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2349,(R Z6018 u68 68),Z2349,Z2349⟩,⟨(R u63 Z3030 63),(R Z7279 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z262,Z4136,Z262,Z262⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5225 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3211,(R Z7651 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R Z5296 u20 20) u84 84) u106 106),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2696 u84 84),(R (R Z6646 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3335,(R (R Z7779 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z964 u84 84),(R Z4668 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2028 u104 104),Z5715,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6974 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨Z2365,Z6088,Z2365,Z2365⟩,⟨Z3084,(R (R Z7379 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5242 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6498 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),(R Z7683 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4424,Z695,Z695⟩,⟨Z1911,Z5509,Z1911,Z1911⟩,⟨(R u113 Z2733 113),(R Z6729 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3451,(R (R Z7819 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z1063,Z4754,Z1063,Z1063⟩,⟨(R Z2134 u106 106),Z5759,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2900 88),(R (R Z7009 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1452,Z5155,Z1452,Z1452⟩,⟨Z2394,(R Z6196 u82 82),Z2394,Z2394⟩,⟨(R u63 Z3126 63),(R (R Z7567 u92 92) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4211 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1763 u106 106),(R (R Z5260 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,Z6548,Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4500,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,Z5543,Z1944,Z1944⟩,⟨(R Z2777 u22 22),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3500⟩,⟨⟨Z1167,(R (R Z4780 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u108 Z2218 108),Z5810,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2955 113),(R Z7194 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4004,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1507,(R (R Z5208 u20 20) u84 84),Z1507,Z1507⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6266 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3166 127),Z7629,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R (R Z4236 u20 20) u84 84),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1812,(R (R Z5276 u20 20) u84 84),Z1812,Z1812⟩,⟨Z2647,Z6600,Z2647,Z2647⟩,⟨(R u127 Z3295 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4600,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1973 u104 104),Z5589,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2806,(R (R (R Z6866 u40 40) u68 68) u104 104),Z2806,Z2806⟩,Z3582⟩,⟨⟨Z1256,Z4862,Z1256,Z1256⟩,⟨Z2317,Z5871,Z2317,Z2317⟩,⟨Z2995,(R Z7248 u82 82),Z2995,Z2995⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1295,(R (R Z5071 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2353,(R Z6034 u82 82),Z2353,Z2353⟩,⟨(R u127 Z3049 127),(R Z7290 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4146,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1628 u24 24),(R (R Z5229 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),Z6438,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3220,(R Z7663 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),Z4368,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1885,(R (R Z5301 u20 20) u84 84),Z1885,Z1885⟩,⟨Z2700,(R (R Z6650 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3353,Z7786,Z3353,Z3353⟩⟩,⟨⟨Z969,Z4684,Z969,Z969⟩,⟨Z2086,(R Z5733 u106 106),Z2086,Z2086⟩,⟨Z2870,(R Z6980 u92 92),Z2870,Z2870⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5136,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2369,Z6098,Z2369,Z2369⟩,⟨(R Z3094 u44 44),Z7394,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4195 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1729,(R (R Z5246 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2547 49),(R Z6510 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4448,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1922,(R Z5525 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2744 113),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,(R (R Z7827 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u86 Z1112 86),Z4767,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2144,(R Z5772 u106 106),Z2144,Z2144⟩,⟨(R u49 Z2914 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3677⟩⟩,⟨⟨⟨Z154,Z3884,Z154,Z154⟩,⟨Z1490,Z5161,Z1490,Z1490⟩,⟨(R Z2399 u106 106),(R Z6204 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3137 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z406,(R (R Z4215 u20 20) u84 84),Z406,Z406⟩,⟨Z1774,(R (R Z5264 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u49 Z2609 49),Z6562,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3267 63),Z7733,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R Z4527 u106 106),(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R Z1950 u40 40),(R Z5552 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u86 Z2783 86),(R (R Z6835 u68 68) u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3519⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z4814,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5818 u106 106),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2966,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2966,Z2966⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4028,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1516,(R (R Z5212 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u108 Z2492 108),Z6310,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3192,(R (R Z7637 u92 92) u94 94),Z3192,Z3192⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R (R Z4242 u20 20) u84 84),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1817,(R (R Z5281 u20 20) u84 84),Z1817,Z1817⟩,⟨(R Z2669 u20 20),Z6608,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u127 Z3300 127),Z7756,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z4620,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1977,Z5654,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R Z6873 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3591⟩,⟨⟨Z1264,Z4867,Z1264,Z1264⟩,⟨Z2327,(R Z5970 u68 68),Z2327,Z2327⟩,⟨Z3006,(R Z7254 u82 82),Z3006,Z3006⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1303,Z5104,Z1303,Z1303⟩,⟨Z2357,Z6064,Z2357,Z2357⟩,⟨(R u127 Z3061 127),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4161 u106 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R Z5233 u20 20) u84 84),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2534 113),(R Z6458 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3227 u94 94),(R (R (R Z7670 u40 40) u92 92) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z669,(R Z4395 u106 106),Z669,Z669⟩,⟨Z1894,(R (R Z5307 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u49 Z2707 49),Z6666,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3375,(R (R Z7800 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z1045 u22 22),Z4708,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2102,Z5747,Z2102,Z2102⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6986 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3866,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1398,(R Z5141 u106 106),Z1398,Z1398⟩,⟨Z2377,(R Z6176 u82 82),Z2377,Z2377⟩,⟨(R u108 Z3105 108),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4199 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1736,(R (R Z5250 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2551 49),Z6536,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3255 127),(R Z7701 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1930,Z5531,Z1930,Z1930⟩,⟨Z2755,(R (R Z6758 u68 68) u82 82),Z2755,Z2755⟩,⟨Z3467,(R (R Z7831 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z1151 u24 24),(R (R Z4772 u20 20) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2159 u10 10) u44 44),Z5784,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u49 Z2930 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3938,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1495 u94 94),(R Z5174 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3151 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4222 u20 20) u84 84),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1788,(R (R Z5268 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2623 113),Z6570,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3271 63),Z7740,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4556,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1958,Z5558,Z1958,Z1958⟩,⟨(R u86 Z2792 86),(R Z6842 u68 68),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3538⟩,⟨⟨(R u88 Z1228 88),(R Z4819 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5845 u106 106),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2979,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z2979,Z2979⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1525 u22 22),(R (R Z5217 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2512 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3197,(R (R Z7642 u92 92) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4248 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1828,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1828,Z1828⟩,⟨Z2679,(R (R Z6630 u40 40) u104 104),Z2679,Z2679⟩,⟨Z3319,Z7764,Z3319,Z3319⟩⟩,⟨⟨Z917,Z4636,Z917,Z917⟩,⟨(R Z2002 u40 40),Z5671,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6907 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3613⟩,⟨⟨Z1273,(R (R Z5059 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2338,(R Z5990 u68 68),Z2338,Z2338⟩,⟨(R Z3014 u106 106),(R Z7262 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32555 ok32555)
