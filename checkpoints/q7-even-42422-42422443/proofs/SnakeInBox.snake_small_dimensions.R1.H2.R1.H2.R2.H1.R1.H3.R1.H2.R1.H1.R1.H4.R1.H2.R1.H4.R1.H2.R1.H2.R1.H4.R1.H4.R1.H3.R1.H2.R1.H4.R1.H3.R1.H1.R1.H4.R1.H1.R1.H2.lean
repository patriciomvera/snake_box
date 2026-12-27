import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s18656 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495694376) (lf 90117) (lf 90117)) (node (lf 134152768077972) (lf 127558314950744) (lf 134152768077972) (lf 134152768077972)) (node (lf 136355549880550) (lf 1044936275599523896) (lf 136355549880550) (lf 136355549880550)) (lf 3473755)) (node (node (lf 13892706439) (lf 9298276011418640646208) (lf 13892706439) (lf 13892706439)) (node (lf 11806492703664705568800) (lf 1098953083654209544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986667575) (lf 1098999263142838360) (lf 7986667575) (lf 7986667575)) (lf 8855121781696298680336)) (node (node (lf 101715631349897) (lf 111063492804620) (lf 101715631349897) (lf 101715631349897)) (node (lf 1513271053890732104) (lf 134148203937804) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 1007711) (lf 7600761203478323494936)) (node (node (lf 2214830097) (lf 1004423675128807474) (lf 2214830097) (lf 2214830097)) (node (lf 9224371956382669815962) (lf 909818389160493094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391773) (lf 9150404801462079504412))) (node (node (node (lf 1543577607) (lf 864791190456238134) (lf 1543577607) (lf 1543577607)) (node (lf 35737953558553) (lf 1099005867393450088) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449960495) (lf 9003056044246666379320) (lf 7449960495) (lf 7449960495)) (lf 3342691)) (node (node (lf 14161240211) (lf 131948912312392) (lf 14161240211) (lf 14161240211)) (node (lf 117661570228358) (lf 81367887151116) (lf 117661570228358) (lf 117661570228358)) (lf 113643749955258445950812216) (lf 1080943082922639376)) (node (node (lf 12550627467) (lf 105013293056020) (lf 12550627467) (lf 12550627467)) (node (lf 133605361377491) (lf 945837291111530516) (lf 133605361377491) (lf 133605361377491)) (lf 1958111) (lf 7084369463003828371480)) (node (node (lf 352291) (lf 111063492804668) (lf 352291) (lf 352291)) (node (lf 1826911) (lf 1044936275599491114) (lf 1826911) (lf 1826911)) (lf 3326259) (lf 981870486714122268))) (node (node (node (lf 40134926016521) (lf 864793387868880954) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711688377) (lf 8559955857719852957704) (lf 16711688377) (lf 16711688377)) (node (lf 17248952553) (lf 115455969345596) (lf 17248952553) (lf 17248952553)) (lf 3228021)) (node (node (lf 1253525) (lf 9150566962934502342742) (lf 1253525) (lf 1253525)) (node (lf 12175328519692063694914) (lf 990889780730806284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8389615707) (lf 7600923328666862616592)) (node (node (lf 121506572230805) (lf 860285396503117862) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211661586583) (lf 828743699323617300) (lf 118211661586583) (lf 118211661586583)) (lf 17249050817) (lf 981868287690866712)) (node (node (lf 1333122668064743462) (lf 108858027212870) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 942187) (lf 1099005860212703274) (lf 942187) (lf 942187)) (lf 3162439) (lf 95663954444328))) (node (node (node (lf 111061010333835) (lf 927847081589669952) (lf 111061010333835) (lf 111061010333835)) (node (lf 68723839311901) (lf 9002812823478508863496) (lf 68723839311901) (lf 68723839311901)) (node (lf 13724936103172250681444) (lf 9002956972751445442630) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539325)) (node (node (lf 14429642887) (lf 1004393985495842824) (lf 14429642887) (lf 14429642887)) (node (lf 131405532717255) (lf 134148203708428) (lf 131405532717255) (lf 131405532717255)) (lf 70926889558125) (lf 9150512881256066826256)) (node (node (lf 1319063) (lf 14965768234) (lf 1319063) (lf 1319063)) (node (lf 12691900407449987498056) (lf 7748542319452104507412) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293449) (lf 9150666008041444212760)) (node (node (lf 1466419) (lf 111057922941002) (lf 1466419) (lf 1466419)) (node (lf 15638257863) (lf 9002902918560800620594) (lf 15638257863) (lf 15638257863)) (lf 3293521) (lf 1135012667535654952)))) (node (node (node (node (lf 155655) (lf 1135043453861691432) (lf 155655) (lf 155655)) (node (lf 93696104730989123407757334) (lf 134153237332056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315742795) (lf 8560181064089500958776) (lf 7315742795) (lf 7315742795)) (lf 3244381)) (node (node (lf 1140957193) (lf 1080977167783411784) (lf 1140957193) (lf 1140957193)) (node (lf 680003) (lf 9002956938666584981512) (lf 680003) (lf 680003)) (node (lf 16712130743) (lf 1044956067077619804) (lf 16712130743) (lf 16712130743)) (lf 7084252365015470014480)) (node (node (lf 828746454143238280) (lf 6376062988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728595) (lf 127550597431308) (lf 1728595) (lf 1728595)) (lf 2105595) (lf 9150287705672744402968)) (node (node (lf 4362346521) (lf 1099000916571226162) (lf 4362346521) (lf 4362346521)) (node (lf 68725718605853) (lf 1098969576328626214) (lf 68725718605853) (lf 68725718605853)) (lf 3408159) (lf 837755299040804892))) (node (node (node (lf 9597689991) (lf 927841584031531062) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136281) (lf 828737101985054728) (lf 66524279136281) (lf 66524279136281)) (node (lf 16175194319) (lf 108857557303356) (lf 16175194319) (lf 16175194319)) (lf 3309929)) (node (node (lf 15944596496389) (lf 1135039055815114824) (lf 15944596496389) (lf 15944596496389)) (node (lf 5973286983) (lf 91263491948556) (lf 5973286983) (lf 5973286983)) (lf 136905775554793) (lf 783705506442493968)) (node (node (lf 15944730714125) (lf 945860935041040404) (lf 15944730714125) (lf 15944730714125)) (node (lf 2007251) (lf 81371108556820) (lf 2007251) (lf 2007251)) (lf 2105473) (lf 9150404799263056248856)) (node (node (lf 56628003282983) (lf 6376063036) (lf 56628003282983) (lf 56628003282983)) (node (lf 778319) (lf 120952453562410) (lf 778319) (lf 778319)) (lf 3359035) (lf 1134992876326420508))) (node (node (node (lf 79791760605864921497911300) (lf 9298023806540972556346) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1531963) (lf 8117315064743311228936) (lf 1531963) (lf 1531963)) (node (lf 8255332435) (lf 7248478268) (lf 8255332435) (lf 8255332435)) (lf 3375481)) (node (node (lf 3691192343) (lf 9150666042126304673878) (lf 3691192343) (lf 3691192343)) (node (lf 15772278987) (lf 101159096745996) (lf 15772278987) (lf 15772278987)) (lf 16980599019) (lf 9298023783451228373008)) (node (node (lf 990879889489084564) (lf 105014501015590) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1108007568553853078) (lf 8560117993903508357140) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1157563659344281792) (lf 1134990677303164952)) (node (node (lf 10994736881380117200906) (lf 1044943972181205062) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1990891) (lf 828760193877082162) (lf 1990891) (lf 1990891)) (lf 3293511) (lf 1080963973643681832))) (node (node (node (lf 1206973497100812292) (lf 1116998268757803072) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 516155) (lf 828737104132898824) (lf 516155) (lf 516155)) (node (lf 1675407238955417700) (lf 8560280150977884684358) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3539327)) (node (node (lf 48932092846103) (lf 1004411577682149384) (lf 48932092846103) (lf 48932092846103)) (node (lf 1071978770998050958) (lf 1044943972181000204) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68726792364093) (lf 981863890047156240)) (node (node (lf 1269911) (lf 122610311200810) (lf 1269911) (lf 1269911)) (node (lf 51133398278219) (lf 945837291514511380) (lf 51133398278219) (lf 51133398278219)) (lf 3260685) (lf 85766739132444)) (node (node (lf 12282388627) (lf 122609640079442) (lf 12282388627) (lf 12282388627)) (node (lf 16577781959) (lf 945853785531105330) (lf 16577781959) (lf 16577781959)) (lf 3277139) (lf 131948912115752)))) (node (node (node (node (lf 1204359) (lf 927837185985019950) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 1044957723861254236) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846250187) (lf 945857084065988664) (lf 16846250187) (lf 16846250187)) (lf 3375457)) (node (node (lf 87970662170760) (lf 117654187327560) (lf 87970662170760) (lf 87970662170760)) (node (lf 98531217821735768226848834) (lf 1098953083654438920) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16577781943) (lf 8855139796094808195088)) (node (node (lf 3959660571) (lf 127558314950668) (lf 3959660571) (lf 3959660571)) (node (lf 12470404365078690807826) (lf 747678906030800916) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105535) (lf 83567715876888)) (node (node (lf 6510092321) (lf 105015709204536) (lf 6510092321) (lf 6510092321)) (node (lf 1567320846489067548) (lf 8560280133385698639910) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3162411) (lf 864776895194464284))) (node (node (node (lf 13355835527) (lf 1116992771199664182) (lf 13355835527) (lf 13355835527)) (node (lf 66524279021593) (lf 1044909887320064008) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911055) (lf 1098987168514752572) (lf 16040911055) (lf 16040911055)) (lf 3260781)) (node (node (lf 1243006692703223812) (lf 9150548944137946316878) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 48933166964745) (lf 111055640805388) (lf 48933166964745) (lf 48933166964745)) (lf 141303956185273) (lf 7600878292670588829712)) (node (node (lf 51129237020685) (lf 1004423673115541524) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810581) (lf 7305712375291212873748) (lf 1810581) (lf 1810581)) (lf 8658034801) (lf 864774696171208728)) (node (node (lf 100067236438150) (lf 127550328660028) (lf 100067236438150) (lf 100067236438150)) (node (lf 6510321753) (lf 1098987168514752554) (lf 6510321753) (lf 6510321753)) (lf 3326269) (lf 981870487116922908))) (node (node (node (lf 9664798854) (lf 1080966172667084858) (lf 9664798854) (lf 9664798854)) (node (lf 138001260109979) (lf 1044909887320309768) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443662547) (lf 1098999263142838332) (lf 16443662547) (lf 16443662547)) (lf 3473785)) (node (node (lf 5838921751) (lf 1135026961187078234) (lf 5838921751) (lf 5838921751)) (node (lf 1053962173398212746) (lf 101162317971468) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16846315707) (lf 79171280240656)) (node (node (lf 270363) (lf 1004423674323501094) (lf 270363) (lf 270363)) (node (lf 53332287348761) (lf 945837291111677972) (lf 53332287348761) (lf 53332287348761)) (lf 3227907) (lf 8855401009271242670104)) (node (node (lf 1071961176664227982) (lf 1098987168514957382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852630117) (lf 945853783786094642) (lf 7852630117) (lf 7852630117)) (lf 3195211) (lf 102259413696552))) (node (node (node (lf 3154255887) (lf 963875879816708160) (lf 3154255887) (lf 3154255887)) (node (lf 1564859) (lf 9002839845076273135624) (lf 1564859) (lf 1564859)) (node (lf 2007283) (lf 945866979670638666) (lf 2007283) (lf 2007283)) (lf 85766739091484)) (node (node (lf 31338296188937) (lf 1004423672310235144) (lf 31338296188937) (lf 31338296188937)) (node (lf 5302198289) (lf 111056580591628) (lf 5302198289) (lf 5302198289)) (lf 1153060609606975708) (lf 1116971880478933008)) (node (node (lf 1237135) (lf 134155384815658) (lf 1237135) (lf 1237135)) (node (lf 138003407855819) (lf 1098959680724205588) (lf 138003407855819) (lf 138003407855819)) (lf 3490065) (lf 1116978477548240924)) (node (node (lf 1089973376620322962) (lf 115455969452114) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66528037642313) (lf 8560280139982768406578) (lf 66528037642313) (lf 66528037642313)) (lf 3424599) (lf 1080977167783411752)))) (node (node (node (node (lf 1409359877) (lf 1135002771931070510) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 1098999263142862940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1639378441600868458) (lf 8560280143281303289912) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3514795)) (node (node (lf 5570207763) (lf 119853210615880) (lf 5570207763) (lf 5570207763)) (node (lf 127008023109831) (lf 1098953083654602760) (lf 127008023109831) (lf 127008023109831)) (lf 66528306077753) (lf 864770297587630096)) (node (node (lf 12550643867) (lf 860278798225293332) (lf 12550643867) (lf 12550643867)) (node (lf 16309215443) (lf 801722100888190996) (lf 16309215443) (lf 16309215443)) (lf 2056383) (lf 1116976278524985368)) (node (node (lf 10805780625) (lf 1098979471933562936) (lf 10805780625) (lf 10805780625)) (node (lf 14832853149) (lf 101159096746026) (lf 14832853149) (lf 14832853149)) (lf 3359023) (lf 9150449837458353291292))) (node (node (node (lf 7305658333200028598407) (lf 981884780768084022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106115288719513) (lf 6567707497755597504520) (lf 106115288719513) (lf 106115288719513)) (node (lf 7584211049) (lf 111057922768956) (lf 7584211049) (lf 7584211049)) (lf 3457393)) (node (node (lf 10268876947) (lf 1135020364117311566) (lf 10268876947) (lf 10268876947)) (node (lf 7047028745) (lf 97860561813516) (lf 7047028745) (lf 7047028745)) (lf 1121531563521933496) (lf 7084387473004291375120)) (node (node (lf 85837127663781805736280084) (lf 1098983322371915796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48934106587159) (lf 8117369114535909539860) (lf 48934106587159) (lf 48934106587159)) (lf 8657969217) (lf 9150449835259330035736)) (node (node (lf 31338833174537) (lf 14966161468) (lf 31338833174537) (lf 31338833174537)) (node (lf 876645) (lf 1098993765584617514) (lf 876645) (lf 876645)) (lf 3440961) (lf 1134992876326617116))) (node (node (node (lf 2885787659) (lf 9298140900131284402234) (lf 2885787659) (lf 2885787659)) (node (lf 137451705688218) (lf 7748434226463977652232) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846315699) (lf 7748542346939895201862) (lf 16846315699) (lf 16846315699)) (lf 3219847)) (node (node (lf 14429659287) (lf 1135043453861691488) (lf 14429659287) (lf 14429659287)) (node (lf 5302214727) (lf 5906071564) (lf 5302214727) (lf 5302214727)) (lf 9298289549712696230074) (lf 7896134284241535614992)) (node (node (lf 188431) (lf 1098983323579875366) (lf 188431) (lf 188431)) (node (lf 66526963769417) (lf 1098959680723976212) (lf 66526963769417) (lf 66526963769417)) (lf 3318163) (lf 9298140881439586730008)) (node (node (lf 1581201) (lf 111057050468426) (lf 1581201) (lf 1581201)) (node (lf 7047274535) (lf 97863783120946) (lf 7047274535) (lf 7047274535)) (lf 3178833) (lf 105557948629032))) (node (node (node (lf 13892722831) (lf 1116998268757999680) (lf 13892722831) (lf 13892722831)) (node (lf 11806208975238779568160) (lf 74772696760328) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2072821) (lf 1044946171472969802) (lf 2072821) (lf 2072821)) (lf 684626310882066448)) (node (node (lf 84628054252200188107210760) (lf 1099000913752653832) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7584096329) (lf 1098993765584617484) (lf 7584096329) (lf 7584096329)) (lf 139105000128732) (lf 6715317487938654404632)) (node (node (lf 1826959) (lf 1004411580500721714) (lf 1826959) (lf 1826959)) (node (lf 9224371956933029675210) (lf 9003056024455457079316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461) (lf 9297942725255005323292)) (node (node (lf 16443138197) (lf 120959097602136) (lf 16443138197) (lf 16443138197)) (node (lf 108807751488355205487820872) (lf 1098976173398786098) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227993) (lf 119853210615848))))) (node (node (node (node (node (lf 155653) (lf 138546787385384) (lf 155653) (lf 155653)) (node (lf 1499191) (lf 12818677848) (lf 1499191) (lf 1499191)) (node (lf 16108036326) (lf 101162318004280) (lf 16108036326) (lf 16108036326)) (lf 3490139)) (node (node (lf 13892968591) (lf 963883575726948424) (lf 13892968591) (lf 13892968591)) (node (lf 1153027620231119008) (lf 8117459179931387346952) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712130803) (lf 127550597431384) (lf 16712130803) (lf 16712130803)) (lf 9150269686876188377104)) (node (node (lf 6789122479188201341064) (lf 115461539381260) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1513262256589701136) (lf 1044956066809085964) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 974943) (lf 7895909108658213191704)) (node (node (lf 4362346525) (lf 1044957721042681906) (lf 4362346525) (lf 4362346525)) (node (lf 1810525) (lf 91265371176998) (lf 1810525) (lf 1810525)) (lf 3490077) (lf 9297978754052024352796))) (node (node (node (lf 2617319431) (lf 8855301946572114755638) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023607) (lf 134148204101727) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449731119) (lf 1098979471933669432) (lf 7449731119) (lf 7449731119)) (lf 3178857)) (node (node (lf 14161436819) (lf 136347495694408) (lf 14161436819) (lf 14161436819)) (node (lf 126457663250566) (lf 81369766199308) (lf 126457663250566) (lf 126457663250566)) (lf 113643491687329514818043960) (lf 1116971880478474256)) (node (node (lf 14698111115) (lf 122605479100436) (lf 14698111115) (lf 14698111115)) (node (lf 1089990970954113170) (lf 81369766379540) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1958079) (lf 819738699897421848)) (node (node (lf 417827) (lf 115461539381308) (lf 417827) (lf 417827)) (node (lf 794719) (lf 101162317971498) (lf 794719) (lf 794719)) (lf 3359031) (lf 85768350007324))) (node (node (node (lf 40134926082057) (lf 864793389479493690) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622809) (lf 666607518889443336) (lf 16711622809) (lf 16711622809)) (node (lf 140753663541480) (lf 1098993765584617532) (lf 140753663541480) (lf 140753663541480)) (lf 3277173)) (node (node (lf 1286293) (lf 1080981565830070358) (lf 1286293) (lf 1286293)) (node (lf 12175256455500754599946) (lf 1044932977064558604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8389615675) (lf 864770299735310352)) (node (node (lf 121506840682645) (lf 1004400584578973734) (lf 121506840682645) (lf 121506840682645)) (node (lf 1108007568553951430) (lf 7305739396888977145876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249018097) (lf 83569326751768)) (node (node (lf 10920940896786378440712) (lf 122608834773062) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 106994141370981130044981282) (lf 134148204101674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591) (lf 864791188308672552))) (node (node (node (lf 15944059559947) (lf 963875879145504832) (lf 15944059559947) (lf 15944059559947)) (node (lf 1423205656064114716) (lf 828737102253850632) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13724936103172250681444) (lf 990900775847395398) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3359103)) (node (node (lf 14429905047) (lf 860288693024784392) (lf 14429905047) (lf 14429905047)) (node (lf 113813078204559) (lf 909835981346619404) (lf 113813078204559) (lf 113813078204559)) (lf 68727329366109) (lf 9298086833846011674640)) (node (node (lf 1319055) (lf 122608834625578) (lf 1319055) (lf 1319055)) (node (lf 12691792317210438467608) (lf 909808494495481876) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178765) (lf 819740897712603164)) (node (node (lf 11289920813158002606098) (lf 1098989372571549770) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15638257831) (lf 7748542335944778924082) (lf 15638257831) (lf 15638257831)) (lf 3162451) (lf 113254932742184)))) (node (node (node (node (lf 155659) (lf 819750796135940142) (lf 155659) (lf 155659)) (node (lf 101717107957927) (lf 134148203995224) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315742763) (lf 891813888537444408) (lf 7315742763) (lf 7315742763)) (lf 3277149)) (node (node (lf 10035172900632860393480) (lf 1117005965339246664) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1630279) (lf 990866690986934280) (lf 1630279) (lf 1630279)) (node (lf 16577880279) (lf 9003056064037875679324) (lf 16577880279) (lf 16577880279)) (lf 702640711539064848)) (node (node (lf 828750302635278472) (lf 14965997580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 63228026216531) (lf 1099005860212703244) (lf 63228026216531) (lf 63228026216531)) (lf 2105591) (lf 9297861658262689251352)) (node (node (lf 6509830169) (lf 105015708975160) (lf 6509830169) (lf 6509830169)) (node (lf 68725987057693) (lf 891803991590617126) (lf 68725987057693) (lf 68725987057693)) (lf 3490079) (lf 8855274910680699322396))) (node (node (node (lf 10134560903) (lf 963870381587365942) (lf 10134560903) (lf 10134560903)) (node (lf 35737953443865) (lf 74770817318920) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175194287) (lf 990900775847247932) (lf 16175194287) (lf 16175194287)) (lf 3178861)) (node (node (lf 10182728842672787832836) (lf 1135043453861691464) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7047028807) (lf 891803990382395404) (lf 7047028807) (lf 7047028807)) (lf 136905775456441) (lf 8855220860888101011472)) (node (node (lf 51129237069845) (lf 1004418175557320724) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728661) (lf 1098959680723828756) (lf 1728661) (lf 1728661)) (lf 8658067577) (lf 9297978751853001097240)) (node (node (lf 56628540137479) (lf 14965997628) (lf 56628540137479) (lf 56628540137479)) (node (lf 1827035) (lf 127550328635434) (lf 1827035) (lf 1827035)) (lf 3391803) (lf 927827291588378652))) (node (node (node (lf 84122371432583) (lf 927843783054786618) (lf 84122371432583) (lf 84122371432583)) (node (lf 33539064487979) (lf 828737101985300488) (lf 33539064487979) (lf 33539064487979)) (node (lf 7718199347) (lf 134148203937852) (lf 7718199347) (lf 7718199347)) (lf 3408249)) (node (node (lf 5838675991) (lf 9298276023513268551766) (lf 5838675991) (lf 5838675991)) (node (lf 13893197963) (lf 101160975794188) (lf 13893197963) (lf 13893197963)) (lf 16980599003) (lf 927820693310603280)) (node (node (lf 120957017759898) (lf 1004411579695415334) (lf 120957017759898) (lf 120957017759898)) (node (lf 9076798001593970114710) (lf 828743702544842772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371) (lf 927825092565123096)) (node (node (lf 1433647) (lf 1044957722384859206) (lf 1433647) (lf 1433647)) (node (lf 16242262246) (lf 9002839868166017318962) (lf 16242262246) (lf 16242262246)) (lf 3375433) (lf 1116992771199516712))) (node (node (node (lf 1206980094371930122) (lf 1135012667535720512) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 516151) (lf 8117396129536604045320) (lf 516151) (lf 516151)) (node (lf 1675407239156768868) (lf 990900776921169990) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 79169669324816)) (node (node (lf 31337759285257) (lf 1004418174752014344) (lf 31337759285257) (lf 31337759285257)) (node (lf 1071978770998018190) (lf 108858899480588) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 114852675792889672658419772) (lf 8855419019271705673744)) (node (node (lf 1269903) (lf 127558314950698) (lf 1269903) (lf 1269903)) (node (lf 67626206978131) (lf 945837292856688660) (lf 67626206978131) (lf 67626206978131)) (lf 3293453) (lf 981870486713860124)) (node (node (lf 16308953267) (lf 990907373118521426) (lf 16308953267) (lf 16308953267)) (node (lf 16577781927) (lf 1044932977064869938) (lf 16577781927) (lf 16577781927)) (lf 3293523) (lf 136347495497768)))) (node (node (node (node (lf 1204363) (lf 95663954657326) (lf 1204363) (lf 1204363)) (node (lf 7010591510958326464662) (lf 120953527591004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137454927306954) (lf 1044936275599753272) (lf 137454927306954) (lf 137454927306954)) (lf 3408225)) (node (node (lf 1204243) (lf 1080981565829988424) (lf 1204243) (lf 1204243)) (node (lf 98530627489893313900199942) (lf 8560280116893024223240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577650871) (lf 9297861653864642740240)) (node (node (lf 6107144219) (lf 7248535564) (lf 6107144219) (lf 6107144219)) (node (lf 12470512451469747699730) (lf 8117315071340380995604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056439) (lf 981868287690604568)) (node (node (lf 10805813401) (lf 122607895248952) (lf 10805813401) (lf 10805813401)) (node (lf 1810651) (lf 945853783786012714) (lf 1810651) (lf 1810651)) (lf 3244331) (lf 8043645193033766928412))) (node (node (node (lf 11208417415) (lf 1135007169977581622) (lf 11208417415) (lf 11208417415)) (node (lf 12953526455) (lf 74774038544392) (lf 12953526455) (lf 12953526455)) (node (lf 16040911023) (lf 945866977925742652) (lf 16040911023) (lf 16040911023)) (lf 3309933)) (node (node (lf 1243008891726479364) (lf 981897974907617358) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 57729259986953) (lf 115454224187404) (lf 57729259986953) (lf 57729259986953)) (lf 1153058410315284712) (lf 819734303461523472)) (node (node (lf 51131384569877) (lf 1044957719029415956) (lf 51131384569877) (lf 51131384569877)) (node (lf 2007189) (lf 7453286327881157722132) (lf 2007189) (lf 2007189)) (lf 8658034785) (lf 7896071238244798824472)) (node (node (lf 126456052433063) (lf 127556167467068) (lf 126456052433063) (lf 126456052433063)) (node (lf 6510288929) (lf 945866977925742634) (lf 6510288929) (lf 6510288929)) (lf 3350935) (lf 9150566931048665137180))) (node (node (node (lf 10201669766) (lf 1116994970222919738) (lf 10201669766) (lf 10201669766)) (node (lf 104466155454618) (lf 74774038790152) (lf 104466155454618) (lf 104466155454618)) (node (lf 16577880275) (lf 127550597431356) (lf 16577880275) (lf 16577880275)) (lf 3506553)) (node (node (lf 10268893331) (lf 9298276025712291807322) (lf 10268893331) (lf 10268893331)) (node (lf 1810635) (lf 108856349261836) (lf 1810635) (lf 1810635)) (lf 16846250203) (lf 1080943082922901520)) (node (node (lf 270359) (lf 1044957720237375526) (lf 270359) (lf 270359)) (node (lf 66526426882121) (lf 81369766526996) (lf 66526426882121) (lf 66526426882121)) (lf 3252619) (lf 9150548914451132366872)) (node (node (lf 1581231) (lf 1099000917913403462) (lf 1581231) (lf 1581231)) (node (lf 1892455) (lf 97862440943666) (lf 1892455) (lf 1892455)) (lf 3244363) (lf 102261024309288))) (node (node (node (lf 5301985295) (lf 981890278326222912) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 891787497708158984) (lf 1564855) (lf 1564855)) (node (lf 16980582645) (lf 9002956974950468698186) (lf 16980582645) (lf 16980582645)) (lf 85766739353628)) (node (node (lf 48932092846089) (lf 1044909887320743944) (lf 48932092846089) (lf 48932092846089)) (node (lf 7584096335) (lf 1098989367538040844) (lf 7584096335) (lf 7584096335)) (lf 140754468946164) (lf 1134986279256850448)) (node (node (lf 1564823) (lf 1004403883919212594) (lf 1564823) (lf 1564823)) (node (lf 120410684874907) (lf 990873289130475540) (lf 120410684874907) (lf 120410684874907)) (lf 3178773) (lf 1134992876326158364)) (node (node (lf 1515699) (lf 122609640243282) (lf 1515699) (lf 1515699)) (node (lf 66528037642281) (lf 990889781804892210) (lf 66528037642281) (lf 66528037642281)) (lf 3490135) (lf 117654187327528)))) (node (node (node (node (lf 1409392645) (lf 927837187193028654) (lf 1409392645) (lf 1409392645)) (node (lf 9076653868811560468630) (lf 1099000919389798492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1639378441399517284) (lf 990893080339775544) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539297)) (node (node (lf 5570224147) (lf 1080983764853276744) (lf 5570224147) (lf 5570224147)) (node (lf 118211393151111) (lf 81366679191564) (lf 118211393151111) (lf 118211393151111)) (lf 66528305946681) (lf 79169669365776)) (node (node (lf 14698127515) (lf 1004393986301149204) (lf 14698127515) (lf 14698127515)) (node (lf 14430134419) (lf 828743699055067156) (lf 14430134419) (lf 14430134419)) (lf 2023663) (lf 1134990677302902808)) (node (node (lf 12953329817) (lf 1099000916973879352) (lf 12953329817) (lf 12953329817)) (node (lf 2072797) (lf 891813885987192874) (lf 2072797) (lf 2072797)) (lf 3162419) (lf 9298023790048298139676))) (node (node (node (lf 1122313) (lf 1080963973644025910) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 6789068426640514777096) (lf 136902151184567) (lf 136902151184567)) (node (lf 7584194665) (lf 1098989367538040892) (lf 7584194665) (lf 7584194665)) (lf 3482023)) (node (node (lf 10537312403) (lf 9150666037728258162766) (lf 10537312403) (lf 10537312403)) (node (lf 57730333745161) (lf 891810587452260364) (lf 57730333745161) (lf 57730333745161)) (lf 1153058410315186360) (lf 837748700360425488)) (node (node (lf 85837127663781805736280076) (lf 1098959680724262932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103367511432038939215151126) (lf 8560090972305744085012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657838145) (lf 9298023787849274884120)) (node (node (lf 57728185999399) (lf 134153237332028) (lf 57728185999399) (lf 57728185999399)) (node (lf 942181) (lf 7248478250) (lf 942181) (lf 942181)) (lf 3506497) (lf 9150666010240467468316))) (node (node (node (lf 5033271307) (lf 1135009369001033786) (lf 5033271307) (lf 5033271307)) (node (lf 35738222026781) (lf 801715506368626696) (lf 35738222026781) (lf 35738222026781)) (node (lf 16309182643) (lf 909835983628353606) (lf 16309182643) (lf 16309182643)) (lf 3375485)) (node (node (lf 12282159251) (lf 9298276037806919712880) (lf 12282159251) (lf 12282159251)) (node (lf 7449731147) (lf 120952453562380) (lf 7449731147) (lf 7449731147)) (lf 2072701) (lf 8043708236831480463376)) (node (node (lf 778263) (lf 1098969576328912934) (lf 778263) (lf 778263)) (node (lf 53332287234073) (lf 7748524305053594992660) (lf 53332287234073) (lf 53332287234073)) (lf 3326211) (lf 1080947480969609240)) (node (node (lf 1974465) (lf 122609103208522) (lf 1974465) (lf 1974465)) (node (lf 6912794663) (lf 1098976173398392882) (lf 6912794663) (lf 6912794663)) (lf 3211601) (lf 105559559241768))) (node (node (node (lf 11745222795) (lf 1135012667535917120) (lf 11745222795) (lf 11745222795)) (node (lf 11806492703664705601592) (lf 990866690986704904) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2023543) (lf 1098989367538319434) (lf 2023543) (lf 2023543)) (lf 7084234350616960499728)) (node (node (lf 84628054252200188107194376) (lf 105014500835340) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 6510157841) (lf 120952453791756) (lf 6510157841) (lf 6510157841)) (lf 140754468896988) (lf 6862891440528599253016)) (node (node (lf 8191210140627507527822) (lf 1004418177570586674) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8191345281055680184474) (lf 1098959680724369428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375385) (lf 6863008536317934354460)) (node (node (lf 1515669) (lf 120952655151192) (lf 1515669) (lf 1515669)) (node (lf 108807456308923179341512744) (lf 945857082320977976) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277145) (lf 1080983764853276712))))) (node (node (node (node (node (lf 286725) (lf 1117024657037197352) (lf 286725) (lf 286725)) (node (lf 31339772796967) (lf 7248535640) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644907238) (lf 1098979471933276216) (lf 16644907238) (lf 16644907238)) (lf 3539291)) (node (node (lf 1187857) (lf 981897974504865864) (lf 1187857) (lf 1187857)) (node (lf 581699) (lf 945830694444744712) (lf 581699) (lf 581699)) (node (lf 16712130791) (lf 1099005860212703320) (lf 16712130791) (lf 16712130791)) (lf 9297843639466133225488)) (node (node (lf 720660063086346376) (lf 122609640030220) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1513271052682723344) (lf 120953527566348) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 909407) (lf 8043483061248158040088)) (node (node (lf 6509830173) (lf 122607492759602) (lf 6509830173) (lf 6509830173)) (node (lf 68725987057755) (lf 990883183661121574) (lf 68725987057755) (lf 68725987057755)) (lf 3522845) (lf 7084387479601361141788))) (node (node (node (lf 4764803079) (lf 9150449851752004452406) (lf 4764803079) (lf 4764803079)) (node (lf 31339772715033) (lf 134155384815724) (lf 31339772715033) (lf 31339772715033)) (node (lf 16175194347) (lf 909835981346619452) (lf 16175194347) (lf 16175194347)) (lf 3211625)) (node (node (lf 7748434236364146507923) (lf 138546787385416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 126458200121478) (lf 81371108376588) (lf 126458200121478) (lf 126458200121478)) (lf 113643749955258445145505848) (lf 783705504831881232)) (node (node (lf 14698373275) (lf 1004411578487455764) (lf 14698373275) (lf 14698373275)) (node (lf 1810643) (lf 990873288056324116) (lf 1810643) (lf 1810643)) (lf 1827007) (lf 819738701508034584)) (node (node (lf 1368103) (lf 122609640030268) (lf 1368103) (lf 1368103)) (node (lf 778331) (lf 111055640952874) (lf 778331) (lf 778331)) (lf 3424567) (lf 1080949679992668188))) (node (node (node (lf 79790579942186610048679940) (lf 8855301948771138011194) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 136902151184537) (lf 9002677715489687502856) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852679251) (lf 120952453791804) (lf 7852679251) (lf 7852679251)) (lf 3309941)) (node (node (lf 1237015) (lf 1117010363385905238) (lf 1237015) (lf 1237015)) (node (lf 12175328513094792527882) (lf 97863783038988) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8255135803) (lf 8855301925681393827856)) (node (node (lf 87971467575444) (lf 860288695038050342) (lf 87971467575444) (lf 87971467575444)) (node (lf 999917328870719638) (lf 828743701202665492) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249018049) (lf 1080947480969412632)) (node (node (lf 1333122668064743432) (lf 990900776048754758) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1925351) (lf 7305739413381651562546) (lf 1925351) (lf 1925351)) (lf 3227975) (lf 100060390408232))) (node (node (node (lf 15944059559941) (lf 105559559307328) (lf 15944059559941) (lf 15944059559941)) (node (lf 1423205656265465884) (lf 7305739390291907379208) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1675407239156768882) (lf 1044943972181147718) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3383707)) (node (node (lf 1253401) (lf 105012487749640) (lf 1253401) (lf 1253401)) (node (lf 1071978770998051014) (lf 945864778902454284) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727329366077) (lf 963849491537641488)) (node (node (lf 1564833) (lf 12818513962) (lf 1564833) (lf 1564833)) (node (lf 103972048137830297584074776) (lf 909808495837659156) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3195149) (lf 837755296490520604)) (node (node (lf 11289920815357025861650) (lf 1099000918181838922) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16040911047) (lf 9002920932959310135346) (lf 16040911047) (lf 16040911047)) (lf 3195219) (lf 117653516124200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855256906177794457646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107859607) (lf 134155384815704) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181262891) (lf 9002902921859335503928) (lf 7181262891) (lf 7181262891)) (lf 3293533)) (node (node (lf 9731956873) (lf 1135020364117164104) (lf 9731956873) (lf 9731956873)) (node (lf 47834058006599) (lf 1044909887320686600) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880247) (lf 1098999263142969436) (lf 16577880247) (lf 16577880247)) (lf 8043483056850111528976)) (node (node (lf 828750302635262088) (lf 120959097602060) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 50033618214931) (lf 134148204101644) (lf 50033618214931) (lf 50033618214931)) (lf 2105583) (lf 819738698689347608)) (node (node (lf 4362346513) (lf 1004411580903374904) (lf 4362346513) (lf 4362346513)) (node (lf 1567320846489067610) (lf 909818391442309158) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3522847) (lf 9150422815860589019164))) (node (node (node (lf 11208302727) (lf 100062001168438) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023593) (lf 74772696367112) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040943823) (lf 1044943972181000252) (lf 16040943823) (lf 16040943823)) (lf 3195245)) (node (node (lf 10182728842672787832836) (lf 963883576398102606) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4899528713) (lf 990883183660941324) (lf 4899528713) (lf 4899528713)) (lf 141303956283625) (lf 7084369458605781860368)) (node (node (lf 18143888187405) (lf 105013293285396) (lf 18143888187405) (lf 18143888187405)) (node (lf 16443400341) (lf 6789203541226405904404) (lf 16443400341) (lf 16443400341)) (lf 8658067553) (lf 7084387477402337886232)) (node (node (lf 127005875364007) (lf 120959097602108) (lf 127005875364007) (lf 127005875364007)) (node (lf 1827031) (lf 945864778902454314) (lf 1827031) (lf 1827031)) (lf 3506491) (lf 8855364982673246896156))) (node (node (node (lf 83572548509830) (lf 981886979388538938) (lf 83572548509830) (lf 83572548509830)) (node (lf 94905178124558541550665754) (lf 74770817564680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577896691) (lf 1044956066809086012) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 3691175943) (lf 1080983764853325914) (lf 3691175943) (lf 3691175943)) (node (lf 15772377291) (lf 990893079265738764) (lf 15772377291) (lf 15772377291)) (lf 16980598971) (lf 963849490866438160)) (node (node (lf 120956816408724) (lf 1004418176765280294) (lf 120956816408724) (lf 120956816408724)) (node (lf 53332287348809) (lf 9002839851673342902292) (lf 53332287348809) (lf 53332287348809)) (lf 3187075) (lf 8855364980474223640600)) (node (node (lf 11142328850567594852366) (lf 108864469827654) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315726437) (lf 891810587452342322) (lf 7315726437) (lf 7315726437)) (lf 3424585) (lf 1135007169977434152))) (node (node (node (lf 1206980094170578948) (lf 927847082797678656) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 516143) (lf 8560117987306438590472) (lf 516143) (lf 516143)) (node (lf 16712114419) (lf 9003002008747719229510) (lf 16712114419) (lf 16712114419)) (lf 79169669586960)) (node (node (lf 48929945329673) (lf 74773166751752) (lf 48929945329673) (lf 48929945329673)) (node (lf 6510207049) (lf 1098987168514752524) (lf 6510207049) (lf 6510207049)) (lf 114852675792889672658288700) (lf 9298140877041540218896)) (node (node (lf 1564827) (lf 14966161450) (lf 1564827) (lf 1564827)) (node (lf 104576584825608357357961242) (lf 990873288056700948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326221) (lf 85768349745180)) (node (node (lf 12550824083) (lf 1004423677276291154) (lf 12550824083) (lf 12550824083)) (node (lf 15503777959) (lf 97863783350322) (lf 15503777959) (lf 15503777959)) (lf 3342675) (lf 138546787188776)))) (node (node (node (node (lf 9799024774) (lf 1080959575597318190) (lf 9799024774) (lf 9799024774)) (node (lf 9076653869361651925158) (lf 122610311331932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13429788193594314408036) (lf 101162318233656) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440993)) (node (node (lf 1543675923) (lf 1117010363385823304) (lf 1543675923) (lf 1543675923)) (node (lf 98531217785703672605851654) (lf 990866692060708872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2039929) (lf 783705503087001616)) (node (node (lf 10537361555) (lf 134153237331980) (lf 10537361555) (lf 10537361555)) (node (lf 12470512453668770955282) (lf 747678909252026388) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056431) (lf 83569326489624)) (node (node (lf 10805813393) (lf 1004423675531460664) (lf 10805813393) (lf 10805813393)) (node (lf 16980353243) (lf 97862440861738) (lf 16980353243) (lf 16980353243)) (lf 3309867) (lf 864776896805077020))) (node (node (node (lf 13355901063) (lf 927841585239539766) (lf 13355901063) (lf 13355901063)) (node (lf 12416639129) (lf 1098953083653816328) (lf 12416639129) (lf 12416639129)) (node (lf 16040714415) (lf 111056580591676) (lf 16040714415) (lf 16040714415)) (lf 3342701)) (node (node (lf 1243008891927830532) (lf 1080977167783559246) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 7047159881) (lf 127550328487948) (lf 7047159881) (lf 7047159881)) (lf 9445854497302812360888) (lf 8855256889685120040976)) (node (node (lf 51131384569869) (lf 81371108990996) (lf 51131384569869) (lf 51131384569869)) (node (lf 134155184259220) (lf 7748434233061047418900) (lf 134155184259220) (lf 134155184259220)) (lf 8658034753) (lf 864774697781821464)) (node (node (lf 126455515504774) (lf 127558314950716) (lf 126455515504774) (lf 126455515504774)) (node (lf 106390194929471084095537184) (lf 1098989367538040874) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3375425) (lf 1080949679992864796))) (node (node (node (lf 10201727113) (lf 1135009369000837178) (lf 10201727113) (lf 10201727113)) (node (lf 137451705688242) (lf 1098953083654062088) (lf 137451705688242) (lf 137451705688242)) (node (lf 16577880243) (lf 1099005860212703292) (lf 16577880243) (lf 16577880243)) (lf 3539321)) (node (node (lf 10268893319) (lf 1117024657037197408) (lf 10268893319) (lf 10268893319)) (node (lf 1802442) (lf 111055640952844) (lf 1802442) (lf 1802442)) (lf 16846250171) (lf 1116971880478736400)) (node (node (lf 778273) (lf 105014501408806) (lf 778273) (lf 778273)) (node (lf 48934106505241) (lf 1044916484390223892) (lf 48934106505241) (lf 48934106505241)) (lf 3285391) (lf 981868288093667352)) (node (node (lf 1433745) (lf 945866985240674378) (lf 1433745) (lf 1433745)) (node (lf 7449944167) (lf 990889780730888242) (lf 7449944167) (lf 7449944167)) (lf 3293515) (lf 1080966172666970152))) (node (node (node (lf 9731956875) (lf 9298140903429819285568) (lf 9731956875) (lf 9731956875)) (node (lf 1564847) (lf 909801896486076424) (lf 1564847) (lf 1564847)) (node (lf 16980582645) (lf 111057922883658) (lf 16980582645) (lf 16980582645)) (lf 131948912115747)) (node (node (lf 84628054252200188107210772) (lf 1044957718224109576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 6510206993) (lf 1044950569250865164) (lf 6510206993) (lf 6510206993)) (lf 1153060609606975708) (lf 9150666003643397701648)) (node (node (lf 1826967) (lf 105015306321970) (lf 1826967) (lf 1826967)) (node (lf 138003407855771) (lf 9003001981259928535060) (lf 138003407855771) (lf 138003407855771)) (lf 3227925) (lf 6862972507520915324956)) (node (node (lf 1466517) (lf 1098993765584724050) (lf 1466517) (lf 1466517)) (node (lf 62129453998121) (lf 1044932977333436466) (lf 62129453998121) (lf 62129453998121)) (lf 3178841) (lf 1080981565829988392)))) (node (node (node (node (lf 1105927) (lf 9297996782744185028662) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 127558314983528) (lf 1515577) (lf 1515577)) (node (lf 1639378441600868452) (lf 9003002001051137835064) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162467)) (node (node (lf 5570453523) (lf 1117012562409111624) (lf 5570453523) (lf 5570453523)) (node (lf 127007486173319) (lf 801722100888010764) (lf 127007486173319) (lf 127007486173319)) (lf 66527500640313) (lf 927820693310341136)) (node (node (lf 12550627475) (lf 122605478952980) (lf 12550627475) (lf 12550627475)) (node (lf 16309248211) (lf 81367887331348) (lf 16309248211) (lf 16309248211)) (lf 2023647) (lf 783709904489005080)) (node (node (lf 12953329809) (lf 108864469516348) (lf 12953329809) (lf 12953329809)) (node (lf 1810589) (lf 101160975794218) (lf 1810589) (lf 1810589)) (lf 3227955) (lf 927827290380369948))) (node (node (node (lf 22541666230281) (lf 1116992771199860790) (lf 22541666230281) (lf 22541666230281)) (node (lf 136901614297241) (lf 666607515668217864) (lf 136901614297241) (lf 136901614297241)) (node (lf 13577380161132323242088) (lf 115454627168316) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178869)) (node (node (lf 10537312403) (lf 9298239990318203011150) (lf 10537312403) (lf 10537312403)) (node (lf 12101532535098123534344) (lf 909824986230177804) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1153058410180968632) (lf 9297996761853464100880)) (node (node (lf 85837127663780156267462668) (lf 1099000914557960212) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103367511432038939215052822) (lf 801722104780570644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249050873) (lf 927825091357114392)) (node (node (lf 57727112241161) (lf 134155384815676) (lf 57727112241161) (lf 57727112241161)) (node (lf 876647) (lf 134148203937834) (lf 876647) (lf 876647)) (lf 3522881) (lf 9298239962830412316700))) (node (node (node (lf 5033517067) (lf 9298239979323086733370) (lf 5033517067) (lf 5033517067)) (node (lf 68723839311931) (lf 8560090965708674318344) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224480056519836713138) (lf 9002920943954426413126) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3391869)) (node (node (lf 14429642899) (lf 122604673400840) (lf 14429642899) (lf 14429642899)) (node (lf 7449731143) (lf 127550328635404) (lf 7449731143) (lf 7449731143)) (lf 68727732084845) (lf 927820694518611984)) (node (node (lf 86441664369572614215221262) (lf 1099000915765919782) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 66526963769369) (lf 891794097328144404) (lf 66526963769369) (lf 66526963769369)) (lf 3211529) (lf 1116976278525444120)) (node (node (lf 1974417) (lf 1044957722653294666) (lf 1974417) (lf 1974417)) (node (lf 16040927463) (lf 7748524321546269409330) (lf 16040927463) (lf 16040927463)) (lf 3244369) (lf 1080969471201902632))) (node (node (node (lf 13892706443) (lf 9150666030031676768320) (lf 13892706443) (lf 13892706443)) (node (lf 96718788228421268288241696) (lf 1044909887320457224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121147479) (lf 1044956066809086040) (lf 8121147479) (lf 8121147479)) (lf 684626313029550096)) (node (node (lf 101715094462601) (lf 122606686879756) (lf 101715094462601) (lf 101715094462601)) (node (lf 7583899665) (lf 127550328864780) (lf 7583899665) (lf 7583899665)) (lf 1056887) (lf 7084252369413516525592)) (node (node (lf 1318945) (lf 105015306551346) (lf 1318945) (lf 1318945)) (node (lf 9224371956933029675162) (lf 9002812839971183280166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424537) (lf 7084369465202851627036)) (node (node (lf 2007225) (lf 122610311200856) (lf 2007225) (lf 2007225)) (node (lf 136905372803303) (lf 101160975827000) (lf 136905372803303) (lf 136905372803303)) (lf 3359067) (lf 1135026961187029032))))) (node (node (node (node (node (lf 90119) (lf 1135039055815114792) (lf 90119) (lf 90119)) (node (lf 93696104730989123407855638) (lf 14966161496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644964585) (lf 8117459206319666413624) (lf 16644964585) (lf 16644964585)) (lf 3195229)) (node (node (lf 1140973581) (lf 113256140750920) (lf 1140973581) (lf 1140973581)) (node (lf 614467) (lf 945830695786921992) (lf 614467) (lf 614467)) (node (lf 16712130775) (lf 134148204101720) (lf 16712130775) (lf 16712130775)) (lf 6862891436130552741904)) (node (node (lf 828750302635278484) (lf 12818513932) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1513271053890732048) (lf 1098999263142838284) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 115457138689183988937637950) (lf 702645111196188696)) (node (node (lf 2214797329) (lf 1098976173398679602) (lf 2214797329) (lf 2214797329)) (node (lf 53332555816989) (lf 1044926379994873894) (lf 53332555816989) (lf 53332555816989)) (lf 3359007) (lf 837755297430192156))) (node (node (node (lf 4765048839) (lf 9298023804341949300790) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136297) (lf 666607512983797768) (lf 66524279136297) (lf 66524279136297)) (node (lf 16175194343) (lf 945864778902454332) (lf 16175194343) (lf 16175194343)) (lf 3260777)) (node (node (lf 1220629) (lf 1117024657037197384) (lf 1220629) (lf 1220629)) (node (lf 1035945575865442438) (lf 1098959680723648524) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 113643749955257345633878072) (lf 7600842263873569800208)) (node (node (lf 8043618171440365453450) (lf 909832138022010900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14832787605) (lf 1044916484390076436) (lf 14832787605) (lf 14832787605)) (lf 9445859000902036996286) (lf 8855256894083166552088)) (node (node (lf 30239724216359) (lf 12818513980) (lf 30239724216359) (lf 30239724216359)) (node (lf 778327) (lf 5906071594) (lf 778327) (lf 778327)) (lf 3522871) (lf 1116978477548503068))) (node (node (node (lf 79791760533807327459983364) (lf 9150449853951027707962) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1116998273120780440) (lf 747672308961034248) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852679219) (lf 127550328864828) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 1677910023) (lf 1135024762163822678) (lf 1677910023) (lf 1677910023)) (node (lf 14698537163) (lf 1098976173398310924) (lf 14698537163) (lf 14698537163)) (lf 16980599027) (lf 9150449830861283524624)) (node (node (lf 990879889489084564) (lf 1004403883113906214) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1108007568553951382) (lf 8117396136133673811988) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248952513) (lf 1116976278525247512)) (node (node (lf 10994736874783047434250) (lf 1004423676470984774) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1990887) (lf 7748461271151486107698) (lf 1990887) (lf 1990887)) (lf 3260743) (lf 100062001020968))) (node (node (node (lf 9887580933094851559428) (lf 1080969471201968192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 532543) (lf 7453313342881852227592) (lf 532543) (lf 532543)) (node (lf 1675405039932162148) (lf 1098987168514900038) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3506559)) (node (node (lf 48929945346069) (lf 122604673794056) (lf 48929945346069) (lf 48929945346069)) (node (lf 999912930287337614) (lf 990900775847247884) (lf 999912930287337614) (lf 999912930287337614)) (lf 68727329235005) (lf 9150548910053085855760)) (node (node (lf 1826977) (lf 14965997610) (lf 1826977) (lf 1826977)) (node (lf 1794139) (lf 9002920916466635718676) (lf 1794139) (lf 1794139)) (lf 3244301) (lf 864776894657396764)) (node (node (lf 12550856883) (lf 115455096979538) (lf 12550856883) (lf 12550856883)) (node (lf 16040911015) (lf 8560235103986494619698) (lf 16040911015) (lf 16040911015)) (lf 3227987) (lf 6443040808)))) (node (node (node (node (lf 1138823) (lf 864786790799114286) (lf 1138823) (lf 1138823)) (node (lf 135802102669479) (lf 1044956072647655516) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040943819) (lf 909828287046959160) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 10805715081) (lf 981902372551442504) (lf 10805715081) (lf 10805715081)) (node (lf 56630687948871) (lf 74774039166984) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781975) (lf 1099005860212736104) (lf 16577781975) (lf 16577781975)) (lf 702640713149677584)) (node (node (lf 1269787) (lf 122610311200780) (lf 1269787) (lf 1269787)) (node (lf 12470512453668972421186) (lf 6567788569145960087572) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105567) (lf 864774695634141208)) (node (node (lf 6509830161) (lf 1004418177973239864) (lf 6509830161) (lf 6509830161)) (node (lf 1567305453124927516) (lf 1044926379995103270) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3424553) (lf 9297996768450533867548))) (node (node (node (lf 13355786375) (lf 1080963973643829302) (lf 13355786375) (lf 13355786375)) (node (lf 66524816023577) (lf 990866690986311688) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040943791) (lf 108858899480636) (lf 16040943791) (lf 16040943791)) (lf 3244397)) (node (node (lf 1243008891927830546) (lf 8855401038958056620110) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 57730333745223) (lf 4026875916) (lf 57730333745223) (lf 57730333745223)) (lf 136905641238713) (lf 819734301850910736)) (node (node (lf 33537050976269) (lf 122605479329812) (lf 33537050976269) (lf 33537050976269)) (node (lf 2007261) (lf 801722101559345172) (lf 2007261) (lf 2007261)) (lf 8658067521) (lf 9297996766251510611992)) (node (node (lf 127005875298439) (lf 122610311200828) (lf 127005875298439) (lf 127005875298439)) (node (lf 1827023) (lf 108858899480618) (lf 1827023) (lf 1827023)) (lf 3277117) (lf 963856088607408156))) (node (node (node (lf 83572548509830) (lf 102261024423994) (lf 83572548509830) (lf 83572548509830)) (node (lf 94905178124558541550600218) (lf 74772696612872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846332147) (lf 120953527566396) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 5838659591) (lf 1117012562409160794) (lf 5838659591) (lf 5838659591)) (node (lf 14698504331) (lf 1044936275599491084) (lf 14698504331) (lf 14698504331)) (lf 16846315739) (lf 981863889644355600)) (node (node (lf 120957017759892) (lf 122606687289382) (lf 120957017759892) (lf 120957017759892)) (node (lf 66526963769431) (lf 891794094777925652) (lf 66526963769431) (lf 66526963769431)) (lf 3219847) (lf 963853889584152600)) (node (node (lf 11142328850567594819598) (lf 122608834936902) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852597349) (lf 909824986230259762) (lf 7852597349) (lf 7852597349)) (lf 3162443) (lf 864793387331960872))) (node (node (node (lf 1206980094371930116) (lf 8855365002464456196160) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1581247) (lf 828737105475076104) (lf 1581247) (lf 1581247)) (node (lf 16980549875) (lf 1098987168515063878) (lf 16980549875) (lf 16980549875)) (lf 83567380332568)) (node (node (lf 48932092846101) (lf 122604674023432) (lf 48932092846101) (lf 48932092846101)) (node (lf 7583948873) (lf 945866977925742604) (lf 7583948873) (lf 7583948873)) (lf 114852675792889672121417788) (lf 1080943082923098128)) (node (node (lf 1826971) (lf 134148203995178) (lf 1826971) (lf 1826971)) (node (lf 104576584825608357357895706) (lf 81371108933652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457297) (lf 1080949679992406044)) (node (node (lf 16308986035) (lf 1044957723190165586) (lf 16308986035) (lf 16308986035)) (node (lf 1908841) (lf 1098976173398622258) (lf 1908841) (lf 1908841)) (lf 3359063) (lf 113256140750888)))) (node (node (node (node (lf 872488965) (lf 1116988373153153070) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651925142) (lf 1098999268176199772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1639371844329750628) (lf 1098979471933505592) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3490145)) (node (node (lf 3422724115) (lf 1135024762163740744) (lf 3422724115) (lf 3422724115)) (node (lf 98531217821732469624815622) (lf 1044909887589253128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66528306077785) (lf 819734300642836496)) (node (node (lf 10537361547) (lf 134148203995148) (lf 10537361547) (lf 10537361547)) (node (lf 14698602707) (lf 9002758786880050085908) (lf 14698602707) (lf 14698602707)) (lf 2056415) (lf 1080947480969150488)) (node (node (lf 12953329821) (lf 1044940129259290680) (lf 12953329821) (lf 12953329821)) (node (lf 16980353243) (lf 1098976173398310954) (lf 16980353243) (lf 16980353243)) (lf 3326251) (lf 8855301932278463594524))) (node (node (node (lf 13356032135) (lf 8855364996966898057270) (lf 13356032135) (lf 13356032135)) (node (lf 16711622839) (lf 666607514460258312) (lf 16711622839) (lf 16711622839)) (node (lf 1974385) (lf 1044946171204288572) (lf 1974385) (lf 1974385)) (lf 3285391)) (node (node (lf 10268876947) (lf 1117005965339394126) (lf 10268876947) (lf 10268876947)) (node (lf 5973286921) (lf 134148203560972) (lf 5973286921) (lf 5973286921)) (lf 1153058410315284664) (lf 9150404794865009737744)) (node (node (lf 85837127537679366701088780) (lf 122605479493652) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48934106587207) (lf 801722103438393364) (lf 48934106587207) (lf 48934106587207)) (lf 8657969249) (lf 8855301930079440338968)) (node (node (lf 126456052375686) (lf 12818677820) (lf 126456052375686) (lf 126456052375686)) (node (lf 843877) (lf 115455969345578) (lf 843877) (lf 843877)) (lf 3408193) (lf 1116978477548699676))) (node (node (node (lf 1006739467) (lf 981886979791339578) (lf 1006739467) (lf 1006739467)) (node (lf 1126004372998078618) (lf 801715504489578504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846315731) (lf 134148204101692) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 12282175639) (lf 1135039055815114848) (lf 12282175639) (lf 12282175639)) (node (lf 1695823) (lf 115454224334860) (lf 1695823) (lf 1695823)) (lf 16846119099) (lf 1134986279256653840)) (node (node (lf 221199) (lf 122606687453222) (lf 221199) (lf 221199)) (node (lf 66526426882073) (lf 81371108704276) (lf 66526426882073) (lf 66526426882073)) (lf 3293443) (lf 9150566928849641881624)) (node (node (lf 1974447) (lf 1004418179181199434) (lf 1974447) (lf 1974447)) (node (lf 7047274567) (lf 1044932977064640562) (lf 7047274567) (lf 7047274567)) (lf 3342667) (lf 1135009369000722472))) (node (node (node (lf 9731956871) (lf 1080969471202164800) (lf 9731956871) (lf 9731956871)) (node (lf 1581121) (lf 945830694041911304) (lf 1581121) (lf 1581121)) (node (lf 2040053) (lf 1098989367538155594) (lf 2040053) (lf 2040053)) (lf 131948912115779)) (node (node (lf 84628054252196339615170568) (lf 1098953083654496264) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7583948817) (lf 115455969345548) (lf 7583948817) (lf 7583948817)) (lf 140754468946140) (lf 702645107438092312)) (node (node (lf 1564815) (lf 122607492366386) (lf 1564815) (lf 1564815)) (node (lf 138003407790235) (lf 1044916484659019796) (lf 138003407790235) (lf 138003407790235)) (lf 3277077) (lf 783712101901647900)) (node (node (lf 2007219) (lf 1099000918718709842) (lf 2007219) (lf 2007219)) (node (lf 66527500509225) (lf 9003056040948131495986) (lf 66527500509225) (lf 66527500509225)) (lf 3211609) (lf 1117010363385823272)))) (node (node (node (node (lf 1006706695) (lf 864791188845625398) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558569) (lf 1099005860212703327) (lf 35737953558569) (lf 35737953558569)) (node (lf 7584210991) (lf 1044936275868319800) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 14161207443) (lf 1135026961187029064) (lf 14161207443) (lf 14161207443)) (node (lf 126458200178887) (lf 828743699054886924) (lf 126458200178887) (lf 126458200178887)) (lf 113643749955258445950943288) (lf 79171279978512)) (node (node (lf 14698111123) (lf 1004400583371014164) (lf 14698111123) (lf 14698111123)) (node (lf 14698569875) (lf 909808493555695636) (lf 14698569875) (lf 14698569875)) (lf 2023615) (lf 8855220865286147522584)) (node (node (lf 319523) (lf 122608834625596) (lf 319523) (lf 319523)) (node (lf 16980353181) (lf 990893079265738794) (lf 16980353181) (lf 16980353181)) (lf 3309875) (lf 963856087936204828))) (node (node (node (lf 40133852274697) (lf 9298276005921082507318) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953526425) (lf 8117233999950018412552) (lf 12953526425) (lf 12953526425)) (node (lf 16175194345) (lf 1044950569250865212) (lf 16175194345) (lf 16175194345)) (lf 3195253)) (node (node (lf 10537345173) (lf 981902372954128470) (lf 10537345173) (lf 10537345173)) (node (lf 1663051) (lf 945853783786012684) (lf 1663051) (lf 1663051)) (lf 2056315) (lf 864770298124697616)) (node (node (lf 85837127663781805736230924) (lf 105014500868134) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 135804116164807) (lf 9002812830075578630164) (lf 135804116164807) (lf 135804116164807)) (lf 17249050865) (lf 963853888912949272)) (node (node (lf 57728185999369) (lf 1004418178912763974) (lf 57728185999369) (lf 57728185999369)) (node (lf 942183) (lf 127550597431338) (lf 942183) (lf 942183)) (lf 3547567) (lf 9298275991627431346204))) (node (node (node (lf 13624369291) (lf 9298276008120105762874) (lf 13624369291) (lf 13624369291)) (node (lf 68723570860061) (lf 801715507710803976) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007157) (lf 945864780647383110) (lf 2007157) (lf 2007157)) (lf 3416479)) (node (node (lf 12282159239) (lf 1004384089891045384) (lf 12282159239) (lf 12282159239)) (node (lf 5302181903) (lf 7248248844) (lf 5302181903) (lf 5302181903)) (lf 68727732019261) (lf 8855364976076177129488)) (node (node (lf 1319067) (lf 12818284586) (lf 1319067) (lf 1319067)) (node (lf 66526426767385) (lf 9002902902068126203924) (lf 66526426767385) (lf 66526426767385)) (lf 3227913) (lf 1134990677303361560)) (node (node (lf 131954281660560) (lf 111063493083210) (lf 131954281660560) (lf 131954281660560)) (node (lf 16577798375) (lf 891810590002561074) (lf 16577798375) (lf 16577798375)) (lf 3260753) (lf 1116998268757737512))) (node (node (node (lf 11745222791) (lf 9298239982621621616704) (lf 11745222791) (lf 11745222791)) (node (lf 11806492703664705601568) (lf 74774038937608) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121147447) (lf 120953527566424) (lf 8121147447) (lf 8121147447)) (lf 684626314640162832)) (node (node (lf 101715094446217) (lf 122608834625548) (lf 101715094446217) (lf 101715094446217)) (node (lf 7584096273) (lf 7248478220) (lf 7584096273) (lf 7584096273)) (lf 1056863) (lf 702645109585575960)) (node (node (lf 2214830105) (lf 122607492595762) (lf 2214830105) (lf 2214830105)) (node (lf 9224371956933029609626) (lf 828753598149492774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073) (lf 819740898920677404)) (node (node (lf 2007189) (lf 127550328922200) (lf 2007189) (lf 2007189)) (node (lf 136355549880550) (lf 990893079265771576) (lf 136355549880550) (lf 136355549880550)) (lf 3391835) (lf 131948912312360))))))
set_option maxRecDepth 524288 in
private def p18656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76402a466989820db2333c0b3001601b22cbc5970b191996014802b02f5155e2ab858a8c3f057430f4663801e013232fc1931a1d197621484428cb314b432bc38b0769193e27683d109dd191e1d18cae8c8709cc67f463b80323362312c3d1198d1076114841c8c33017465041cf84da073a307c70d0e51180e1338cde8b7f0a14312414f8a7a053a140c2670501073613681cc839306840e441c78342071a148c28505210a5e1428296841309ac10442c5850e0b120f2c1a303c909f6133827c84f7099c13d427984ce09e2189c28906250a4e1428292852b0a1414a430f85120c3a188c28906210dbe1d2836e8b0f16fc2c345bd8b7e16f22d3c5bf0b4d057630c815c8b0718642c145b38c32180a2b8c6190ae115fe30c857e801b16cc00645b18b6616c22b6c5b30ad916862d985a08aaf183c2ab460d8c1e18322f0c60f0bc115ae307856a8bd7183c2f546398c7618e22f8c64f0be1173632785cc8c6f197c32e45ff8cbe17fa2d5c65f0b551876332861c8ab719942ad45fd8cca17f22f7c6650bdd16a633285a88b4719942d146218c6e190a305c6370c1517ee31b85fa8b5f18dc2d746098c8e18222eec6470bb9174e32385d28acf191c2b345f78cb217da2edc6590bb50f0e32b83c28a97195c2a545e38cae178a283c6690a0d187e33385068c3b198c28343c38c3a0f0a2c6c6210785162e30f83c282bb162c0ae45878b1a05722adc58702b900362ad800c8aaf155c00645518aa200322a5c54b00190936134824c849f09a4127436d874a0db219dc3a706750cf61d3833c85870a1c16142c1850e0b0218ac28906290ed61d183b4955b0644556441987561062674c3ad19d1107e29d841e99cb10346724cd788b6335a2aec2850ab9333e1d58cce8bab09c42ea41d184ea07421bcc3ab06f10b9e1d782e685cb0ebc17242eb875e0baa10ac273042908661398218843709cc10d425584e20952129c27104a50d2e1d6834a86930eb41a44347875a0d1a109c2730425085e139821686870eb41a14345875a0d12688c42919290e061d5838086fb0eac1be437b87560dea1bfc3ab06fd32c61d68cb0996b09cc65a457d8c9e15f2687c0bf020916262c4815c8b1f193c2c745f38c3217ca2d2c64f0b4934062bc864480ff00dc1f682a680f701fc03d8014955b0e8c29d83b494832904556871104421f12556c22b1a011be6115821f0df12906398881f044a1f6251fc1390b0b16fc2c24a3183222ab23e1c3e308091c86213842507951936327864c8e1b1c843e1870f04461c323e1c22f04521f0a390c231044e08b43904a2f94fa28c40978a40944f343c5178133026a289a517ca3f025e28ba200c3e30801343e51e8a2b026229ea3e5c50b0a2613c2394c7cb0e512e1629f84f296271d1c01e86d4955b0e8c29d83b5199a09fa412cb13155a04bc5c2425784e2095a3efc02d0099165e2d985968f971f7c11582210f951f7e3ef822510491ca63948719043e1ce2686c0110099342e09082589a1300b40db4d0787d60f9c29341e38346078a682c1930205340e20581a1197d3406391821f0e6118a631485618c1e158267fc21901ae037c0294cfd95da0b645794cfb87c606ca141c26f03360a0a0e7c071039d0966138825899f304640a5443399da33da217c433085e0f2a67bc1a100b2072267ac35f112133ce1ab835106aa228a678c059194133be20581a100b233740e48ced9952158a675c5130a1212ea674c0d9068d3286143840d19423392673c15f02d20412672c1a100ba07222bcc60f0af1338e220843f0a4d13661e283c709b1325e1f68c9699c3150427b4cdf8a5e09f266ec0591989330e1e88cc299b7131c29e8526896312ac258852699b303b4058459b8cae166a086c0790121042608481610219335e0518322840f09ac103441f84ce107a66ac5b50b3319942cc4cd382ca05dc04845818c26132632f8580883b0d7420e44c78992131c1e54cd184de0a0a174c3af01060ba2667c4cf063a0df2666c5bb0c2f186430b441f83220a020acc26b034e107c0e78159041108e606b819b0472042a665c3ab04e2135c293414f88e613d20a6c14d02be053a65fc3c3197e106a2aec3db004e0a5a08ec11d002912f632c855c897312f428584b8999317bc332857a998f138c20d4cc5802e02240344cc389ca106a660c3c3197f18ac32b861c997b102420b4cbb8816105a317c6470c5d32e62728468996f18ac20b4cb58926038c10b4cb3813202ca658c49301c60d1a657c18502ba0ed42c386650c2115de31b8576995b1294329c57f0c32194a20ec26b019211fc10484a50b461994324441989960df2106c3e3041a00cc0db43b9883a0ee420c4cab96b207f45a045d589aa095227dc59b0cae18f2174c43505d113e627c850909f5173e1d782e88b93183c2e445918baa16422e0c6570b9d15362a685c0994b00140018ca49953195c2c84ca78b8617422f4c0d902f515562aa85e88c4b0f5c14a454f8a9e1892652c24b088e07922e1c54f0b85328e2e986470bcd328616285590b29327e2e785d58cae18aa2acc5590ba9154e31785530c8211a264ec59d0b27191c2c9456f8c7615ba64dc0dd01c2005264cc0df01b6005206ac0d501a6005264bc037036d32561d582c705d109fe133827e99271444284811904ad3246600843b1805) (ReplayFast.packedGroup 6 0x1b3450083371bf2272a185ca011bfa1b341d683af06620cbc19282d3126628843ab89ef122228744ee830b05120c3419b801b00b610241e889cb00fe0a7c150895307a600740cf855686170eb41d5830b088e27bc66b89828eaf0eac3aa86cd0a1e147450084b30ead37f650883ab1bea1c140b3816f029537ee1d683ab19ad37e61d683ab075e0a7c15083c5001e0b423abc34f0ead37de28b850f066613d26fac5170a1e11e427a4df381621d7e68084688eb3059c0b783ab0eae0e1c6f987088e0b1c143af875507161d623afc38707121d7a6f9c0c302911b366f785210a1e110a22cc3af075a1164366889105ea220a6f8c5670abd37be6f783af075a22bc46182ed112537be6f783ad075e0bcc17c88829bdf0eb41d788ad11860bbc4484d319a6213b23f9c35306b21fca462c495075a0d744624ded842e183a6f5c20303c535be47f807f11f934d601782a08e5b098412f872c9a2714bc2608d3499eb00dc68947ad8f5a33d43ce47058e0a35bc3834d938a8612ea687c15f1a1d1b9e6c986e69bd30f3c4a04de78806101421484b09bcb0f841514de3816637862bb85689bbf0b646e54ddd8a2a0de26edc5430966376628d84429baf125c1b04dd5825e32ca6e9c08900dd374602d80689b9f10246e6c43b082d372e02d84090589372665c812f0c8a15e465945bf862a365c2df420b841606da6e3c12104a537161af87b69b8734542ad85b49a8b060c6a24dc1813a112c18a4dbf8016079242cc5bd0ca91e3e42c885b070e1e3a6dec6210c6136ee0f285a10b1936e629a82809b6f152c2b94db5878e101265cc445197136ce0ee84029b6312642334d29881618921fdc0490c520fea653c3d707f525661e683d7055610ec1fd8d29082d1e1665382c48d971e144ac86cb0a46144413a826f19a6110c0ef4daf9b1616542b58d8c9b5b09d41378cd303bd36ae27487a89b530b6430c45c98b92162a2cbc40d0b2e33926d3c09d0a95369632980f49b4701640344da188160f0a4acc9590f09367e20682c49b3b363c31dcd010c75366e1ae88be9b1f0f3c6c74d998626365e2aa85c69b2b0d444674d9386ae0d7437246e78dce1a0c1a886f09b230ea4039815c9b1f111c4a0495984e609d467d495587ae0a424a4c02f0549251602d8cc49283125c233493f84e209cc48cc0a308b607c247dcd01016121260588d0108cd1e16424891911f61464138851102ca05b44aa8949028a24fc09787851b1e25140fe81f312b213cc4a084e504961e3a3c2c94912aa1464138851104de1e14125894103ee256427984e50f35363e4a4851904e214446c8821f0eca092c12e89411b1e1dca6c8c9490a3209c428882730ef6092c12e89410f06363e0fb84f290931464138851104e609bc0ff81fb03ea25644a2894112922554279893f09ca092c40e87d7043e21226c6c05900d9362e1258cf7881633da6c4c44b013a0c4a6c3c0ef0161361622384669b07144428f84b29113090c36cc0c1020d1b2e1398275005a06c219dc357067513be27786cb110e0bdc36846cb85fe0bcc36544ef8da6222417a88a088b3116417d82ed0db1116637282f11159115622c845489af130c2774125824a135c1be4d818a7a11cc25b4d7f80ea01dc00a4d7d809600522b8c5710501093608884c3049935ee248821a9af3120406882089aef0e2c09d433b819611f419d4d6b993200540f48216917722ec17c82f311151eb617c82ed0f5933d617987a48e9f23143ae874306a61d3a462ccf319ea23126b4cd691ad535d61ad83590e112a8e0998135154535c61f888089197232c6b8834f113a35ce1c288aa9ae31e7c1c5889691970d641a688c1070a232a6b4c35b1ad135be1c2870a9adb062c07c4d6b9ad622541ae873e9ad70d3c1a887469ad30d641a68752813f028404f817a9acf0c5c1a14d65818605126a1c23f020500fe01f8d42817b0e7405e80149177229c17688ba9a5703442408d2b0b71358e21a808305d5358617f88a28b5716ac2db4ca1832232826afc6e10de222dc17888a28dc3357c37082ed0da9357e17d82f51115357605c80149ab70c5c1a345ad898213ba08ac5ad027102f608a80bd028d356607183489aaf03641a445a78b4e141a6a9cd53062e144c1be4d55873a05a466f4d53862e0dec1a382cf193535461638d508c3f0344240861e9aa31424286837f1a9f05ac2e74d219a4204ea2d6c5830b5909a613485a90ab6093406281e1042d35360b5837e9a970c5c6584d4989aa09626a3c57d0b720a02264c4c90275351613f813b0b0616ea127c111049d045e08a81170029093e12f824e9a87032407c4d41883634fe2b686349a7b122c293445588aa149a027c02f009d34ee18b837d0a260d1a68ac2611a2934e628d81d0849f130c12745e9875a17a269bc52f1a6b09fc699c4ef1a6318dc2db4d2f9a220b1c040807d06f634b618f80149a5717c419e4cff823633fa694c54f0c59349e0b881029a4b0a3424080d10679348e06b82169a4316143304d1f82c605c40824d1d81ae086268dc02d036934661f181b49a2f032c07c4d158a5e09fa689c3ed0549343e0b5809086df044c1c484c106dd33fe163837e99bf064c05f814699b30b1c1744cc7858e049426b837e995f060c29c827e8ae315c42dd4ca18a7609fa2bfc57f0b751ca633280508e1b)) (q (ReplayFast.packedGroup 6 0xbe417686de92a321b41788864929b20d4178882c839f09e466a81ce9297065403b817a928708dc0d940f5831203d24a0c3870769179e30485e6885b10b41e5493d8a2a173a49bc50d0a2a13c247ec53d096504360ca810c832f065c66848eb88ee12e2448c1850271223e22381e28aaf0eac44c87a10716227a049c09302ce05bc1f7888f12161894053832f028e0fbc31289fd02620fbc1558556911f0ca44478891065e27b2448c33301260cdc19783ef0c4a024c157888f075a059c0b7890f028e1e7c09789ae911f024c15788eb066e0e0c1d6816702de223c3cf8333028d223e19b83ad0756223c1c3889091d70e0c04982af06521b9c0b3816f07de24143128131014e051c475802d11fa039402948fd82ce0e0c0b783ef0652241431280a7028e04c40ba86ff03fa041a475c0a702ea059c08288eb01da1bfa47dc5e30625238619b8d888dcf1b9c4a745578a42143c1d785570f451b9e1f786e70c49231644182f3112122561c487ae8dcf024c15780a70a1e0eb40b3816f0a3a0eac1f786e712a223f40a381310f3e1e8c3d0834f070a254c3d4847309651b9e04982af0a1e0eb428e83ef065e12cc3738895064a0cdc4a646e792ba125c4a7420b99a2183a049c093079a1b9a049c8f5126e231449e83ef0c4a024c10588e1003203b447d4937841623841f78625014e05d41d68167075e0cbc47a810501da250403f89c702ce05bc1d589369283082c47083ef0c4a23d407680a702ce05d4082832f02de0eac4a8893788f223a60a487048dcf0eb41d789568127026404b809311d2116c373420b8616267c185820b07de24dc312801b025e07dc37389cf1b5e258a049c3ad0756024c04c832311d1082e185820a927b0eb41d58445088e23a466b86e684172314105893d07de18940f986e7012e111c4cf88f51b1e18f42cd81e50496258a105c3ef0c4a029c46283cf043a12641008dfb11d20a2422284670c7a082c4b1892b139d1d6604c8d868ea71ffc17687f08dcf0eb41d7894084170f5c1ec88f507de189410583d707b2250c46284970a3a0fbc28784b30ea60f4c053896b12960c943ae87590dcd252e0ba8167020a08d41858d09129525ae10583d707b2250c4628497076e0efc23386450af223a404c80b1003624da105c75307ae0f641e9897901da25ac470830b129600b4105497987de18924b5c3d707b2250c4628497076e0efc233863d0b360f4c07688e10616252c4bc8d09012e37aa4a1c1fd0ea70fbc3a98624928325e403f89428ea705d40b380a7020e0f5c1ec88f5127a03bc28e83ef0a1e12ec24e875d075a1d4c1a6874691f723ec4a048e9875a0ebc4a6807f137d23861d683af11d201fc470493d875a0ebc4c6807f128d24de1d683af1add188e31183f8925706841e68da09237289450d84e91379230604e844b1b751896312892f0c4a24dc033850f02ce05bc28e896b127a12cc24b891b1262051c460491b927a125c48e840b0342246c1e6832512560a2422283c30c7a119a4b5c32f126e189449880670a42143c4b5844308760ec445046258c4a24da230c4e308c11896033850f0a3a0ccc19884b30c4a28344bd81fb122125ee50d80670a42143c221843b07622352312c51d0666143c2598517066213c4033862512d2259c271849707622362312c5170a1e0ccc19884f10656019c20581a1079a145c0b3816f03ea07ec6b28259122225ec144844508ce18f432083c30c5e1894373497b875626944f6897b09ca26d6125878e92b3102c4ac4937926e0cc450a896d0a2e143c0b3816f075607fc51284f103ea09644dc814b130a266e12584e70f1d174e16c85d292af273c03f89569307064429d8281199a2ab248dc3ad075e0f641eb891b00fe2492460c8c112a625ae15d82af11be0c2c49249538f4e0e1c45148c1875a0eac46788c1069a2272499c8eb061626fa488c9110932125c4c94911941a12744cd48f5875a0ebc4a7807f138523c60168052918b0eb41d7895d00fe274a3abc8f10616271a373c3ad075e0f641eb895100fe271a366c13500d902b66688dec80cf019c19489ef140202b4199893301da23d418589cb066e0cbc50883ad02ce05bc488814702621ebc1ad879e8ba7009c1ed8294861b11143af8cb280cf02b4287851d140212cc6798a211222174c500851d0a1e12cc186806713ba145c1d682d31422287427883b109c6231a033c30b139602b40338a11064a27bc19b82d9075a0ebc46288b080cf016c18589cb050a02b407283ad07560da44f78cd70656260c49981a3012e006c09880b30ae615d42a58567003a019c042804c8ba7143c28e8a01096623d448880ad01ca05e41d681670122022437345518aa2174c6e5430d815a143c1d6851d07562804259830d1b2a2302186c3ad07560d5c6cd430b875a0ebc69a40ad922202b418586cd02ea0eb40b383af06520ccc4f78a01020a0cdc69a89ca815b0c345088331126602b409789b4815b006c05689dd00b601b42b4857701690c3605689dd00b6254c3ab8933026201b42b485770619254e00d89330eaf02b44ee86cd065627bc1b4850f0a3a0eac50084b30762233c1a98898861b006c09880b4815b0c344f780ad065624ca056c911003625ac02c83ad07560c344f78cd71306025c1698a11026201b42b485770159155e22187ac861b) (ReplayFast.packedGroup 6 0x114e22b84530a4d06de1f181b6889f113c22685268893133c6d0443984c221b21b5c993132205ea19dc53b03220a042dc864d08fa1294065857f07e208bc23e853b03220e8c13382f30872260c14085b90b6a15f42f8861d01ea0cf419d844906d6026401285be8aff08bc2bf4e43890a120c1e541978a8a09040cb4e418486101a11ec23d1a3938fe24384b28aff35b42bf841e867b032c1ab833c89fb13f41404e3d845e107a1a0c341006a0a9271dc487069134e669c821a894706342514e3987e2129271bc051005200bc1754e35854a00c42e74e33805e0142718c5090a2612da717c39f09f138b623c84f89c5711d427c48fd88e623f205ac3fd098d024e0498066815f02d400180ae90ff0f84201484384ba1d92392c22b043e1c923e7c7670fc2097c3e747bd84ba1ef23c4c789108514de29b852d10fd21ee3ca887b071221ca714c80307121db2713c8a510ca09843d14cb987a232e2508c01b142137362998dcc9b6f122c6db4d698a6235a20f5c48d03d536562468d94894f122c25345ff892617fa656c3ed195936ee0d18dba9bcf0ebc6f347c58f8a1fce7138227045a207a3f2c7f30fc9389e418821f10d138961f983f71c47228444d83870f490ed629983b49c43176c3164e1f8022014a70cc1c31a83163c2dc4a59805a29621bec16906f9224602f8373024d20f64488d408ebb08b43ae48239c32087c116883c87cf0f9c0d948219042089439a47379046089439b47c58fb21fac11187c49c3b1f643f5822f0e21386e060810899db337467689629c3321e411388209c2f1f6c3e38223100137b63a587449b3f01746cf4a5987ce06d23fbc445088e2962004c009008d1f963f587e7069e1f923f9c7f30fed37263f487e305e61f9a6a0c7eb0fce0d74388489191220d641ad871891231c541af880090df102c02c8d4100d1216e23c8dc88317216c0c5484d82260444426418b831637b2251c53509460a02436c113070e2242430c86d10ca2184433486d90de0be443645398a720a0270ac3490e9d384e4168e11905e0bcc4144e0f907608843ad486185e62182706c35d06be2192705c0ed168138260b08171012122de3d1835d0dfd10f61f8843c90b7062c0c481830e0d1e2642d825d04c21e2242dc85b04b61ee21b6c4c102260e241b6485f9176235445b82ef11451e3642f825d04c21e3242fc7bf04b6217a364c6890d91381e0b4817100c20352702c2f510c1128e42c84a29c07030c0a646b98186366a32bc52b06ba195a344c6870d12097c35c4dcd8a6a3732700cd910e9d1a1e12e82610d0d1e4e1c2879288df145423787209bab079c6ea82568dc70bb4371494d929a1aca6ffc9510d853736295887a8e971d2c6e687428e970be4177874a9bfb14d413e48438f2a210c12f887a87cb09743c342a787ca0a9a6b4c5330a6a21da03bc0770071318e18d8346831706440c2818b0df921d666b8334908b0f9414f479790fe1e5c12f88448f371e6c1c388748e9f35a43a74a8b98c631f41598a8a9057032c064882a88df11bc5c24b8b87b22e2a6f6c73502fe1e5234ec69f05da1a723fbc801069a1fda464cded11920d344534ded86b20d3c4494deb869e03446e74dd582d2085a6e9c39306f1373e1c381130c8d16061c58581030d17ce2f985ba9b4b36942524dcd85e61cf21eec3dd0805365611a8d9481bf085c10a80df036937261cd84f09b6f0c641a3441982d210626d8c329068523060d188c09b430c741638378823304640f382569b370e740a64115849a097c088811487ff0f741ff442d886210b2070c34706860384151445b88b60f2a0f5c1eb042d36560f58d229b23326c1a444a7863233a2251c4a709fa128a6bcc1850d11255e0648956999333246b64d1583ce32d266fc50d0a3612ca653c23b096916062c083b48b4f00bc173448184d612042d38d788ca73454450835f11a901ae06482290ca601aa19ec47d06790826104857a8c5300943148ca690db0bbc4364c1d86b60d7443446538ca603e2301c4e909ca30722ffc0e3043108262d182088b5b060c130860282a317fc2db413f873a337a09ec1131a4216b207dc13d02a204fa07bc0fb02a603da6c3c227104535de3ee82230f9135be11887369acb1c5c3ee82210f91356612280548ea31d44146874c9a870c6c00a4397872e13c2656c037036921be43782ed10ed00fe23f8cad007d34561ad835d114d3426007805299ff00b4015821a8b9717bc2e54cf3851a0cf2314c629009101be04f832280d711fc252400180de00040354cd5805e3792666cdb7016532ce0ca8144955b00bc1514a25888e025c0f24a21812e223a460c2891181165e1438596943b0f3c6d8495786b6255a0e7c18d039d1b3602c86cc88c30f442304a1187a23722500c0171ba527be1e68dcc830f06146bb403f830e00fa4a0c1851281277600d8dd493970f346e749bf84da36424bdc19b1a851076299841c849b097c1264979830634521ccc39919fd25ae053862492c7016420581c692bb0b2c03e82e6910b124c6ac46dd87ba0f7c293420788fe081a36dc6db11321b3c17a888489df1b7427746db8db60bec17888b28db71ba417686da92af010c1128d6c92a7146c28a845d0e410a8601a82a08dbf05a40b081468dbb1b7c36e82f105fa22d236ec6df0dba0bbc37746df85f6))) (q (q (ReplayFast.packedGroup 6 0xe941d188cf0a86233444c82fd0dd201e41b184cf0b9d0a4e1d283a7074622fa141c283007e1144027850d0a160e941d383a3117e0d1c0b885c50b9d0a0e01f8451009e143428482c705ca0a4c2e7404f8506113401f83a106ca013c14c82e10686133a027c44d007e0ca40274365889a00fc1b2834b05ca11442164365807e11c421683a306ca0e9422688990532122c1d085cf02ee01e429386e9090e0bf446683cb0afe1972245c44d007e144c28a85cf02e20ca41a3444d85060e9c1d183a5117e0d9601f82c706520d92141c32f007d09161228282870319842de827e86f30a0442c849e86c710c414c82ea8687113c228844d02e60d1a190c11f00290c0e1218108853b0d8414e83cb059a0de214ec32106c500fe1d183a9053a0e9c456803f06060d0c1b1c48b01c100fe01f848f0726356c0b48d5286870e8c1d4829d074e22b401f836107960c0c1668dd286070c5c01f429d807e0c0c18b829c861f10a41ee429d807e0b1c181829d064a0e3a14ec03f058e0c0c14e82a500620c3a14ec431053a173c03e8d2c860700fc1638302861f0d8c2e74303807e0e4c1b242e382d205c449e8380852705ac1718380809f0d141a181710a360baa01fc4d3074a0e8c1d388bf196220e41d488b3052622642aa88cf009e0cd401f82d306960c0c2e780791c650c0e1d283a3119e22641d488b3074e22fc28d842919d20ffc3aa835f13fd00fe26983a507460a4c1d388bf196220e444c8555119e013c269833505a600fa027c3a50746029c060875504520c3a01fc3a507461554467889909a60e9c45f8cb110720ea4459829309fe013c1a3851b0b9e058c03c81050dd21d54114803e809f15541d183a511320ea445983a7117e05c406c8e090b9e0c0c027455589a60e941d183a7117e121c1a383a9116615542e2c2cb193515561d283a3074e22fc1d488b309a6121c1a18299068e05c42e7850d0852100c71f427d9a6609f2187c35f061d013e14989ff056e0aa4479804f1391134e1d483a5074e0e8c45f88b309a60a6c2aa807d07460e941d38d43117d15561d483a5074622cc2aa85cf074e22fc269829905920c641e54555874a0e8c1d388bf0752155445944d387460e941d488b3074e22fc26982eb0aab0c6421644d387460e941d488b3074e22fc0b885bf0692146c24582e5099f0b241e5434b85ca0b9c28d817106950e3e17282e70a2a35321b2c37906f614546a74363874e0e8c1d488ad074a22fc28a842d063a374a1b0c4cf09a60f2a188c4290b9d0c3e281815502b613fc6d2430780f20baa181c42907fd0b0e1ef848b07950b060ea8cac85270a4c161843b05820c0c1838311064a0c3a188c3030c450c3e1e789fb0b8a2712183c2c106220c0e15582b513810b0614982c308760ea41d383a306060b04183836513ce0ad424b830110da0d82160c30305860a4c18882b513ce0b4c4ec830f19460b02188c2c305260c444f3830f0bc618f465c89a886230a4c24b82c308760f3c2aa85fb0bee189c31f83f9077e119a183c9fb056a0c42181c293058610ec1d483a306060ad42f3430392120a4c161843b07520e8c18188ed005e0c944fd83630c0e176c183430385260b0c18185df0c160d8c19289fa86070ea41d1830285870b0c502430385720c0a161c2b5052615542fa85f90b82178c304830f13e2244c1d283a3058627841698a1306560e3c098893491ef020400a486d8bba17e2188c9fb13d61554188830e8607022418145d18bb61742311c43b07520e8c27183010bb618b41dc45e78602177c2fd85548bb3150c22145c7805e014a2e2c3d7122e125c2a686228aab0e9c1d18dd685870ea41d282c2871b102465b430f888a0e941d3830e86cb0e941d3844506c6179c1874363874a0e8c271838c8623178c2fa429387520e8c1888293143e288c21d83cd12de0c047108cba85270a4c4cc8311130e24ec1d483a70746282c07783630bea17e42a685dd060210dc6d0855513a10a4e188898712760a4c47b83650bbe17ec2e242c187520e9420482c08b8b0e9c1d18a0b01da0d8a1b2c3651326287a1b2c98712760a4c47b831107520e8c2ec85c70b8a17ec2ee8365060210dc20345d9852623dc188898712760ea41d383a30bb210dc18085df0bf60d943e1840512b60f842ae89d086cb0e9c1d18495141603b41b245d98aaa100c1f089d085270c4443685d90a9a0a4c2ef85fb074e0e8c4c88052922f0ea41d3895490db0c441d483a707460c041818437010a264c50f805508060f7443f80fd0b7e38dc456455587520e9c14883d308050b0e02d82c286230c4443688f686230c4448b4307860e02140284311930e24ec18885df14160ea41d182b50552287c6e089d086230e941d185550c160c444fa8325143204c41c74311874a0e9c04c831093270ea41d18a0b056a0c0421d8a22930f0cac4fa8a0b14460ea41d18917130e264c154886d056a274447b8a1f1b83368418380851c65368621b887e93270cac1d483a707460c0c1808085011210dc21d88f7143e100c1ee805507be38dc6748882930f0e942ec85e31b8207d44c3499181ca0d8c505429387520e9c00e802f05262742436c2b71415187600b804887db00b4028403f86be00fa01bc03707d917c61fe83ca87db0fb415145bf891e0d222bfc3c5080912963b4803d0dfd) (ReplayFast.packedGroup 6 0x1a4c34683850d1d05260fe814887cb0fc41fa877084af0f943d4414984ae05bc1c1896b066a37ec287851d0966059c0a480670a420eb41d583af0886217c71287e50f95095e445838303f607f40f98df50f1e12541c1816f02ce052428b816f04ae24bc49883d109c611ac320862f06ca25844b383b10f111e3e28e817503e6086c28b816f04ae0e0c0b381fb029237d40fe888b0756091c0728407086e24bc49884e310e61e3c491891f04962472498c51702de095c1d589b9130a266c4b6492f8a2e05bc12b8383075626244de891b136a25c2439c3d109c621cc31986310af2188405784690266111c4bb488b848207f411f81f3075a1d3c3e5ca0d135625fc50381c912cd1cb61b588ef01d624ba37ec4e309ce26e237dc9db06d227a2330c39b08e61f2a1f2c3e50f21085e39686fb04ba1bf20b0c2330cc2375410b850902c10c0e06083028e7b222c1ae873c925b221c441c88306a21cf2422cdb71089072622383d109ca102c234863d1952166c0e4491780fa02046ae4913890e12da2d6c3890b59243e0ca81169213142428a84d50885241e0ca814691fb069468383e30125106618b8d5b072a1062334c11304c219a42d6860501de28fa479c8f31b0116b6089866902a216b2479c8fd08e624dc25848ed995a0ba401b45c98b920a52468c3e307c200e400a48cd89aa0d8409348b38bd618ca458c51b0a1a12d2439c4e3077111866948dbd08c117862cf85e106091d9604b84471b75192e0b687648b0306142c0447d8a6211f21cbc4cb072d13d611b864a88db020427a40db81b611b229bc53b0a6d11261c9844890db0e4c6974481874e12022cbc1a10b2d195e0bf865690bb01e42e7416182c2334220ec1a707e6107242cc39b1c591986289850b0cc2095a07ac35101e9215e45287a307122262424c42b09d520fe2978d3104f5135626884d50be120e61cd84f88fef1fdc530844b15111ef60c2818303021b0a3d8c2670226370a3cbc48904311e2e6f880468ef7062429c40f5819603d23bcc38b1461140e13085028eeb05a408345ab898214bc276424d8b5609323b2c16f0a4d1d5e5a281f517911d5604e824b03ca327467246978a5a373a2c0c52d0b0114160f382150426144c282466182be334232ac0d90689135e12f84d68ca310a4172464b83ce122a324c3e90926252231fc2f30fc518e61ae80c9045235b2313c53d0975188e3cb86230f16098442e462384b61ef2303c48718c517ee28d850d097517e625383ca8bef1a6411186968393092c6df81c88beb0d3c11880cb19920cf2153c429054d179e24383468bbf003c028423d891208f223ec47d06a638e22e2c41b0b22339209dc11104be04ea09ec389027913d6214829b05d509162a28244889b11344be84f503ea24b227ac4f5089a25f449f80a703ee0cd227ac32f089a25f40b981770a2205940b682730a3e09bc19881f30b89113622683310d9605940b6817302ee11340fd836b040a147c28881ff096e28244d3851904e609bc4fc84f509ce20fc413822d0f9911364d3816502da24b42ef89f9029204cc4b2827104ea092c22645df925a269c0b2816d120e0514097832f1412269c36585190a2209cc13a8a0309e613943b98783034e1de2226c44d0ee917161b58107096e183a0d5c59b033e111c04b83c30a9606ac44745a3875a34f22aac4450132212208fc11f063e0dea2a0c16502e60412282c16904ad140e297811307123512280c5331bd513362668ce089ff11d425c40f781ee06246a344eb8a36296410c44d3845a35ba250c761045621f224fc885195a17fa245c489042d11b60f4821288a30f842024117822e0512226c6cb04e209cc3b281a70ef501b600d812f00d910f611a8d1c86cb102c20d428f851e18940338a15135e25a448782e1825e0a76205801b13de34fc6c6428f93fa10f4287851709ee26bc4878a1512d2102c02c81a10742271c1b283ad051e225c2728a1b03fe24c400d829c851f0a14147833713da0ca450d82e107a2139465f443d82ce05bc0a589af121e0d941d7843d126204bc3ce443d8742271c28783ad0a3a0ebc0ff832b03f6286c4fe89ed132a12dc19b849b11610d9621e806707420d9221ec2ab05721d5a1d4c1a100b2152a14ec29d135e04bc05985750ace01b21d1cde101610e861d683af02b50de61f1840286cb271c15489fc868710dc277432185b20c56154833711050a7604c809705390b862238445053b26046fd89ec8527111418a428388da0f2a103c1950295056e1f0829e809f048c190403f8746013c1d483a7115a0e94459803f065e0c5c14e8d53091e05a46ad41559a4213b208cc7b505fa1a3a027c119009e0e4c6a8411987460e94027828302320e9c45f850b007e05543aa832919d105561d183a504621fe208cc3a507462264141804f074a0e8c103811911a2150429f88730526233208cc28305c219542de86490b46013c28483a502aa056c1d1834310e604646fe4343809e0e941d18547119a0bf40ec86e8840f0a0c17086510c72013c01f845f0a0a14041d2815b09fe0e8c103843d1199081e29f854711a2081c43942e1807e117c28184ff09420ad424f42078a12192432585a30c6e13ac08cc26104ba1ec442b8c93023207841038838852700fc22f850302aa13fc21d83788507013c14982830a1a)) (q (ReplayFast.packedGroup 6 0x108e21186250c7e19940e186878d360bd43f146658d5e0bd441441c3843e069c0e1463f8d4a0bd440846259c0a1afa211ce270fce1b444168887102625440d38423043e073a2e5c55d0b9622e417886f28b970bec371455d8dae223417a88a489ab030402a417988120a1c1e8844502f1119e13884d502f50016204828707a2119c31e86450c820f0c2b5862f000a067c6618dd115510e8e00d83a31ba113c61548337013211146cc855c81ff14f46c0839709e203fc28c80690669162e6bf80150646155e02782cf00c1148605f890e86f70b3c1bd40d380a2034c23b81dd080d034e028852100a603041f183c70332247c2038e41047a222471880d501a6342c0f882008a4f0e2c1c287a08a4b048408e45219b660142187c30f08b10a361468d250b960af228ec5bf1c76101228bc69d05e20bec3f7450f82c6349a258c0891501070e0e18d41083d11661838e3688ab115422c869b0fce0c1c31f445985f20bbc34f83070fdd11563f487ff0d420bb418387f082c3079c0b044539aee08b46c3444f81b2041a1d7c489194d0a8e28d83e910ba0a8a033c06711e50eb603384528757019c22743a180ce1ca21c6c06712950dae03386dc8677019c671430b80ce115204fc067013d0a3e03386648453019c683420b80ce12c20fcc06719b505ee0338526814b019c0bd406f83261b7c083406980ce114c037400b9c8612da001c00b000601a2049c43b197501fe117833a80cf0294185809300fe0a3c16981f9141a270c503890b13b60a141e882d90812372c2e085590c56019c4a7819f07b6162c222832513d1019e20489ef197a019c21b837883f30dac03f828f0662082c0fc822903ba11621b5c07f051e0cc410581f9045237ba196c8c305de22b2114c0a506160cdc4e788ff124a28444cf420b83f201fc14782d3014a0c2c04983ad075e274c19089e483f301fc147809303f20c944fb41f980fe0a3c192807f051e0b4c052803b13e6275c499890505b210246e585c10c56330c4d2417987860e320bac3c7080505be1ed83c282cf03b42aa414784860904056c86306a21cc2052c0a5012602b40fc817902ea143c1d6816702de147425b8146815b1474052850f012612dc0fc817502ce02b410c820a815b029404981f9015a08a428e850f096e1f0a114c51d0a1e12dc0338625037e24440758718815b024c0fc80a502ea143c0b3851d096e23bc05688dd012623e424d81f902ce05bc0fa88df028a239c077812f0e1107e6052817502ce042a052c0a502ce14840bc850f075e110c04884ee83c71afc34386d6814b07cc0fe81fb00fe0a3c290851702f205d40b7851d064a0b4c22e80a500c2104c46883ca82930ac44744103855e23a2023c089008d024e03f832f051d01fe03f814912d501fe08180e50292019c03f862503f203bc049878f1bf62834396897f012e111c50e863d0b36078c10288f10dcd024e0a48625020607e4077807f0e5a143c28e84bb00ce0c2c47a82ab0756024c44e88a308f235ca049c07f0a3a05d40a48093034a0864081850f02ce08a41178cd1103d07e608180e5029201fc0bc81750a1e0eb40b3816f0a3a12ec0a3c74f06d5040e0fc814900fe05d40b3896b028e040c0a4807f0a1e0eb428e84bb0e9e23ba0a3c1490c4a25ac1c1816702de0cb40988147029201fc0ba850f075a059c28e83af061612ec083874f0dfe1c0c380828d13850cb60a4896b00fe05d428783ad02ce147425d81070e9e242a0fcc1490c4a052403f850f0a3a12ec05381f9065a37ec0b38175007601fc08180190292019c0bc83ad02de1d3c4bf836b012e02c42bc8645065228342238a1c865b059c0ba803b00fe040c0a4850f075a147425d874f13d107e60b38175007601fc05381030292019c287851d06121e3c04981bd03f20cb425d816702ea00ec03f81030292019c290850f075a37e43a789c30566281c221843b0e890cb60a4807f0a1e0eb428e84bb0e9e1bea0fcc07f02ea059c053810307561c4a0a4c51d00fe143c1d6816f02f205d40b3814906d607e408385250e9d07e603f83a1029226340b7817902ea059c1b586fd128e147428787410aae12dc19681f9131e25cc474c3370aba365c6c445578e8201fc0a4816f02f205d40b3836b075a1d3c072891b0aad1d0603f83a1029226340b7817902ea059c154836a8aaf0eac2ab80bf0e821d0c1c287488293248c47e83a100fe0e0c0ba83ad02ce05bc28e81070e9e360447488f5028e0522474c51d00fe0eb447e816702ea041c3a78d81070605bc1d588e891fb248c497807f02ce05d4083838302de0eac0a387050e5a23f40ee8054925f01fc0b381751246041c28e86fd0432360420381db0c1d248e03f851d02ea1bf410c850f02ce07fc25b80c10415246e1c18df691fb01fc287851d0a4a101a47ac9c301de2492396c17902ea059c0b7872c8dfb1f0c28e807f0a1e149623b84b682930aa42ab407f8a4a05241c18df503f605342ab86fd075a0ebc03f81a511fa23d449283b10f7204cc4cf48fd85520ab415588ef00ce23c41f1824308091bf61c186fd123514960a481a50a4a145c28788fd012612bc202491f83ba01423b5c3850ed5157619b855c8aaf0eac42b8557070e0e143d4491d81fe0152445c3b1114921ce1ac834f112d1f2e23483c119851e3e1c183348d1b) (q (ReplayFast.packedGroup 6 0xf1e1e380eb81e603aa1fdc3fb08c2315424d8c4688c3126424e8c4a88971d7c0594433889610cc53e444b88660ab4616443385560ae453943fb980a300424b8bfc87a70a141438c24878f28f40778a7881d703ac5a943b394c6382c5fe43a988ea14f427943779bfe0bb436043758a26142425a42f1856618a2168c5e1111d094601183d907f5055608984c102a9079601485a6838b10cc6d140ff85f203fa0bec01b0af215ac333411b81321d6419b88fb0ae503fe176883681ef0ec43d140d38b5e15a2034c2830015019e66782d0801f368c1d48562800b034c016802b0022003c66a83ef007607e4033832f07360c941988393073a0b4c28e80ff02fa057c0938249024a07bc0f9825103ce041c2098055079602140ec81dd07a60dac0c584070a5212540f2845510c20014034827f0b72163c0e2822b043e1d2c393406990c2046c1e3826106ee0dd445e80f711710016430806902360984178800515d6118456842f195e62c041908aec800b0a241e884451a0600145584275813204bc00d8de3000107960f282f107a2115413a84e508d60ecc31e83c719522bbc6728ab287670ddc5b482a916b509d6613846117f507965b58af7078e3102092c24904aa175426883cb07a604940f28c7118be36a45db41e585e207945f18abf17ba09d45c942f198e6318457c8bb904eb0b6467841e587a2111c0f2828504ea2d845d9840b0ec909d622383d10812165c3b28b2083cb31642cb8bac824b09d409282f1089602740f2859b0c7a0ecc62e8cb918490ece225840911820f445d8875518610bc65e68abb166228445f0412585e20ecc09283d1088a165c1908b9487671024225809d118207941e8859f0b3a17ac2c988e119ca2ef2178c2f1089602740f285a10bda238463b8af116c6284461a42f196662f9455e8a11179d09d617883b304ea31d21d9c3b306422fb21d9c44b013a07942cf859d0bd6164c4708ce517750bc662d8c6f17be30bc5d784450ea909d65b28b8d18f613c462d4207803615520bec0d301fe05f414741f198820c84617406980d22b4a0bec0d3005a023c02a810103e2066c0be8067073a0e6c1f7803b0d6213ba0f8cd1d047a0f7c20240ff99aa034c01580670a3a0b4c1ce8331064a0e6c19783ef007609bc13a8273089a0bc4226827304de00b466a83ef00760214025874f092a36cc0ee83d301fe07c41d98207122a24e41e3c12f02350ece139826f1206046c0978928840f11140028321139907c64f189271202275450889de81ff26844ce83211345019e069800f19aa03fc025808f00ce0a3c28f81f11c0211320f8c0ff03ba11dc66a80d3005638ec24a80ff011e019c147827104e609bc025808503f200441f7803b08060f1c0f882071c5611341d987890c4614dc26a811b025e03da26ac3b112190ece4db895f137626b41d989748947144428f84b680cf034c007806708ee128a257c011001e0ff446644a382da10142bf840707be0b5426a833a872f0dd445e82f911710dde71388a90a6e03da1bac2ef05da235a08dc7ad1c4e046c146c2ef0f5504961908bee82371d6c46188b5114220ec1aa828c80d32b5456c832115ad019e1ba840307be0f1c1e28407092a03fc0348cd501a600ac28e832b014e05b4087804b010a07e40168011001e0fbc01d82d505a2049408d837706d6082c03385290a8a190c0f884a3072e188c3c480f788aa21843a582f905e608ac07b44a38316021425186230f121154430874b05f20bcc23080f7910603da251c08507de1154430827f0b72163c0e2846190c22904392822b05f21d421cbc39714822e6c5e28c0708c2302a1cbc18b08aa218413f85b90b7617342c182bd072e128c60381390df1128e1d8872517362f14230cc0d0767111c230439798d6302c1d8872483270ddc0c9437583ba03fa034c1f901a600ac0088cd500d20f7c2028e3b0906390c16a8335059a0c8a0fcc43f07b901a6069802b002233540348441080e100c71d83c7066a0c8c1b982d480d303fc047806883271044168406982da034c015802919aa1474034833481ff034c015802919aa01542778441087e064c48e81010a3a07e419a8397095603fc0b6806986ea01a207fc055072e13bc0698029005a10fc0c98101094607e42558cd50056147407f8d5907de00ec1d0827507650e5e069802d00aa13bc220843f03260404251891d03f20cd466a802b0a3a00441f7803b080a36d41ef832303ae0e5c1ba83a104de0ece226813f05e30bc43de83b31bfe0634347437586ea192a251c23d080a0f7c21e41f999aa034c01580550326147448e84ef005a00ec257840507be075c21e81f8884713a41dc41f9895e0fbc23c845f043a08fc0a682f108461ef428b863f0f6e1ebc3478dff06a6128a0c9c4ef00aa034c016802b07de00ec0fc840507be190c3538333020e05f40cd819303ae11e417846a781a600b40fc840507be190c2bf8db509de10fc22080550022003c35346b183ae0bc2353c2d50d3a0b4466581f08b8b102c2e2469d8182080226ac37705a107e6277843f00aa034c016802b07de00ec11e83fd09aa041c0be81650336064c0eb81f905e30bc42e541f98cc207e2178c4db0846145c31f8dff05e225340d3869c85e3206c17886a88d3b14bc10f86659c320a0231fc2fb05da1a9c35881c30d81) (ReplayFast.packedGroup 6 0x4720f1c1e3042d1c9639288208e7701841a2466980c2179a1d3c389074d064e02f81928b930a142e44155871205521d3c1890cd109ae13583a68e73208c70b45d38ba61edc3df83850f6501860b4817100c11b2635e813502662a7a2e9c5d307160e1c46946bd96822ffc0988ac886470d24191417b8a1605ea356c18f1af11a2611682270d59096e36486890d7a096c34944b189621c22399cc25186e30cc5e7810317011cc656d808914f51cbe397887c89630ad415b8a7c881b12c457042e78b9e0b9c21882a4838b10340e2471980fa10b42e745f7922e0baa279c07d05d5005600a807d09e515062a082468beb00f42fa45d38bee2362232c81d104e096c3c1439f873e053212bc25708ca1c642e9472f84c2236a38cc24904be095a389c867115209843d246e991522294179888c8d330bec17c86a08d070e7434146878d361f9c17f87e88d0702fc0a6407d80fa23da0a1c17b068d05060a18141014901860308c9a8437326410d45f3825e2c0a19ec5f3067919ee6b888068cf31c8c01e86ae88cb1c4c43541e3808600f40f1442f83de094c21784648143028444846678e1a00a20bdc5130a36147c0bd464b846a08cc0144625817e34122d3c1bb037e2922111c5a70445180e3d182f50f39169e398822d043e1e02246c40b08122e92235c48d1a39056e0ad846a8b47180c61184e71835121624285a28a7f189443245178a2e169a237c53f08dd0eae18583ab0401187e0c0867e8bef0e2446745ed807a29aa1a6c38b0ed502b6056871906b60d3439941ed9a1609540f68259002a05a40b580388b27075c65644438a8617ec22142c38b260f2c161873882b7056c115874082b719ec116868280630a940ad80310b5f0b242e744d3864a0b5225ace3502b5046e222811a842f085c2d7873b04b61cba1c6c38d09a612d210cc0370431151e0cd854719a1169e34387e68b47144c241841287d317dc35142a185d6020468c42198bfe0a7c15083e90431020e21a808283a3022434d408381060742235c6790d4608bc34c40df81be33ea232c16b03a10eee23583bb08c914e61c486e88a6f29ac2718a6e896706742a28cd086e7168c2d3402983fa00a413982470c3e360a03dc1dd0ea900a61b98247005207cc0478d091c3e014c1478cff0a26146c2468537059a01ea015c72d0c461d441f9802a882314e41408d6911a90dce029802f061e014c014808f051e07f420881fb07260b541b98334882300a402981fd0966023c1478e1f1a1201ee0f986b90ccd00ae208884704be2202014c7df009a00ac014807b048e192c0f98d3903be17b4358407b809a00bc0fe830f00f6376c0ef475590fe0c3a394c2610e511d4e46288928ea31cb431183f30f191d36624843b188d01ee686807a8e570f640bc446f88de110a03dc04d00f6337c01681d0854f0a9c22144118f1a1e62207c40f08211a9e6f6874b0e9a0bb43ad4663885a0c1a32cc40b0389187e2e3830e8c0f34d44a4843110b9142617c875289e309cc27844d38456087c39544d195f604bc5b644b5896a0e32248c4911a351286250871709a21f72250c4d309410f161e284028967144c28484b288bb146c28a845d085905f6097817c851b1eb43d1828d0f69174e130884087cb0f943dd83f70edd14c621682ea89a308bc40244678ba638721d2c54308cd024e1e680928307060c1d241ef89a207ba05ec53101790dee0c28658861f0c3c002412382460dea06ec0dd0c0d08a60d28228874f0e9c30f43a5874a1ec2280c26b0a0101fe1ab807e8c97091c33187df0c961a9a3a0c2310d8d1c562c781c08bc3178438a459d8b3a10122f0c5e1045608c443c47158fb6200411787148e730eb41a341ef83de095239acdd11a7e32f2398c799044e1df2396c7310e590e361c6873a896b12d438d47318f9e098412d87d68e5b1dcc42187668e53060c13ec52f04f91c6639a835510e11c4e12d885488271c8420945a3983a168c39845e98fb2203c0d3881e816b02d45c24499902e069c418442b8926355a0bdc49902f50f9e21583e680cf019c1e54121824217a2384ca790572311a381c70314fa06e45c34703837e06ec52347018a6a09ea37fc2b5055230b231fc63f056e0ab461446fd834a06cc114c6cb04511bee2a1843f0956119a37cc5090a2a110a2e9c5d30e6208b43a346e7879e0942293c8570a4e1ea41c3889e871b1f84112882680eb06546698e091a1e02441c680748dc7343c48346df8e2a1f6c11087c68dbb079c26346c185520ad460442238ee21d8c11187668d63142c6ec46a7843207cc10d466784aa049a325cc9901aa091a128c1bd04a118fe53982a914f1174616c83050ba2367a314cb7f1816017460745d3846208ac434405d881a017416c87850ba5189e19882d48bdb0014228830e8bd70b646e585d1060917863ae87348b7f1f343f08223101116be10b870a8b4f1cd470688788b470d6439c459f81c205c42e7441388260f2a2cec7c31af502f6299852b11ad01d603a80bc8a1b146c28684b68b270f842df45378a2614da2aac38b0f2514de209848c8a3b194c3b0874506b21d6a279c2cb0b9d0ebe2a283ae89e312340bd44d5891208dc31344c7846a348a25ac2210f9912662d1848f07951236248848d07951046208817a88c30cbc25c40ad815a21921d4c4c70751))))) (q (q (q (ReplayFast.packedGroup 6 0xad4536425b84b61e2417d825686031a64343422989c6128a108c383076213a409a84f9029a1ee203bc07716ce08a41878a4516e20adc108840306f20f8458b8b5f00ba2caa03bc229061e29145b882b704220b4c5538b75066a02241d8840306f2101c1f08e2b029a1b442938e0900ee0b3c696429188760b644e582910c5908a61148539148908a65bd8b79154e08a421d8300845308741148cab1656092c677430196e200ec5bc8211169a042425c849d01e61d82108cb2b16f6084429c8a4503b62a9c67782490d7220e43968b58842314e4522843712720c045bc843f088215245a681b9162e0f8c553808903ae164c10083ab19f62cac5af821107960ab42e8840f16cd1526595830116f22a9c2a48b7a860314e452281bf169a0c04595432386c20c8a2a4c30f148a33bc114824b16b10c061148b7b16b2092c6778aa685230f5c2e1854f0bb60a441fc834f060114e61878b7916f610ec5ac8539061e2de4019802d162e15243f481bb169a20e46cd8667047e1c4a2a4c033005e2d7c1878b79055e2dc229cc1dd086e0c3c5bc8b7b079a0fb458b81db10722a9c5ac8d9b165632ec3158ca919ee362c12482290e5a06ec5a645219692006c567451381121b9a152c2a505d5142e1c5853889a3068c6d3448b8c522e8a23ac543096d0ace2d18c0517fe138c601422983fa07cc00440bd9b9a076c05e41e3815e34046c241c78816330465d41b58aaa21ea003c007003a071c0e581b48367144c2858229036502d623a80b483a30f8425a859f058502ae1f18943080102462fb8d0d09e5014e0168032809b08dc245403380a2012c0294009809a2984563803300122f2c0488bf7037e02ac5f082b303a10246019804d14c200245e5885909a206e45be820106f20f8c06080c317b602440ed81e289a302ac5f0804d14c200245e5820101822fbc07982b10e2102ae0268a6100122f2c0558b7d037200cc563808909a21a6a170c08919ba37c430e40ab809a29845638bf9195a072c6768b96806701345308033004a008c5f082c116f900ce1708565097a02140198bf700122f2c0268a61037e2b1c055861c85c30214563804d14c2005c1704033809a29840048bcb006603cc5f7403380120214563804d14c2005c5e5803316fa008c0dc80450abe159c170cda3172d00ce00481dd08020f8c0ea81b519f600cc245404d97f201342908bf70876012c17080091796076425c84a0809b14845fb8bf900122f2c2a487df009a2df401781bb17c225645cb454980121a72290c75505c300240ee869d00a902ae15d8bee80130b8453081fb167e2f6c563812f09a22fbc0768019011228042b485650aee12f400480aa89a30adc5f742e197f20c3c5fb8bdb03f62cfc56382e1172d0c3e03d8e33061d06c632581b0897711142238be8873f0e7c1998e2e8947363469f83648923297c52b84e514c1123e03d8e32867f11041f083ad0796103c19f803088f30f3c225c447012e112a239c8a11306219a139c26f04e6183a1ffc50d07fd114e23b84a287cb012c0ec8028849b200c3e9876d044309344bc40a58096077435388610442029407f8e10814b012c0ee86a70442383c052882c874f00440284353847e01520f7c1ef1716319214cc6cf0d1619f435f83a70dad083e14c85f88367083c0d9431f916e1e9a18ec819034e20ca0a0c0c91c2502ee0ca814b0176050218dc31b1546134218dcb5315b204c46224145832a343c0a242e785da22ba151c04b03ba22ec1ae86a68447219c3d2889b0a0622a20f7c3d707b62e3a068c82b0e7e034439141419afe05020ccc2130922348a0c1c7550975050e1f287690f4e0fcc3d24107809e136206ac59112c502fe2d38a9303722e42048c5d5013901ce239883880df219444388130f46226403988a480bf2ad458581c91585012e04880c10096017c0378199011a080408380d901aa381c2ab82d310e902460cc805f1c12042a039c0730305017e048804b0a42017a048c05f017e0664048405f8182017a091c20b080d048641d80a585de20d204ec1ef0795017e0cc805f0123347c048405f81ca077407e804b00be0c943aa81f3048608fc11a885905a602340ea8549023a06c40a1860705ce02743c48257013f0be4311409d83ba021404f8c3d15b22d4c5e98c35013a0e8a04fc7e50e66123c61f83211859017e07e806f0332077419a8243047e08d4720809f062e0c6c6bf8d7d0242017c42c8dc7089a02942e9852702460d643c489b2824324fc0908918813f216403783350096077404f844d014a0d4c18e831f0b15029613889ad0056283a04fc06f066a066402f808d013d017e0cc8d7f1afa029402f82d48247149c2e98e250cf615c41f2406f86660cbc0fe806f03ba0ccc0fe81090eaa066408380d701b20cbc194847701aa048c23c81f703b2371c11181dd08a62ffc0158c1884470a8c2e985270e5e1ce4111838b0aaa08b42df472f8d920f9460944538e72088c3e282f91192114c3978c44854703641a9812301a9050e67486550546050a247c48f11920fcc42f43538a4e174c4658353118e225445f448f8fca187c1f9848e8c3f2284461835311a9123e1fa88a28547123c556802f05920a8a2b8c38907161fe20bfc17f0c3d15562aa879a82f3068c0bc41af835e35aa10bc18d0ae2022a08ec2531b8e) (ReplayFast.packedGroup 6 0x15c580416f815e15cc2ba85c10ace05bc63b8b01190e377c633416f80ae006c0368d8d00b62ed202bcaf915da33f418a400183fa20e4014804b03f604043418023061e090c072864b005e07cc0b781b1036602bc2b985750a9a159c02b800116162bb458682af1b55000601780e5015e15d4304856703fa20e4341801b00021b340e284e9178507163d482fb0721015e0d98033003a285c5838c8d18da322c1d0800100da0abc1eb810f00ae1e443bf87a70f520a5414b818d0a6a137c16e826a836704cc0978b06836306c4099812f16062c14573849709ca0abc45541b1815e15d42bc86090c5e19140c281b109ce32246c78bf283631a4c3b987bf0f520fdc17d8391191105be18d80af0aea15e4317864502de061457f8c7f19062fb400d84e708f1061627283d10f9505be6408c87190a13a40a18437077104761e6829080bb2e0c61a8ba700ba30a208bc447038d034e252868a805f00bc1208243005208dc0a4800703fa07ec03b81f3167a2d5c5bb8a43088e0f3c08b8aa51652005c12580d30b2e2dcc1698b64822f0f5c1ec8b5d192e2c52017c1fb005e001c5218aa5002e2d5c0f98b3d03fa01dc594824b01a62dcc1698b6501120712069c4e7026a1b340698262805f00bc00e8032805f07ec003802316ba05245bb81fd00ee07cc59e8b570556192c333810102de2dbc24b802f16d6061408e81170f1a0c9427c418596ae2cf4594824b005a2c543f58853085e12620b7c23f16de125c434414983f6001c0b78b5d16ae07cc59e8b6f03fa01dc1878a431072009415881b10f862c540a4818483632dbc24a81b082df07f40fd8077000e2d5c5b783e1091e100c20283a91486077412082b702de1bec1ce825a836300bc0c2cb6b064a05be5b78b7309ce222a017c8e1066e17942f185c30c7a0a5c1db8d84800f07ec01781fd00ee001c0f98a9d03922a6a023c553077100be017830f008e07f40fd8077000e13941e884690c8218bc1dc836508762c9a017c1fd03f601dc00381f3005e28e40e48a36805f05bc0fe81fb00ee001c0e4802f03fa07ec00382d316460844592416f802e07f40fd8077000e13941e881f3011221bc58c404783fa07ec03b800709ca0f440f983c1077e111c54e841b0c5618cc318854d0ac218841dd8495166e125c59d830f08a228e459880170562009414b8357008d00be0fe81fb00ee001c27283d1005e111c0b784090aa6106a0b7c1fd03f601dc003802f03922c7a017c1fb03e6001c54e8b3303fa01dc1e884e50812106c319856b00b618ac6548287163217144b181cb005e2c3c0c2816e805f001c12481fb03e62a740fe807707a2139420d862b1952258c31886210c6a16c4319856b005e06c40a684f9167204d436682650ee6005c13b81a71472192c23241b1888a0c9459a416f998a28e2017c1a109ca0f44681846301560f6424a8b3108a22cea003c00703f607f403b81f3165e111c0d183d1061e2d540118b4f050a0f5c21d81c71639008e0178032800f07ec5508a3d011207ec5508b1d00b2102c51e801703fa01dc0f98b2f088e068c49083d105ce0b845aa82f31952258c0e580071622008c0d880ab169e11441f081f91b6609041d4824304162d4c35c8361053102ae142816e800f32a40fd892103e62cbc1f1820d000e06c40558cad036634645a88441087e0cec00883ad06450bce2b18cdc85c30b9c22383d105c22c44179863d1b0a125c5a942f39952258c0e58cad169e0a141eb892a85c3008c0de82e085cf0adc5a9414182822142151c097088e37ca126c0990c7632e20d8c28909a1061601681b082ff06140bf41918322062c02586ac80630f84018421987c212d2046c075011a029464a85150731065e163885c83070f2c166841282b3126c276414190960bcc4274121824230241568a6c82430aac15c8a6481ff1b2435e8acd025e2d1a07cc3970dd10296052804b0cce03e410c888481f307740ec886100961a9c0cb822b0312199c052807b007609340a080ff024203240ac85b90afa1b0407c415983ba0a042088529090e060a07fc22b083e03fc2dc857d12ad050612681d503ba0764430804b0d4e065c11581891a12029401d85490b7216d42be85a50b3205640a080f882b3326c02581dd0d4e364471d847b0546194c40981591059093602585c6832f012c05285c7009634240ee808508aa146c6c840a583ba012c353807b05ce08740cb81d910c20294115822f10be135424483af042a07840f3824d0a120cb21d7c1dd05ce076402586a710c208ac69a81dd010a075452c8454865b0b9c0ec81dd00961a9c196886085df11dc1d7419785ce012c0ee86a705de13f443081971b9113f60ee82ef05ce012c353832d84563722177c1dd03b20bbc43041978462065c42f42ef83ba012c35382e704560cb427e82ef0fdd13f60ee87fe865b077428442e783ba0b9c02586a7007607644308189065a0d5468b857d0b72107c01d81dd00961a9c17381d910c20cb40c483551a2e15f42dc877b0076077402586a705ce0764430832d03120d5468b857d0b7215ec2f780cb116a13f4679432d80960764014804b03ba0764430807b00761a9c0c482e7065a345c2be85b90a931dec20f88a085cf0b9c3a9432d91d61d3a173c32d05f20b9a29cc7430cfa0bfc3a243ab90ca0bfc43342b5856e)) (q (ReplayFast.packedGroup 6 0x366c0178019006e003c0f9805d17b2025c05985790c8a363c624405d808e136c01b800f005e07cc273801900ba2fcc1928ac517d2022413a405d879e025c05985730af2166c3228a251b0a092424a825703b6050a023c037079e003c000802f03e607f441c804700af1ae415c87a8808f297c53f8a53088e112c23484fb194900de0078039000200bc0f9803717ea314c54b8097003202cc2b9859b144a092c5df4037807200040f9803714ba29f40e48a50806f00bc00c83d1001e00e40f981fd008e112c27184e500ce0b4c01b404780320f445eb84e510720c345f3832517d62fc41d882b71149003e01c8001005e07f40fd800f145e01741698325006e04bc57a8b091616093457e4037805e07cc5eb8add186e311c04b808901da0e8a007c1fd000200bc0f981fb00ae0b4c5138019013e0f3421d8047001e04c45708ab909c60a8c0768ad8801f07f40f9802f013e0f3421d8047000207ec51382b900321cc46288adb17aa094404b8825006e30ac1428025001e2ea2023c133025e06cc0238ac0813f027c099812f1609027e56f8131189d015e0fe8057013e02b463d409f80ae000401781fd079a027c61d8a7500320b541928c35014230ca04fc43b079a015c01781f303fa04bc55e8af3008f1394223804680af027c056840908760f3c01c8001005e07cc16a8325016212c405a80571572295c5e9801b0141015e222802f0132102421d82870002087407e8de915b2015c00d851301122e0c2f58037185103f60d1844501320f3c31e86410b36178c1e1862f14422894189829307b20f5420a84c509c2120205acbd114ee30f404b8d9c816304bc27284150c62188465c8469088e2afa056c3cf000200bc16a8325016204bc5198aff015a2bda058c3cf14fe312462080ad8032028624b8166813f00bc0fe809f18ae04bc586409f83e607f40048039000200bc1e6843b013e006c09784b11502103412885eb171223b4618409f812e28d400c8b0101da02c42ba862f197900de64b803704060b5c1684067989a322c2728c8880bb0174099813115b901762f98c4c809f00f43a1403980ba013c01c83e1080a02d4255824103ba07cc0fe81fb013e053419a834104b609c448483a51bce2114390405d80720f84202804f016a150c120800103e607f40fd805d013e053419a82d5087e1bec19f80a100ce26b204fc3e1080a0b4c19289530cd2086202ec03907c21014255804f0a8600040f981fd03f6027c1e5872100ba00c4207806109a6179a04fc3c907c21014255854300ba027c19a84570632379c14f409f85a60c944a981d080bb113415b88e4809f21fc01cc0fd03e600e4129804f03ae076c220843f03ba027c1f78001005e07f40fd821d10721ae412b840d00ce1cc41c982d30ca202b402e853f04f216e438a8516815b054c0c7806e80cf0e0c293833505aa21b41678ccf06e20b3403385f109e215041b5405d834a1ae412b81dd086e0874398839305a60c94328805d07a61cec05685cb020213740f88c38820314bc13c85b70c6e34dc327848d082e18cc2bc81010f461e7c1a880ae8203213408040ad8bd208d405641018e5214bc1e8848d1a8a105c00d80630c5618cc0d5856b14ae25145e740fd83e600e4129804f03ae076c0ee8437013e0fbc0fe821d0d7619ac34d86bf0cda1a9441c86b90dae095c34586d10a5e130c110827b0f7a0e2c41f827d088e16e42da83d10b1e16a40e0824f0352071a068ca7915221394547404f807207f441c83dd080600040f981fb1b5a048c12984d907260cd41b882d4807300040fe8039107203f201cc16b02d2027c00081fd10721ae40808237095600e40ed816d04ae10fc10584af009e08dc0db824302d238ec068816d03b6062c0ee816b021e082c17581d7032601bc02e8147125a328417a85bb137e1a92080c1db02d200040f981fb0205027e00081f303fa07ec41c86b9013e05a407e81db0202040e2ce8ce7048d040600080fd03b607740b58169046e12ac31f825b007314941d283e7007103f60b6816b02d20de4203840307ba00e41058525020d027e000809f0c7d03de3dc835b06b21c2c12187be813f027c0ee86b903fa20e407b81db04b5027e35c81fd1072101c12080010c7e03dc04f878881ef07cc129405794f204bc5164001800207641a9400183f600a43418023061e03f4121804b01ca00bc0f981fd043a000402b8335061203dc6228c4b15b22f4c62484e300360f4415140f79072012c07282d501ee040c24b83cf02022f345698c2b0262078a081cc53189a2b7427181310dfe1ea2080c497055e21a445588a30f4e16b444e82c70dc103de62a8c3115c23144157813101ed015e1f6803300460c3c169832503ca0d1402b873303e204040048c5518622e240818c42820304046138c3f0dfe0472080c10106422f32080c3d1068632f431586310bc618844708d8f1859015e61a8c4b17a631243a681ef02f230f2000c1fd107200a402583ed074e177c01981fb02021a0c011830f01fa039401781f300020b4c192839303ca0d1402b816f089a0e84092812682df05bc097817d015e18cc3228575030a159c25d806d1bd2016c63c416f836205bc05785750af218bc3228185097637a458441b195d22aec5728aab15d62b8c21d81a30e5505be2e582a904c214fa02bc16f025e) (ReplayFast.packedGroup 6 0x25e40a8836e82cf15fc3e187c508d6119a0b2c429002902ae0cf80aa805700ac659415f81ae06620aec8c90c3d054e0f38212823f13bc163811f08921c62061c8590706030c163819700ae0e3c28a8431062e0dfc4a48d0e818707741c180a501f20e2c14680c30dc502ce40080b3100a0be43f540b383ba1a8c40082fb0fd500ce05980328297121c20c41498d660be435a414390ce0bec43b412f860e0292093c8a5130621aa051c48903ce14146ea81d5008e33aa048c6611b0101f63a7806c803b14bc1c085aa800b000403e8005003a029422184ee803b01f400e80c1014a015200ec05300fa001400e810b014a1ac40ed85170c861fcc41182fb005901f603e802308b211c4216407d80fa0cac0fa845d00460c1c048407d8002080403e82d3024d01f616a833505920b1c051845b19ae01f41b1412783ca00ca085c0a509dd037e0cd80c10096042409380de81ff1b546b088a681bb06443de879480db03746098c1515962e745fe83cd0876016465d862b0c6632a42b58d8b00da1d5a06ec0dd061e29a206ecacb173a2ff460a840b19ba33bc125856d179218d40fb8cc3182d02be06c8d3a8037006c00c8a2a805b0fa4344802c80730b942e7821901ba01f2016c6a30d8e087c35b401d861e01dc6cd80230066216400e802d015e2b4460f8b7f1746302c601801b00b2067c155812f00721ea42458c1105a60ca415940af8066366c03b80af05a60cbc19281e5014a015427780e5024e1be42a3825904b6301456483fb17f60f4410340af80ee03fc0578acd18320a745cf40af81fe02bc04281dd0292050c0858ba0828703fc475814282171484567810b1801052603b83cd07a230842908acf18022e8419481f71b5e09d45e340af81fe01dc02a80e5015e15d42b3862f02920f342908acf1b1a2e820a4c14909d2324465d8b9882931a4c3d482fd077101de54f814914762d2c0a58b4908760f340118b1b16822d0c04983d7055618ac3168ca90a9e362c1fc8b2d03ee01dc24b8b44829705241878a3a82932d2c0448017163605245a0840b0cb215b41258635165a330c0fb807682932a7c66e8b1a828f1c9436f41238992048a099c23108fe18e406481a70411049e0af8774821f16f408740e189121bf201ac5431bca0a7c01a848701c203c419280eb05a903de2fb80f680d31a3428586ed070e1bca018c3e110fe11442a1850d122600c403441258c061a2a01fc03f04d1048e01f8588823b00fc0ae4117807e156a08ac03f0b0d043e01f850681a30344202410b89d2128a083c49b1b09040e0bd8d6682031d24115886a81fb012c0ee873700960774115821f0e4d03de68f82ea817705d42418474805700ac05d40f180560b0a075c02b081d037e01583a081a300ac1b540b580560c2a059c02b051d02c66ad831706f902b605683770a7d02b629f82fb1bfd027e34383010d3e0bf43ff409987d606ba04bc4871ab5019e2148d630541001e5ab80071682019c04c809701122a8204bcb57000e2d040338097013328f418783ed16aa38cc5888b1d169e06ec4ac409796ae001c5a0803b00ce2d4c08480eb056e19f2033c1dd00ce2d5443f814903b22d045a7807b147a012c5ab8379080e2c4423b8d9b00e606e403b820103c2025c3f68a410e221da4271850501e204543e8409785622d4a033c097147a026404b8a3d16ae10ec02581dd0b8e019c3f44099809607644788029162206ec5a0409796ae10ec1e6808505722a840ea801704a22c446568b4f05e206fc0008b4080cf0aac5a7405f885208643284057832e0b1c6ee402b800205cc28c851102ca1ae442d806700be1b64000805700aa09cc0ee89970056262a02fc00100ae05cc0b2810b04e6017c4cb40678002114a02fc0010d9609c413788e3131606f4396405d863e35d46e2870680af0c3c669805680b70a1c02d855080af05dc291805705d60004229845080af1464288805705a613dc02b82d304e20014365816502da09bc00085170296096c47281b91315015e00281730a22059428f862705aa1134082832f064a0d1c3a78001096d00ae138826f0055011e1f180de80730a2404c8ccc806f07740258716805f0d3c1da400f85a629d2004c40900b6330c69f806c800300040fe800f006e00e451a81fd00022a64540802f03e6002400d8daf14a900e60178019008e00e401b81fd191e31540f98009001e017c6d78bc0808f00bc00c81f303fa00dc0048097001e02cc2ba8567008e10ec5e18d8d1619011e15c86b903e607f401b8009001e00e400087a503ba1be43458089081a2adc12a824b0f0d00de00781fd006e011c02e883900ce139402b406780ba011c01b800f03e607ec10e8d9b079e0ae421d87a50ce619c43b481dd03ae076c0de868b0eee1e4404481cf15722abc1ea811680bb011c000805d00ce138c2728a7a80cf00dc1e7800f000200bc0f9806714ae112c00d8a2a80cf011c01b8067092e027c1dd40a187620e4204fc6410c5e10ec1dc4067800207cc52d81c9149d01760fe8839008e00dc1e7800f0072000401781f3043a0b4c192839d0fee017423487a90c8a03dc3848579145a2774542405d89ca12440688a75016a363c1438409087603f2023c037000200bc0f981fd008e017452f8a7f09ce2a541928a3301a22a1c6c78d0113b9017601b82b903f6))) (q (q (ReplayFast.packedGroup 6 0x1e941cd88a90da6063c17a806300ca021c40a800d06f61d1400a805181d6057200ac745018a13bc1928655068e0a6c28d804d01720052026c19b00a20412006c26d0022226c1ce87a5022622841cd88a90a5a0e0c33a86770c22184c2cc85fd022e18dc1b7836d01360c2400680cf018e03344498745105e195467486490471003602d800d09ae175c30c82c508420732008c04d0da60764433807b002222a203dc6d300961d140468028802322841ca84cb00f60764433814f0022030c239407b80961d14450816f06a2052c449404d810a03d2022c2450e2500a60c4852f09b609dc389827f0b76160c30b87a50052088c450865706f60e2c0c388a706a203ec0ab889301de03b404b82170da6004c7044029831214bc26d82770e2609fc2db86370b76185c3d288a10cae0dec4538351112600a444d8097008a042c70484ee808b01140c4852f09b609dc389827f0b76160c3d2822311420e2c09d8393198e2142022c8a1031214bc26d82770e2609fc2db86370b76185c3d2865706f6229c1a88893090e00a444d82c71ab60c5c17140298c2e0dec2d985830312099c08984390052039c043811c806f077414680130966013426a84f510c2078402480f9086608840a0403383ba00640258a4105f2051a010c04b0041009612c825303ee0dd2011c013058238243cb402183ba04ca009c04b0e1a0f94047802100f6008c0198169014a04bc28d88b100263854307806c8043029403c802308e214c200fc7430462228a00bc017000230040028a7d18a6007c21b86b103b6110c5d58add08163374044856d02b600b431a84c7082e07dc1e88c54803f001453e8add0112005c00080b7003e0424258867c803f000400280171802311c25881ff18aa117c24d84b901fd005e56e800514fa005c0428001180202dc00f870305822eac61684331b4600943c5401f975602dc0028095028a001c53e89b100b206840258017010a07646d1870f006e19bc37b85630aca00840968129195e12f42dd8045003e047204ac00103fe025205bc00514fa000460080f3188d02561fd81768043008404a854a8133119c025803f00220eac35f403f843a059c01f40678b2617fa01fc1dd002221a423387c51b2a08743588d1d007e06b405684cf05d100fe35886dd1082077435f80d7043a203c237807110d6130c29580670c4a095c3c88181022200fc308865b02b22192033c1dd01ae212407280ac802710d427540118f8a0874233804b032e019c6af842900260044236808109e60c4467a82c908d5004e0258d5f085204fc00983a7016e036c0f480990a1e32d4152413f809605946af406788ce012c0cb87c5043a08b428b80670bfe164c215406780ce33d468e84510d61019e03387d10852358c4ae82eb02d602046ae850f02be216409f81e10fda08843b4406781ae1b7468a81530d6233d4033419781fe08b404f4159871605641bd4181830206343c8419582f614e20a4c14905f60bf441d41938d161afc36b81510d9d03ae1218461066203aa0c5c6bf0d3608ac33e40b181621d3a0c2c3671c520d341c3877282c70fc41fa80b2829b012c520413987f605cc2588746826712842f082f908cd04c6253820f085a16ba095c3c50015047e120854503b233440ed8163015221fc1ff82eb09dd043601e8018815311dc20384770152000420287c307be0f840ed810d03ee0852086c60f1b6201f207ac393023d03ae187810881cb012c71b40a9861e0004199810881470ccc03b80a3065e29ac514813100da0ec40a687a28147002416a806d055229941f08451095a12a4075828280130cbc1698a71145229bc533862700ee0024531407f891233ea014c4c10a5e0624089826107120544281807f005204e203fc15106da0da4689404990c20a3413080f880331ffc00c86a105f61fa200cc019009100a6054864f0e69006600c876f0ffe01fc42c880704c21de200cc39f100e06541ce801904ba33e43ea4019803200dc3f4835f005101fe01b835d0033006405940298ffe28c41c2808d0ff5006601b87ff00fe006403683510fea121c014407f84ee00dc025821d1aca1224014cd810052201a024c1d90fb900a613b80e50fd20d6c0368d6501461f5412e8a31070a030c3fd40198fd200dc3ff835b0fd200643fa8277009600a410e87ff0a76107c2dd82ed0c2e1fc4086876f06f62504403814b0ff5006603f821d026616e42be85b5006e032c13b804b005206241338085030a1ffc1a880f51306345c053801907060094024855f0dc617743b7830502560b7c08b4185843a04cc2dc857d006e06241aa82ad1a2d04ce20f87fe80ff087401b807f016608dc3ff87c9083e0d44695407f83120cf46dc405782661b5c0ec81330dae22940ee88a910d608bc1ae812700fe0e0c44b81850a4e0c5c02b4133914a062c17f88a9026606143d4418b914a076c17f88a88267077436b88a506ba14cc099889f1282185430d857d0b7a38f443587ed046200f40368639046620ca099c8a503ba1b5c17a888d08523364163881905ca0a2c3f6803d0bea04cc44b8d4b1065015e0ee805701f10616452886b06ba08bc4c183831c0505f6656806682f705ec17d82fd0eb505ee34082f90cfd05e600080de82ef12e40594173878e0eca0b7c04b03ba14720b6c48708ee151412084b682a3) (ReplayFast.packedGroup 6 0x10fc2a180a90016021401a830f07fa0004014804b096e38c404881ed06061ae4242805b012a01fc15f8059000618fc0a88080806b0ff401a800b8002150c32e80a91226002c164805e813f0b4c3284087813e021c63440a1807601e2034c0690025003e43588a50a76003a014c54303ae00a467d8489015212da034c527008201a2046c08d00e208b404240638bc20bec031409f85760abc541408795260ac463e4079800a00260018a2900f229b4537800914d610ec21186330c1a04d427480a100d901e60048a6b145204d453784e900f201b453883b10722182c3188d29149501e600080a280b70d840c1404b817636d2023c04b00821c6a012c07905f20092008c05b03220044043401785fa0be400b402585f60092015c3ab008d008e0a1802a80230634011400f801e004200ec00f0039027600781928137003c0924097801e065204ac00f0b95024e007818a811f003c0bd408d801e357a045c00f0291021e00780dc80d3003c0344085801e02b2040c00f01a501fe007825a80f7003c0bf4079801e046203bc00f0cf101d6007809e805b003c0164071801e145a032c00f1625018e007815a80b7003c3de4059801e1b6a02bc00f09dd015600781de80a3003c34a404d801e1aa2025c00f0d09012600786f0808f003c35f4045801e1b5a01cc00f0d5d00de00786a48067003c3684031801e1b92017c00f0ddd00ae00786c4804f003c36a4025801e1a42011c00f0d1d008600786f48037003c3554017801e1b0a00ac6eb001f00040074013830a1ff41a687f8801f005400981d9001e077400b887f056a01b200bc01500260764007804b03ba0214090817501520f7433184550d4e010c53880090a6e13e407c4015802638240ec800f03ba008400b879700460de42fd804b03ba005418386a6802f00cc025814705f203f200ac1dd010a1154183822b10c1003e0098d0f1c12012c0ee800f08ce05343cb81eb004600ac1bc8663006d003e0ee800f002a14f427f80a90255005600780131a1e38240ee800d002a3244015802504ad00560ee800d009602a420183dd07c20c1c3a580f90566004c0ee8331002a01240b9400f83ba0034025807d080e32440098d0f03ba216400a804904ae01e41b18d490139001e0098054800729fc0008a63000e02a4017800315020f445268cbb0c62188452b810714f1001e00b800314fe0f340008a6314562934049862b0c5a32a42a789630396003c00d8703195a10cc00383f8801f005c0008a630006006422180b3000f127453c40038062001c21b802f006207ec53f80a9150228ac526840b00b2000c5238401004e072c4b18595195215643158d29001e29ea013c07f008d000e21b803114fe29342058a2b005e295c0548a81088e0f440fd8a630346081443f8a730c7e0a141ed8027015616342e485630b420bdc001888e8063005c21d8a7e805f07d400381f70002042425c81388037005c1ec8a4707ae29cc1de83cd195a072c20b8a2b01aa2932003c02f14fe001c0008a6301522a045268a2b003600c421b887f14e60c9453b811b14f100c602c840b15020f4465d862b0b82003e00782c505b200c4539402f94fe29ec00380a9150229345158a2700360f4411440298a86364c67581d701c1004636b80110a860774014855d0cba0fbc45287ed03ae20640be823d1066070c01d8302805300442a187ed031a09dc0ee8749020200f42ae84290cba0fbc33281a500720b241658e430be202d4041821b063900460c68277007e0a042dd8617005222ac0c68011112e0774452855d005e344416383830102017c3288d51054d004600881dd0aba34440b58393015d00a613b803f1156077445280110052049c439855d08da247c060842901ee347c09840298a4e00446aa81dd0aba10a471b865e803b1c0413c818d0da9004645580570e91003635c87a5003a0034428800110b222a412f80df00510036000801d03a620540ec86d300e20584417800d099a22a402680110d72388c66885450032229c1138bff008a01542f68744809b09b4008889b0d721e94450801d033a066c369874500e2032402d869680531d1400886b91c460074006802903b21b4a014c70d021a29ea00ec8590d72004444d88a910ce00343d28151057e0b5200ac01300e900361cd88a9001a012c3a2801510ce0e74014401583b2003645086d3031e0e6c45483830022226c1ce87a5001a219c111871302a2018c689801d08120f4417a8cbd193e0b12006c39b11521b4c1ce87a50022226c08988a1031e14b41c181d3102a00341368071002a0dbc1b6804d02aa048c2c0813d07a2111404d8339197a22cc189404d8022226c3d2811311420e6c454852d0706097c4288161105e01143a280c900b6191a022c7a51152097c4288161105e2284008889b0336011411f80c1114e113c2808892802b063c30086050bfa15bc2c281150c22022c09b80c506f600ec05380e712f61d12006c39b11521b4c1ce87a5010e019403188a105ea13bc008889b0226063c40a826d001a0dec00a81150c0a0dbc1b682bf0612016c3a2805101b20d2c674829b0a36173c48b804c80b72284329835102da224a00ac8a1073a1e941cd88a90da6063c17a806300ca021c40a800d06f6031400a80cb0192194c07480e7112620bc2f3823b064e01da00ac8a1073a)) (q (ReplayFast.packedGroup 5 0x4c12080788027006c1128013003a0bfc4054013806a008400982ee8037013400d82f9006d008600880208033006411f80348043204c02b80368033037c01a40178f8200640284015846601b2009c05d009e016c01a4011802200ac0038017002a008401d802500aa003c03d835f008608c4536823310b2014c05e806a802300ac00b80150042004401a8003002617846dc80230b72173402a803f1ac60d7c14582bc80270d64001802500c600fc17c82fb19b2260c1c380128057005c00a8179006a000c007822d00560d644c182fb05f2009401f838719b2004a015c01502f2000c007822d008e00d400b8011004200fc015802d008219940d28082805700fc0bc803505d20b246b18017002a00440078003045a36e42dc864d08fa0bf41078030802f1a0c0038015004200ec02a835f002e2a32011c055002f010c00740038006005c011401985fe0062010c49500550056024801505f6008202fc11f11d5017608f803a80570fdc015405b9ac600fa02cc1cb00690116452804500af0bfc006404985fa0be4024402b82c60062001c00300550036001800c8033000c00c40558006023a029c0030115008e0018022809f000c43f404b80060de2012c0030049011e0018d68807f000c02b403b8006101a01ac00300a900be001871e805b000c01740218006008200dc00300350076001880c802b000c46a401380060052007c00300e9002e04b80038d72076c007801d00160004001806d007e004c031401d8016000400181d7093e1d3c009c30f1c35003e007800b061e016a007c02d0016004c21f8441000615fc000800700fa01741b9883d0012075c42c800f056e0984297806500ee0344078845108fe12fc062817105d6040c00e806f006a0b6c39e402d80260004036400b83b61be4358800b0002000c00980790076011c0168e1b016201b2023c00100f200ec00182d3064a386c036874f00c20d1a016c0010016004c03c88590d7201a416a8acd18320afc04482b90139004e001803f0e720bec016400b80160004001801300fa028470d400b90b21ae400981db009e000c00581db013e0232009c0e309260d2400080668017002c00380530d6210f2005c001008e012c00981d7093e000c0ed803f0016013e001803f000233d43588d1d00c5012e023804f00e1011e001804b00b2011a02dc0c10002042202cc04f0006076c046404f9aa21972025c0bf0b26000c0ed800b007d011e2e9822d046206d411c8704806b01640428151013500a60278032803b099c087801c8007076c001400f801e0e340048043008d002e0438a8a8007000c2ec8425084e000c1418dda8007) (q (ReplayFast.packedGroup 3 0x8c006800f007601941f98c1f159e2e8400580150051002e0028ced0011000e00c80590006012c009803e8007001400080070012008c00c800300e60114006800b0d720202005c2611921001e00080070016037c00d400b800a0c0c003c00b001e000400380170032007c006801505fe009a003c003003a001a005c0110032003c0058002803b003417f8092801708ac005401583960052009c0830025006e00880988033090402f4015806a0bfc0058013001e107417c8039001e002c118835d0029005e0e98012800f001c3a180330fce00f411580088027005c00c801b002600bc17f871c802700d4010801b007a) (ReplayFast.packedGroup 0 0x140008e1b0002001c00180050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18656 : (runProg 6 (evenMask 217) (s18656,get4 s18656 0) p18656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u102 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u114 114)
  have u38 := (R u102 Z1924 102)
  have good : Claims4 f s18656 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5308 u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z6680 u108 108),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z7640 u94 94),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3738⟩,⟨⟨(R u79 Z344 79),Z5752,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1631 u24 24),(R Z6838 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z3037 63),(R Z7845 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4748⟩,⟨⟨Z608,(R Z6070 u70 70),Z608,Z608⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R Z7030 u70 70) u108 108),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,(R u63 Z3239 63),Z4913⟩,⟨⟨(R u15 Z760 15),Z6436,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2347,(R Z7345 u94 94),Z2347,Z2347⟩,Z3452,Z5125⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5604 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1400,Z6708,Z1400,Z1400⟩,⟨(R u63 Z2821 63),Z7686,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3774⟩,⟨⟨(R u65 Z450 65),(R (R Z5783 u100 100) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6890 u70 70) u94 94),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z3094,(R Z4781 u84 84)⟩,⟨⟨(R u79 Z658 79),(R Z6126 u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2121,(R Z7076 u85 85),Z2121,Z2121⟩,(R u127 Z3260 127),Z4980⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6502 u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2401,(R Z7431 u85 85),Z2401,Z2401⟩,Z3561,(R Z5152 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z5653 u100 100),Z160,Z160⟩,⟨(R u90 Z1433 90),Z6745,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u88 Z2903 88),(R (R Z7721 u94 94) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3845⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z5855,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R Z1892 u38 38),(R Z6967 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3127 63),Z4851⟩,⟨⟨Z704,Z6242,Z704,Z704⟩,⟨Z2230,(R Z7107 u94 94),Z2230,Z2230⟩,(R u127 Z3294 127),(R Z5016 u100 100)⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z6583 u108 108),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u49 Z2518 49),(R Z7487 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3642,(R (R Z5218 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5709 u100 100),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1516,Z6817,Z1516,Z1516⟩,⟨(R Z2986 u42 42),Z7786,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3879⟩,⟨⟨(R u79 Z556 79),Z5968,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2015,(R (R Z6991 u70 70) u94 94),Z2015,Z2015⟩,Z3188,Z4881⟩,⟨⟨(R u79 Z743 79),(R (R Z6308 u85 85) u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2263 u42 42),Z7146,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3357,Z5054⟩,⟨⟨Z1235,(R Z6623 u118 118),Z1235,Z1235⟩,⟨(R u113 Z2623 113),Z7604,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3694,(R Z5267 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5312 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1366,(R Z6686 u108 108),Z1366,Z1366⟩,⟨(R u49 Z2706 49),Z7657,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3745⟩,⟨⟨(R u40 Z366 40),(R Z5765 u100 100),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6873,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3051 127),(R Z7849 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4757⟩,⟨⟨(R Z615 u108 108),(R (R Z6083 u70 70) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z2083,(R (R Z7034 u70 70) u118 118),Z2083,Z2083⟩,(R u127 Z3248 127),Z4919⟩,⟨⟨(R u15 Z764 15),Z6448,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2358,(R Z7352 u94 94),Z2358,Z2358⟩,Z3462,(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5609 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,(R Z6719 u70 70),Z1404,Z1404⟩,⟨(R u127 Z2840 127),(R (R Z7700 u94 94) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3799⟩,⟨⟨Z470,(R Z5787 u100 100),Z470,Z470⟩,⟨(R u40 Z1823 40),(R (R Z6921 u70 70) u94 94),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z3099,(R Z4809 u112 112)⟩,⟨⟨Z676,Z6146,Z676,Z676⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z7080 u85 85) u118 118),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3264,Z4989⟩,⟨⟨Z924,(R (R Z6515 u94 94) u108 108),Z924,Z924⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7440 u85 85) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3589,(R Z5156 u100 100)⟩⟩,⟨⟨⟨Z164,Z5662,Z164,Z164⟩,⟨Z1447,Z6775,Z1447,Z1447⟩,⟨(R u49 Z2929 49),(R (R (R Z7725 u94 94) u108 108) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3858⟩,⟨⟨(R u15 Z518 15),Z5860,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1900 102),(R (R Z6971 u70 70) u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3152 127),Z4858⟩,⟨⟨(R Z720 u94 94),(R Z6250 u94 94),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z2240 u108 108),Z7115,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3316 u112 112),(R Z5020 u100 100)⟩,⟨⟨(R Z1048 u22 22),Z6591,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2534 113),(R Z7573 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3649,(R Z5244 u84 84)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5715 u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6824 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7791,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3886⟩,⟨⟨Z575,Z5996,Z575,Z575⟩,⟨(R Z2027 u104 104),(R Z7006 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3197,(R Z4894 u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z6336 u85 85),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2300,(R Z7158 u108 108),Z2300,Z2300⟩,Z3376,(R (R Z5063 u84 84) u100 100)⟩,⟨⟨(R u90 Z1264 90),(R Z6656 u108 108),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2634 113),(R Z7621 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3703,(R (R Z5274 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5465 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,Z6692,Z1382,Z1382⟩,⟨(R u113 Z2743 113),(R Z7676 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3758⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5775 u100 100) u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1786,(R Z6877 u108 108),Z1786,Z1786⟩,(R u127 Z3062 127),Z4765⟩,⟨⟨(R u15 Z621 15),(R Z6092 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2105 u42 42),(R Z7057 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3252 127),(R (R Z4927 u84 84) u100 100)⟩,⟨⟨(R u15 Z768 15),(R Z6474 u108 108),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2374 u38 38) u42 42),Z7392,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3517,(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5615 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1414,(R Z6728 u70 70),Z1414,Z1414⟩,⟨(R u127 Z2849 127),(R Z7704 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3814⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5826,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1827,(R (R Z6938 u70 70) u85 85),Z1827,Z1827⟩,Z3115,Z4830⟩,⟨⟨Z689,Z6156,Z689,Z689⟩,⟨(R u106 (R u98 Z2180 98) 106),Z7098,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u63 Z3269 63),(R Z5002 u100 100)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6521 u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u40 Z2465 40),(R Z7460 u85 85),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3604,(R Z5183 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z5669 u100 100),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1492,(R Z6790 u85 85),Z1492,Z1492⟩,⟨(R u113 Z2946 113),(R Z7729 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3862⟩,⟨⟨(R u15 Z531 15),(R Z5865 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1923 u97 97),(R (R Z6980 u70 70) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3163 127),(R (R Z4864 u100 100) u112 112)⟩,⟨⟨(R u15 Z726 15),Z6280,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2249,(R Z7122 u94 94),Z2249,Z2249⟩,Z3321,Z5044⟩,⟨⟨(R Z1181 u85 85),Z6599,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u49 Z2546 49),(R Z7582 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3663,(R (R Z5248 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5739 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6828,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7806 u118 118),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,(R Z4149 u100 100)⟩,⟨⟨Z582,Z6016,Z582,Z582⟩,⟨(R u40 Z2037 40),(R (R Z7011 u70 70) u108 108),(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R Z3224 u118 118),(R Z4899 u112 112)⟩,⟨⟨(R u79 Z751 79),(R Z6348 u85 85),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2338,(R Z7166 u108 108),Z2338,Z2338⟩,Z3397,(R Z5071 u84 84)⟩,⟨⟨(R Z1287 u81 81),(R Z6667 u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2664,Z7627,Z2664,Z2664⟩,Z3719,(R Z5289 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5472 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1392,Z6699,Z1392,Z1392⟩,⟨(R (R Z2777 u22 22) u38 38),Z7682,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3763⟩,⟨⟨(R u1 Z415 1),(R (R Z5779 u100 100) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1808,(R Z6883 u118 118),Z1808,Z1808⟩,Z3086,(R Z4773 u84 84)⟩,⟨⟨(R u79 Z647 79),Z6106,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z2112 106),(R Z7069 u85 85),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3256 127),(R Z4935 u84 84)⟩,⟨⟨(R u79 Z789 79),Z6491,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z2383 102),(R (R Z7423 u85 85) u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3536,Z5146⟩⟩,⟨⟨⟨Z139,(R Z5643 u112 112),Z139,Z139⟩,⟨Z1426,Z6735,Z1426,Z1426⟩,⟨(R u40 Z2865 40),(R (R Z7710 u94 94) u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3829⟩,⟨⟨(R u106 Z489 106),(R Z5834 u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u40 Z1837 40),(R (R Z6960 u70 70) u94 94),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R Z3121 u108 108),Z4838⟩,⟨⟨Z694,Z6166,Z694,Z694⟩,⟨Z2193,Z7103,Z2193,Z2193⟩,(R u63 Z3273 63),Z5010⟩,⟨⟨Z978,(R (R Z6528 u94 94) u118 118),Z978,Z978⟩,⟨(R u49 Z2510 49),(R Z7478 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3616,(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5701,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6812,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2956 113),Z7770,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩,⟨⟨(R u79 Z545 79),(R Z5871 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u40 Z1978 40),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3175,Z4877⟩,⟨⟨(R u15 Z735 15),Z6290,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2259,(R Z7127 u94 94),Z2259,Z2259⟩,Z3326,Z5050⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z6611 u108 108),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u49 Z2598 49),(R (R Z7586 u94 94) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3689,(R (R Z5258 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5748 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1627 u24 24),(R (R Z6834 u94 94) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7815 u118 118),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,(R Z4734 u84 84)⟩,⟨⟨Z590,Z6028,Z590,Z590⟩,⟨(R u40 Z2047 40),(R Z7026 u70 70),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R Z3228 u94 94) u118 118),Z4908⟩,⟨⟨(R u79 Z755 79),Z6416,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2342,Z7171,Z2342,Z2342⟩,Z3418,Z5101⟩,⟨⟨(R u90 Z1324 90),(R Z6674 u108 108),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2668,(R Z7632 u118 118),Z2668,Z2668⟩,Z3727,(R (R Z5303 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5309 u84 84) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,(R (R Z6682 u108 108) u118 118),Z1341,Z1341⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R Z7641 u94 94) u118 118),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3739⟩,⟨⟨(R u79 Z346 79),(R Z5762 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1655 u94 94),Z6852,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z3045 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4749⟩,⟨⟨Z612,(R Z6078 u70 70),Z612,Z612⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z7031 u70 70),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,(R u63 Z3242 63),Z4915⟩,⟨⟨(R u15 Z761 15),Z6440,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2348,(R (R Z7348 u94 94) u108 108),Z2348,Z2348⟩,Z3456,Z5126⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5605,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,(R Z6711 u118 118),Z1401,Z1401⟩,⟨(R u63 Z2826 63),(R Z7687 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩,⟨⟨(R u65 Z452 65),(R (R Z5784 u100 100) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6896 u70 70) u108 108),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z3095,(R Z4782 u84 84)⟩,⟨⟨(R u79 Z659 79),(R Z6128 u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2135 u97 97),(R (R Z7077 u85 85) u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3261 127),(R Z4981 u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6510 u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7432 u85 85) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3572,(R (R Z5153 u100 100) u112 112)⟩⟩,⟨⟨⟨Z161,(R Z5659 u112 112),Z161,Z161⟩,⟨(R u90 Z1436 90),(R Z6746 u118 118),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7722 u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3847⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z5857 u112 112),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R Z1893 u38 38),(R Z6968 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3128 63),(R Z4855 u112 112)⟩,⟨⟨Z710,Z6244,Z710,Z710⟩,⟨(R Z2236 u108 108),Z7109,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3295 127),(R (R Z5017 u100 100) u112 112)⟩,⟨⟨(R Z995 u24 24),(R Z6584 u108 108),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u49 Z2524 49),(R (R Z7488 u85 85) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644,(R Z5236 u84 84)⟩⟩,⟨⟨⟨Z249,(R Z5711 u100 100),Z249,Z249⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6818 u94 94),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2987 u26 26),(R Z7787 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3880⟩,⟨⟨(R u79 Z557 79),Z5982,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2016,(R Z7001 u70 70),Z2016,Z2016⟩,Z3194,Z4882⟩,⟨⟨(R u79 Z744 79),(R Z6316 u85 85),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2264 u42 42),(R Z7147 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3372,(R Z5060 u84 84)⟩,⟨⟨(R Z1259 u26 26),Z6626,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2624 113),Z7606,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3697,(R (R Z5269 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5439 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1369,(R Z6687 u108 108),Z1369,Z1369⟩,⟨(R u49 Z2707 49),(R Z7658 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3746⟩,⟨⟨(R Z374 u24 24),(R Z5766 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1765,(R Z6874 u108 108),Z1765,Z1765⟩,⟨(R u127 Z3056 127),Z7850,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4758 u100 100)⟩,⟨⟨(R Z616 u108 108),(R (R Z6084 u70 70) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z2095,(R Z7035 u70 70),Z2095,Z2095⟩,(R u127 Z3249 127),Z4920⟩,⟨⟨(R u15 Z765 15),(R Z6450 u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2364,(R Z7365 u108 108),Z2364,Z2364⟩,Z3465,Z5135⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5611 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1411,(R (R Z6720 u70 70) u94 94),Z1411,Z1411⟩,⟨(R u127 Z2841 127),(R Z7701 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3810⟩,⟨⟨(R Z480 u26 26),(R Z5788 u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u40 Z1824 40),(R Z6923 u70 70),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z3106,Z4810⟩,⟨⟨Z678,Z6148,Z678,Z678⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7081 u85 85),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u63 Z3265 63),Z4990⟩,⟨⟨Z937,(R (R Z6516 u94 94) u108 108),Z937,Z937⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7441 u85 85) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3591,(R Z5168 u112 112)⟩⟩,⟨⟨⟨Z172,(R Z5664 u100 100),Z172,Z172⟩,⟨Z1452,(R Z6781 u85 85),Z1452,Z1452⟩,⟨(R u49 Z2932 49),(R (R Z7726 u94 94) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3859⟩,⟨⟨(R u15 Z519 15),Z5862,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1901 102),(R (R Z6977 u70 70) u108 108),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3153 127),(R Z4860 u100 100)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6260,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2241,(R Z7116 u118 118),Z2241,Z2241⟩,Z3317,(R Z5032 u112 112)⟩,⟨⟨Z1129,Z6592,Z1129,Z1129⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z7577,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3652,(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5716 u100 100),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6825,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7792 u118 118),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z4009 u100 100)⟩,⟨⟨Z579,Z6008,Z579,Z579⟩,⟨(R Z2028 u104 104),(R (R Z7007 u70 70) u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3199,Z4895⟩,⟨⟨(R u79 Z748 79),(R Z6340 u85 85),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2301,(R Z7161 u118 118),Z2301,Z2301⟩,Z3378,(R Z5068 u84 84)⟩,⟨⟨(R u90 Z1265 90),Z6659,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2635 113),(R Z7624 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3704,(R (R Z5275 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5469 u100 100) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,(R Z6695 u118 118),Z1388,Z1388⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7679 u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3759⟩,⟨⟨Z406,(R Z5776 u100 100),Z406,Z406⟩,⟨Z1787,Z6878,Z1787,Z1787⟩,(R u127 Z3063 127),Z4767⟩,⟨⟨(R u15 Z622 15),(R (R Z6095 u70 70) u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2107 u42 42),Z7064,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3253 127),(R Z4932 u84 84)⟩,⟨⟨(R u79 Z785 79),(R Z6476 u108 108),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7417 u85 85),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3521,Z5143⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5616 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1421 90),(R (R Z6729 u70 70) u118 118),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 Z2850 127),(R Z7706 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3816⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5828 u112 112),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1828,(R (R Z6940 u70 70) u85 85),Z1828,Z1828⟩,(R Z3118 u108 108),(R Z4834 u112 112)⟩,⟨⟨Z690,Z6160,Z690,Z690⟩,⟨(R u106 (R u98 Z2182 98) 106),Z7099,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u63 Z3270 63),Z5006⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6522 u94 94),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u40 Z2472 40),(R Z7462 u85 85),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3613,Z5185⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z5670 u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z6791 u85 85) u118 118),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2952 113),(R (R Z7730 u94 94) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩,⟨⟨(R u79 Z539 79),Z5868,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R (R Z6983 u70 70) u94 94),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,(R u127 Z3164 127),(R Z4865 u100 100)⟩,⟨⟨(R u15 Z727 15),Z6284,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2250,(R (R Z7123 u94 94) u108 108),Z2250,Z2250⟩,Z3322,Z5045⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z6600,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2594,(R (R Z7583 u94 94) u108 108),Z2594,Z2594⟩,Z3665,(R (R Z5254 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5743 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6830 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u106 Z3003 106),Z7807,(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4151 u100 100)⟩,⟨⟨Z585,Z6019,Z585,Z585⟩,⟨(R u40 Z2038 40),(R Z7015 u70 70),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R (R Z3225 u94 94) u118 118),(R Z4900 u112 112)⟩,⟨⟨(R u79 Z752 79),Z6404,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2339,(R Z7168 u118 118),Z2339,Z2339⟩,Z3412,(R Z5072 u84 84)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R Z6668 u118 118),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2665,(R Z7628 u118 118),Z2665,Z2665⟩,Z3722,(R (R Z5299 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5484 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1393,Z6700,Z1393,Z1393⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7683 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3764⟩,⟨⟨(R u1 Z421 1),(R Z5780 u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1809,(R (R Z6886 u70 70) u85 85),Z1809,Z1809⟩,Z3087,(R (R Z4774 u84 84) u100 100)⟩,⟨⟨(R u79 Z648 79),Z6108,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z2113 106),(R Z7070 u85 85),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3257 127),(R Z4936 u84 84)⟩,⟨⟨(R u79 Z790 79),Z6492,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7425 u85 85),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3553,Z5147⟩⟩,⟨⟨⟨Z141,(R Z5647 u112 112),Z141,Z141⟩,⟨Z1427,Z6736,Z1427,Z1427⟩,⟨(R u40 Z2871 40),(R Z7711 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3830⟩,⟨⟨(R u90 Z491 90),Z5835,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1838,(R Z6962 u70 70),Z1838,Z1838⟩,(R Z3122 u108 108),(R Z4839 u100 100)⟩,⟨⟨Z695,Z6167,Z695,Z695⟩,⟨Z2212,Z7104,Z2212,Z2212⟩,(R u63 Z3274 63),Z5011⟩,⟨⟨Z979,(R Z6530 u94 94),Z979,Z979⟩,⟨(R u49 Z2511 49),(R (R (R Z7481 u85 85) u108 108) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3618,Z5190⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5704 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1503,(R Z6813 u108 108),Z1503,Z1503⟩,⟨(R u113 Z2958 113),(R Z7774 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩,⟨⟨(R u79 Z550 79),Z5872,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 Z1980 40),(R (R Z6988 u70 70) u94 94),(R u40 Z1980 40),(R u40 Z1980 40)⟩,Z3177,Z4878⟩,⟨⟨(R u15 Z737 15),Z6291,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2260,Z7139,Z2260,Z2260⟩,Z3327,(R Z5051 u112 112)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6612 u108 108),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u49 Z2610 49),(R Z7587 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3690,(R (R Z5264 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5749 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1628 u24 24),(R Z6835 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z3018,(R Z7817 u118 118),Z3018,Z3018⟩,Z4740⟩,⟨⟨Z591,(R Z6038 u70 70),Z591,Z591⟩,⟨(R u40 Z2048 40),(R (R Z7027 u70 70) u108 108),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R Z3229 u94 94) u118 118),Z4909⟩,⟨⟨(R u79 Z757 79),Z6428,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2343,(R Z7172 u118 118),Z2343,Z2343⟩,Z3432,Z5115⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),(R Z6675 u108 108),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2670,(R Z7637 u94 94),Z2670,Z2670⟩,Z3729,(R Z5304 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5310 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1343,(R (R Z6683 u108 108) u118 118),Z1343,Z1343⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z7642 u94 94),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3741⟩,⟨⟨Z353,(R Z5763 u100 100),Z353,Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6869 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3049 127),(R Z7847 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4750⟩,⟨⟨(R Z613 u108 108),(R Z6080 u70 70),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z7032 u70 70) u118 118),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,(R u63 Z3244 63),Z4916⟩,⟨⟨(R u15 Z762 15),(R Z6444 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2351,(R Z7349 u94 94),Z2351,Z2351⟩,Z3458,Z5127⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5606,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1402,(R Z6712 u118 118),Z1402,Z1402⟩,⟨(R u127 Z2834 127),(R Z7697 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3794⟩,⟨⟨Z455,(R (R Z5785 u100 100) u112 112),Z455,Z455⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6899 u70 70) u118 118),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z3096,(R Z4803 u100 100)⟩,⟨⟨(R u79 Z660 79),Z6136,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z7078 u85 85),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u127 Z3262 127),(R Z4987 u112 112)⟩,⟨⟨Z917,(R Z6512 u94 94),Z917,Z917⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7436 u85 85) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575,(R Z5154 u100 100)⟩⟩,⟨⟨⟨Z162,Z5660,Z162,Z162⟩,⟨Z1439,Z6747,Z1439,Z1439⟩,⟨(R u49 Z2920 49),(R (R Z7723 u94 94) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩,⟨⟨Z512,(R Z5858 u112 112),Z512,Z512⟩,⟨(R Z1894 u38 38),(R (R Z6969 u70 70) u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3140 63),Z4856⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6246,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z2237 u108 108),(R Z7113 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3297 127),(R Z5018 u100 100)⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z6587,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u113 Z2530 113),Z7569,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3645,(R (R Z5237 u84 84) u100 100)⟩⟩,⟨⟨⟨Z258,(R (R Z5713 u100 100) u112 112),Z258,Z258⟩,⟨(R (R Z1526 u22 22) u26 26),Z6820,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7788 u108 108),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3881⟩,⟨⟨Z565,(R Z5986 u94 94),Z565,Z565⟩,⟨(R Z2024 u104 104),(R Z7003 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3195,(R Z4890 u112 112)⟩,⟨⟨(R u79 Z745 79),(R (R Z6330 u85 85) u108 108),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2267,(R Z7150 u118 118),Z2267,Z2267⟩,Z3373,(R Z5061 u84 84)⟩,⟨⟨(R Z1260 u26 26),Z6628,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2632 113),Z7611,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3699,(R (R Z5271 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5440,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1375,(R Z6688 u108 108),Z1375,Z1375⟩,⟨(R u49 Z2719 49),Z7659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3747⟩,⟨⟨(R u88 Z385 88),(R Z5767 u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1770,(R Z6875 u108 108),Z1770,Z1770⟩,⟨(R u127 Z3057 127),(R Z7851 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4763⟩,⟨⟨(R Z617 u108 108),(R Z6086 u70 70),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z2096,(R (R Z7036 u70 70) u118 118),Z2096,Z2096⟩,(R u127 Z3250 127),(R Z4924 u84 84)⟩,⟨⟨(R u15 Z766 15),Z6460,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7375 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3467,Z5136⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5613 u100 100) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1412,(R (R Z6726 u70 70) u108 108),Z1412,Z1412⟩,⟨(R u127 Z2846 127),(R Z7702 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3811⟩,⟨⟨(R Z481 u42 42),(R Z5824 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u40 Z1825 40),(R Z6928 u70 70),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3108,Z4827⟩,⟨⟨Z682,(R Z6150 u108 108),Z682,Z682⟩,⟨(R u106 Z2172 106),Z7095,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3267 63),Z4991⟩,⟨⟨Z961,(R Z6518 u94 94),Z961,Z961⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7455 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3595,Z5169⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z5667 u100 100),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1470,(R (R Z6782 u85 85) u94 94),Z1470,Z1470⟩,⟨(R u113 Z2940 113),(R Z7727 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩,⟨⟨(R u15 Z529 15),(R Z5863 u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u102 Z1905 102),(R Z6978 u70 70),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3154 127),(R Z4862 u100 100)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6272,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2247,Z7117,Z2247,Z2247⟩,Z3318,Z5033⟩,⟨⟨(R Z1153 u24 24),(R Z6594 u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2542 49),(R Z7579 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3654,(R Z5246 u84 84)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z5728 u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6826,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 Z2994 106),Z7793,(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4011 u100 100)⟩,⟨⟨Z580,(R Z6011 u108 108),Z580,Z580⟩,⟨(R u40 Z2035 40),(R Z7008 u70 70),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3200,Z4897⟩,⟨⟨(R u79 Z749 79),(R (R Z6344 u85 85) u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2318,(R Z7163 u108 108),Z2318,Z2318⟩,Z3380,(R (R Z5069 u84 84) u112 112)⟩,⟨⟨(R u90 Z1267 90),Z6660,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2636 113),(R (R Z7625 u108 108) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3706,(R (R Z5276 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z5470 u100 100),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1389,(R Z6696 u118 118),Z1389,Z1389⟩,⟨(R Z2774 u38 38),(R (R Z7680 u108 108) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3760⟩,⟨⟨(R u1 Z408 1),(R Z5777 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1788,(R Z6879 u118 118),Z1788,Z1788⟩,Z3071,(R Z4769 u84 84)⟩,⟨⟨(R u79 Z645 79),(R Z6098 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2108 u42 42),(R Z7066 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3254 127),(R (R Z4933 u84 84) u112 112)⟩,⟨⟨(R u79 Z786 79),Z6480,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2380 106),(R (R Z7418 u85 85) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3524,(R Z5144 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5628 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1423 90),(R Z6730 u70 70),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 Z2852 127),(R (R Z7707 u94 94) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3817⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5832 u112 112),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u40 Z1835 40),(R (R Z6943 u70 70) u85 85),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z3119,Z4835⟩,⟨⟨Z691,(R Z6163 u118 118),Z691,Z691⟩,⟨(R (R u106 Z2185 106) u108 108),Z7101,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u63 Z3271 63),(R Z5008 u112 112)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6524 u94 94),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2477,(R Z7467 u85 85),Z2477,Z2477⟩,Z3614,(R Z5187 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R Z5671 u100 100),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6792 u85 85),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2953 113),(R Z7731 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩,⟨⟨(R u79 Z543 79),(R Z5869 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R Z6984 u70 70) u94 94),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118)⟩,(R u127 Z3165 127),(R Z4866 u100 100)⟩,⟨⟨(R u15 Z730 15),(R Z6286 u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2251,(R Z7125 u94 94),Z2251,Z2251⟩,Z3324,(R Z5047 u112 112)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6606,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2595 49),(R Z7584 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3668,(R Z5255 u84 84)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5746,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6831 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u90 Z3004 90),(R (R Z7810 u108 108) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4577 u100 100)⟩,⟨⟨Z588,Z6020,Z588,Z588⟩,⟨(R u40 Z2039 40),(R Z7024 u70 70),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R Z3226 u94 94),Z4901⟩,⟨⟨(R u79 Z753 79),(R Z6406 u94 94),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2340,Z7169,Z2340,Z2340⟩,Z3415,Z5090⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),Z6671,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2666,(R Z7630 u118 118),Z2666,Z2666⟩,Z3725,(R Z5300 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5597,Z88,Z88⟩,⟨Z1394,(R Z6704 u118 118),Z1394,Z1394⟩,⟨(R (R Z2779 u22 22) u38 38),Z7684,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3765⟩,⟨⟨(R u1 Z426 1),(R Z5781 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1810,(R Z6888 u70 70),Z1810,Z1810⟩,Z3091,(R Z4776 u84 84)⟩,⟨⟨(R u79 Z656 79),(R Z6112 u85 85),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z2115 106),(R (R Z7071 u85 85) u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3258 127),(R Z4962 u112 112)⟩,⟨⟨(R u79 Z792 79),(R Z6498 u94 94),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z7429 u85 85) u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3557,(R Z5149 u100 100)⟩⟩,⟨⟨⟨Z158,(R Z5648 u112 112),Z158,Z158⟩,⟨Z1430,(R Z6737 u94 94),Z1430,Z1430⟩,⟨(R Z2881 u24 24),(R (R Z7718 u94 94) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3842⟩,⟨⟨(R u106 Z492 106),Z5836,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1842 u34 34),(R Z6963 u70 70),(R Z1842 u34 34),(R Z1842 u34 34)⟩,(R Z3123 u108 108),Z4848⟩,⟨⟨Z696,Z6168,Z696,Z696⟩,⟨Z2214,(R Z7105 u118 118),Z2214,Z2214⟩,(R u127 Z3291 127),(R Z5013 u100 100)⟩,⟨⟨Z980,(R Z6532 u94 94),Z980,Z980⟩,⟨(R u49 Z2514 49),(R (R Z7482 u85 85) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3619,Z5191⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5706,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1504,Z6815,Z1504,Z1504⟩,⟨Z2961,Z7775,Z2961,Z2961⟩,Z3874⟩,⟨⟨(R u79 Z551 79),(R Z5956 u70 70),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u40 Z1983 40),(R (R Z6989 u70 70) u94 94),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3182,(R Z4879 u112 112)⟩,⟨⟨(R u15 Z741 15),Z6292,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2261,(R Z7143 u118 118),Z2261,Z2261⟩,Z3352,(R Z5052 u112 112)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z6620,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u113 Z2621 113),Z7599,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3691,(R Z5265 u84 84)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5750,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1629,(R Z6836 u94 94),Z1629,Z1629⟩,⟨(R u63 Z3024 63),(R Z7843 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4741 u100 100)⟩,⟨⟨Z599,(R Z6040 u70 70),Z599,Z599⟩,⟨(R u40 Z2049 40),(R (R Z7028 u70 70) u108 108),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u63 Z3233 63),Z4910⟩,⟨⟨Z758,(R Z6430 u108 108),Z758,Z758⟩,⟨Z2344,Z7331,Z2344,Z2344⟩,Z3434,Z5116⟩,⟨⟨(R u90 (R u82 Z1329 82) 90),(R Z6676 u108 108),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2678,(R (R Z7638 u94 94) u108 108),Z2678,Z2678⟩,Z3733,(R Z5306 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5311 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1364,(R (R Z6684 u108 108) u118 118),Z1364,Z1364⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z7656,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3743⟩,⟨⟨(R u40 Z357 40),(R (R Z5764 u100 100) u112 112),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6872 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3050 127),(R (R Z7848 u108 108) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4756⟩,⟨⟨(R Z614 u108 108),(R (R Z6082 u70 70) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z7033 u70 70),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,(R u63 Z3247 63),(R Z4917 u112 112)⟩,⟨⟨(R u15 Z763 15),Z6447,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2352,(R Z7350 u94 94),Z2352,Z2352⟩,Z3460,(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5607,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1403,(R Z6713 u70 70),Z1403,Z1403⟩,⟨(R u127 Z2837 127),(R Z7699 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3797⟩,⟨⟨Z459,(R Z5786 u100 100),Z459,Z459⟩,⟨(R Z1817 u97 97),(R Z6900 u70 70),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3097,Z4805⟩,⟨⟨Z669,Z6138,Z669,Z669⟩,⟨(R u106 Z2169 106),(R Z7079 u85 85),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3263 127),Z4988⟩,⟨⟨Z922,(R (R Z6514 u94 94) u108 108),Z922,Z922⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7439 u85 85) u94 94) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3579,(R Z5155 u100 100)⟩⟩,⟨⟨⟨Z163,Z5661,Z163,Z163⟩,⟨(R Z1445 u84 84),(R Z6768 u94 94),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2921 49),(R (R Z7724 u94 94) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R u15 Z517 15),(R Z5859 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u102 Z1899 102),(R Z6970 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3151 127),Z4857⟩,⟨⟨(R Z719 u70 70),Z6248,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z2238 u108 108),Z7114,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3299 127),(R Z5019 u100 100)⟩,⟨⟨(R Z1046 u22 22),Z6588,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u113 Z2531 113),Z7572,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3647,(R (R Z5243 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5714 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6821,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7790 u108 108),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3885⟩,⟨⟨Z569,(R Z5988 u94 94),Z569,Z569⟩,⟨(R Z2025 u104 104),(R Z7005 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3196,Z4892⟩,⟨⟨(R u79 Z746 79),(R (R Z6332 u85 85) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2295,Z7151,Z2295,Z2295⟩,Z3375,(R Z5062 u84 84)⟩,⟨⟨(R u90 Z1262 90),(R Z6655 u108 108),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2633 113),Z7620,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3701,(R (R (R Z5273 u84 84) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5454 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1376,Z6690,Z1376,Z1376⟩,⟨(R u113 Z2738 113),(R Z7665 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3756⟩,⟨⟨(R u88 Z396 88),(R Z5774 u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1782,(R (R Z6876 u108 108) u118 118),Z1782,Z1782⟩,⟨(R u127 Z3061 127),(R Z7852 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4764 u112 112)⟩,⟨⟨Z618,(R Z6088 u70 70),Z618,Z618⟩,⟨(R Z2104 u42 42),Z7055,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3251 127),(R Z4926 u84 84)⟩,⟨⟨(R u15 Z767 15),Z6472,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7389 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3510,Z5137⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5614 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1413,(R Z6727 u70 70),Z1413,Z1413⟩,⟨(R u127 Z2847 127),(R (R Z7703 u94 94) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5825,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1826,(R (R (R Z6935 u70 70) u85 85) u94 94),Z1826,Z1826⟩,Z3112,(R Z4828 u100 100)⟩,⟨⟨Z688,(R Z6152 u108 108),Z688,Z688⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z7096 u94 94),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u63 Z3268 63),Z5001⟩,⟨⟨Z963,(R Z6520 u94 94),Z963,Z963⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7459 u85 85) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3602,(R Z5179 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z5668 u100 100) u112 112),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1471,(R (R Z6788 u85 85) u108 108),Z1471,Z1471⟩,⟨(R u113 Z2943 113),(R (R Z7728 u94 94) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩,⟨⟨(R u15 Z530 15),(R Z5864 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u102 Z1906 102),(R Z6979 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3162 127),(R Z4863 u100 100)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z6276 u108 108),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2248,(R Z7119 u94 94),Z2248,Z2248⟩,Z3320,(R Z5043 u112 112)⟩,⟨⟨(R Z1154 u24 24),(R Z6596 u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2543 49),(R Z7580 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3661,(R Z5247 u84 84)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z5729,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6827 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u90 Z2998 90),(R Z7796 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4055 u84 84)⟩,⟨⟨Z581,(R Z6012 u108 108),Z581,Z581⟩,⟨(R u40 Z2036 40),(R Z7010 u70 70),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3201,(R Z4898 u112 112)⟩,⟨⟨(R u79 Z750 79),(R Z6347 u85 85),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2319,(R (R Z7165 u108 108) u118 118),Z2319,Z2319⟩,Z3395,(R Z5070 u84 84)⟩,⟨⟨(R u90 Z1268 90),Z6664,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2647,(R Z7626 u108 108),Z2647,Z2647⟩,Z3716,(R (R Z5288 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5471 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1390,Z6698,Z1390,Z1390⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7681 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3762⟩,⟨⟨(R u1 Z414 1),(R Z5778 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1789,(R Z6881 u118 118),Z1789,Z1789⟩,Z3085,(R Z4771 u84 84)⟩,⟨⟨(R u79 Z646 79),(R Z6099 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z2110 106),Z7067,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3255 127),(R Z4934 u84 84)⟩,⟨⟨(R u79 Z787 79),Z6482,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z2382 102),(R Z7422 u85 85),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3525,Z5145⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5629,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1424 90),(R Z6733 u85 85),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2859,(R Z7709 u94 94),Z2859,Z2859⟩,Z3823⟩,⟨⟨(R u90 Z488 90),(R Z5833 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u40 Z1836 40),(R (R Z6945 u70 70) u85 85),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R Z3120 u108 108),Z4836⟩,⟨⟨Z693,(R Z6164 u118 118),Z693,Z693⟩,⟨Z2191,(R Z7102 u108 108),Z2191,Z2191⟩,(R u63 Z3272 63),Z5009⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z6526 u94 94) u118 118),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u49 Z2509 49),(R (R Z7477 u85 85) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3615,(R Z5188 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5698 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1496 u94 94),(R Z6807 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2955 113),(R (R Z7732 u94 94) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩,⟨⟨(R u79 Z544 79),(R Z5870 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1977,(R (R Z6986 u70 70) u94 94),Z1977,Z1977⟩,(R u127 Z3166 127),(R Z4867 u100 100)⟩,⟨⟨(R u15 Z732 15),(R Z6288 u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2252,(R (R Z7126 u94 94) u118 118),Z2252,Z2252⟩,Z3325,Z5049⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z6608,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2597 49),(R Z7585 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3670,(R Z5257 u84 84)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5747 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1606,(R Z6833 u94 94),Z1606,Z1606⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7811 u108 108),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,(R Z4579 u100 100)⟩,⟨⟨Z589,Z6027,Z589,Z589⟩,⟨(R u40 Z2040 40),(R (R Z7025 u70 70) u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R (R Z3227 u94 94) u118 118),(R Z4904 u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z6408 u94 94),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2341,(R Z7170 u118 118),Z2341,Z2341⟩,Z3417,(R Z5092 u100 100)⟩,⟨⟨(R u90 (R u82 Z1323 82) 90),Z6672,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2667,Z7631,Z2667,Z2667⟩,Z3726,(R Z5301 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5598 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1399,Z6707,Z1399,Z1399⟩,⟨(R u63 Z2815 63),(R Z7685 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R u65 Z447 65),(R Z5782 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6889 u70 70),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z3093,(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u79 Z657 79),Z6120,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z2116 106),(R Z7074 u85 85),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3259 127),Z4963⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6500 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2393 106),(R Z7430 u85 85),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3560,(R Z5151 u100 100)⟩⟩,⟨⟨⟨Z159,Z5652,Z159,Z159⟩,⟨(R u90 Z1432 90),Z6744,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u88 Z2892 88),(R Z7720 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3843⟩,⟨⟨(R u106 Z498 106),(R Z5853 u112 112),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1871,(R Z6965 u70 70),Z1871,Z1871⟩,Z3124,(R Z4849 u100 100)⟩,⟨⟨Z697,(R Z6234 u85 85),Z697,Z697⟩,⟨Z2229,Z7106,Z2229,Z2229⟩,(R u127 Z3292 127),(R Z5015 u100 100)⟩,⟨⟨Z990,Z6580,Z990,Z990⟩,⟨(R u49 Z2515 49),(R (R Z7486 u85 85) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3620,Z5192⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5707,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1510,(R Z6816 u118 118),Z1510,Z1510⟩,⟨Z2965,(R Z7785 u118 118),Z2965,Z2965⟩,Z3875⟩,⟨⟨(R u79 Z555 79),Z5960,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u40 Z1984 40),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3186,Z4880⟩,⟨⟨(R u79 Z742 79),(R (R Z6306 u85 85) u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2262,Z7144,Z2262,Z2262⟩,Z3353,(R Z5053 u112 112)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6622 u118 118),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u113 Z2622 113),(R Z7603 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3692,(R Z5266 u84 84)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5751,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1630 u24 24),(R (R Z6837 u94 94) u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z3025 63),(R (R Z7844 u108 108) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4747 u112 112)⟩,⟨⟨Z605,(R Z6068 u70 70),Z605,Z605⟩,⟨(R u40 Z2050 40),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 Z3235 63),(R Z4911 u100 100)⟩,⟨⟨(R u15 Z759 15),(R Z6432 u108 108),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2345,(R Z7341 u118 118),Z2345,Z2345⟩,Z3437,(R Z5117 u100 100)⟩,⟨⟨(R u90 (R u82 Z1334 82) 90),(R Z6679 u108 108),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7639 u94 94),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3735,(R (R Z5307 u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18656 ok18656)
