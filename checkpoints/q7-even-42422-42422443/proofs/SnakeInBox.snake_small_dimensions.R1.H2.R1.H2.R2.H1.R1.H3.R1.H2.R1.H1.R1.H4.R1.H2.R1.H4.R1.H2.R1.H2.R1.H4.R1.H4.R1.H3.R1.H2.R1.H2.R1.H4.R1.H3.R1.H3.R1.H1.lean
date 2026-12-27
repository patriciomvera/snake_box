import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s38932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 8560027915313891016712) (lf 57349)) (node (lf 516119) (lf 117660831776854) (lf 9003001997752602951730) (lf 516119)) (node (lf 12027736546106338197510) (lf 819738700300075032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257833) (lf 1135012667536048192) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325703) (lf 3227973) (lf 7231862348601457147924) (lf 92919001325703)) (node (lf 127005875364007) (lf 981880387217866798) (lf 9003074068540780544074) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 837755297832845340) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 9932890132) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 3449251) (lf 972867685371543588) (lf 5570453523)) (node (lf 25841409253391) (lf 119859854573658) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769431) (lf 136350717116494) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283609) (lf 13153894463) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88520954912905) (lf 92369177829400) (lf 118759201898546) (lf 88520954912905)) (node (lf 33539064487979) (lf 1116988373152940048) (lf 33539064487979) (lf 33539064487979)) (node (lf 942115) (lf 9297978763947629002798) (lf 942115) (lf 942115)) (node (lf 909375) (lf 1044942878508122180) (lf 909375) (lf 909375)))) (node (node (node (lf 1204363) (lf 3162407) (lf 972852292208787464) (lf 1204363)) (node (lf 1318945) (lf 138549740724348) (lf 1044953867785797688) (lf 1318945)) (node (lf 1777861) (lf 963853890657894424) (lf 1777861) (lf 1777861)) (node (lf 16040943819) (lf 1135026961187078234) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3539279) (lf 118757188632596) (lf 11476770955)) (node (lf 127554691563656) (lf 107214598160438) (lf 127554691563656) (lf 127554691563656)) (node (lf 6241853523) (lf 9298140883638609985564) (lf 6241853523) (lf 6241853523)) (node (lf 68727597867109) (lf 1004393987374891044) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946361877) (lf 3473791) (lf 9002902910864219226148) (lf 1946361877)) (node (lf 63225878437907) (lf 774702701744422928) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033349713947) (lf 7084333445201925619756) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266875) (lf 14765514844) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107127827) (lf 89620398997528) (lf 13288128572) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 7516979216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1597603) (lf 1116988373153202222) (lf 1597603) (lf 1597603)) (node (lf 9445859000902036996286) (lf 945866978798223434) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3440943) (lf 6272631652368769122316) (lf 4630814725)) (node (lf 319523) (lf 878307491996762156) (lf 1098997064119550012) (lf 319523)) (node (lf 12175256455500754599946) (lf 981877088213221404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 891787499385962504) (lf 16980484331) (lf 16980484331))) (node (node (lf 11610988683) (lf 3408225) (lf 7748515297854340235284) (lf 11610988683)) (node (lf 129205167055019) (lf 102265521045562) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852499013) (lf 1135001675372658732) (lf 7852499013) (lf 7852499013)) (node (lf 8121147447) (lf 1004421475165995044) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 107212852920336) (lf 107763280150566) (lf 3691175955)) (node (lf 11946721428) (lf 864776894657298448) (lf 11946721428) (lf 11946721428)) (node (lf 6510321755) (lf 9150422824656682041388) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366109) (lf 1062972119552196658) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 783715955829489692) (lf 111063962566726) (lf 33537050976269)) (node (lf 1581247) (lf 819747501359153176) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 864791190456238134) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 1062964968028889170) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3326265) (lf 127552744914956) (lf 9597689991)) (node (lf 11611185285) (lf 1135001672419401772) (lf 8117540277710028996676) (lf 11611185285)) (node (lf 14832722061) (lf 6715398554930970476572) (lf 14832722061) (lf 14832722061)) (node (lf 7449731119) (lf 9396019212) (lf 7449731119) (lf 7449731119))) (node (node (lf 95667109314694) (lf 3342697) (lf 107763145932836) (lf 95667109314694)) (node (lf 59927477723173) (lf 1135014321366990912) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311441748167) (lf 1135007172930797622) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 12819185706) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759301641) (lf 107215269134352) (lf 120957688315946) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 819749693805658128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778331) (lf 9298122878036193493036) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 129749620613180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 1135014318951071772) (lf 129756868477016) (lf 121506572181645)) (node (lf 581699) (lf 774702705234247704) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 9150449853951027707962) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 1099008066416705644) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 9127297032) (lf 155655)) (node (lf 1319063) (lf 11275624544) (lf 127550328635448) (lf 1319063)) (node (lf 15503777927) (lf 7084387477402337886232) (lf 15503777927) (lf 15503777927)) (node (lf 16712016041) (lf 119853210615886) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268778629) (lf 3211591) (lf 91269397528596) (lf 10268778629)) (node (lf 8486322024707362447522) (lf 95663954616366) (lf 8560280157574954451026) (lf 8486322024707362447522)) (node (lf 5839151123) (lf 9150422815860589019164) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 1004410478975811604) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 3219847) (lf 882795691481989156) (lf 14161191059)) (node (lf 11142328850567594852366) (lf 10939662432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510288921) (lf 1117010366607327318) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284696) (lf 13289119814) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 720660063086346376) (lf 878296495538143256) (lf 134152364916786) (lf 720660063086346376)) (node (lf 67623924883483) (lf 963870381587218448) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990885) (lf 837765195719196718) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1062972120760156228) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3326247) (lf 9002893888271801679880) (lf 1597587)) (node (lf 6509830173) (lf 783720904101576748) (lf 945863679390810172) (lf 6509830173)) (node (lf 14564237449) (lf 83570400690200) (lf 14564237449) (lf 14564237449)) (node (lf 15772246187) (lf 1135043453861691488) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3359063) (lf 134150351650836) (lf 11476885643)) (node (lf 58827026571307) (lf 107214598438966) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241804357) (lf 1134992876326748188) (lf 6241804357) (lf 6241804357)) (node (lf 139104933028083) (lf 90166329311268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876947) (lf 107214061027363) (lf 8707809048879858073636) (lf 10268876947)) (node (lf 92487031319406406267060242) (lf 864774695634010128) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357895706) (lf 9297942734051098345516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 15570108511) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 1116982327987077144) (lf 14764703804) (lf 10537361547)) (node (lf 33539064438813) (lf 6346382606463792283672) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 95665028595758) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 990902975072010314) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 7231862344203410636812) (lf 10000375941)) (node (lf 1368227) (lf 981891932693938220) (lf 7453376426261984362564) (lf 1368227)) (node (lf 15772377291) (lf 1134999475544096796) (lf 15772377291) (lf 15772377291)) (node (lf 139104127590573) (lf 1004418174752014344) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611119757) (lf 3514795) (lf 7969939277134040809492) (lf 11611119757)) (node (lf 8633913991695816810658) (lf 1135014320964337722) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308438262711205956) (lf 95668786544686) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7986667575) (lf 1062939679261450276) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 13087604752) (lf 134151559610406) (lf 10268893331)) (node (lf 134152365310100) (lf 94569274638352) (lf 134152365310100) (lf 134152365310100)) (node (lf 6241869853) (lf 8043645201829859950636) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419804) (lf 122608834625592) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85835946946058649289785356) (lf 878304192388087836) (lf 129755660517446) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 963862689435271192) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1116992771199713334) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 1099000918718709842) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 76969840934924) (lf 11208351879)) (node (lf 30239724199943) (lf 819750794189783086) (lf 8560280149878373056580) (lf 30239724199943)) (node (lf 1613965) (lf 7895990175650529263644) (lf 1613965) (lf 1613965)) (node (lf 62129856946281) (lf 1004410478438940684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 3309933) (lf 118758262374436) (lf 1224988445433233416)) (node (lf 11068532865973856059404) (lf 13087014990) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116164807) (lf 102265856589882) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 945860936517435434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846101) (lf 119857706909712) (lf 93462515351594) (lf 48932092846101)) (node (lf 1107989974220161190) (lf 963864884028997648) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827031) (lf 94565516967980) (lf 1827031) (lf 1827031)) (node (lf 1153060609606910172) (lf 1004411581708681284) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889489084556) (lf 107213927809068) (lf 134155183489116) (lf 990879889489084556)) (node (lf 1630403) (lf 6715398552731947221016) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1116994970223116346) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 630578718380752904) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 118756383326216) (lf 1138821)) (node (lf 1269911) (lf 11275624560) (lf 972885277557686328) (lf 1269911)) (node (lf 15637995717) (lf 864774697781821464) (lf 15637995717) (lf 15637995717)) (node (lf 7315742795) (lf 138546787385422) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3195211) (lf 7969759133148945661972) (lf 1138699)) (node (lf 92919941079177) (lf 95665028358190) (lf 8707854113463434182744) (lf 92919941079177)) (node (lf 63228026183699) (lf 864776896805077020) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315731) (lf 1004418175557320724) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 3416479) (lf 1098968476816998436) (lf 14161240211)) (node (lf 131403384971431) (lf 138549404860512) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711885015) (lf 11275206752) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 13556768842) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134344) (lf 878301993096364056) (lf 13556596792) (lf 972865490711134344)) (node (lf 94905178124557991190806554) (lf 1135009369000722448) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 7896071250339426730030) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 1004418178912763974) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 9002956938666584981512) (lf 1409359877)) (node (lf 4362346513) (lf 878301994438541356) (lf 1098986069003108412) (lf 4362346513)) (node (lf 1908873) (lf 1134990677303492632) (lf 1908873) (lf 1908873)) (node (lf 62129722712109) (lf 860277697908342792) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1155085) (lf 3490135) (lf 945837291111645204) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 1135014320695902262) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5570600981) (lf 837764099965665324) (lf 5570600981) (lf 5570600981)) (node (lf 16980582645) (lf 891817740586237988) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876933) (lf 117660831105059) (lf 8707836070477622345764) (lf 10268876933)) (node (lf 12550824083) (lf 83569326358544) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439131) (lf 819749697698054188) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 16376127604) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 92369916755996) (lf 108864805060676) (lf 14698111123)) (node (lf 68723839311917) (lf 7084252369413516525592) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 1135002771931398190) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 1062972121162809418) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 765688906493804556) (lf 13221666949)) (node (lf 1315075282931302404) (lf 107213927219244) (lf 8707755023276515573828) (lf 1315075282931302404)) (node (lf 1663173) (lf 7084324429206577840156) (lf 1663173) (lf 1663173)) (node (lf 1957999) (lf 1044909887320743944) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3228003) (lf 9002983966861419020308) (lf 1140973575)) (node (lf 1417261) (lf 105564055797824) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1116988376374771758) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 14966636582) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 107213926793232) (lf 8560262118987189125158) (lf 12282159251)) (node (lf 31339772796951) (lf 105564391079952) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 9298023798844391161900) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 122608700391484) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 963877533110681628) (lf 129755928952906) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 1116985076766146584) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 1135007169977778230) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 1062972122102333528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 1062926485121630220) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 837765192699297838) (lf 8117513257211776352326) (lf 10847144912192639614982)) (node (lf 15906611397) (lf 9150368772665060474908) (lf 15906611397) (lf 15906611397)) (node (lf 1657395039200723048) (lf 1004421473555382284) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1204243) (lf 3441009) (lf 134151425392676) (lf 1204243)) (node (lf 130303739076749) (lf 981902379597906006) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191327264458147414166) (lf 963875884648546368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943320) (lf 1062972119015325738) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054144109948558278664) (lf 10939662352) (lf 8117513241818613563434) (lf 84628054144109948558278664)) (node (lf 35737953558553) (lf 1116987273641295888) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695200) (lf 1135001672419770412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 945863680263340100) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 102265856147491) (lf 945853783786061874) (lf 270359)) (node (lf 1459221259480481796) (lf 7895990173451506008088) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1116998268757852224) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 81372987424776) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 7748434226463977652232) (lf 1138823)) (node (lf 1237135) (lf 136350717468792) (lf 972886377069330488) (lf 1237135)) (node (lf 1630345) (lf 83569326800920) (lf 1630345) (lf 1630345)) (node (lf 16040960235) (lf 1117010363385905238) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885902347) (lf 3342667) (lf 9932603412) (lf 2885902347)) (node (lf 92919873962120) (lf 1135002774548742190) (lf 92919873962120) (lf 92919873962120)) (node (lf 981902380672499858) (lf 85768350056476) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 1044940126843371540) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 3359103) (lf 8560172045895129923620) (lf 15944596496403)) (node (lf 1071961176664260750) (lf 138551552344176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136354006220952) (lf 138549740404848) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389615675) (lf 14496235583) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 107212584894488) (lf 15570108472) (lf 1946378251)) (node (lf 855786745484361882) (lf 1116998268757737488) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 9150449847353957941294) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 1044943978019749958) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 81373255860236) (lf 2483134469)) (node (lf 12953329821) (lf 878304193461829676) (lf 1044950569250865212) (lf 12953329821)) (node (lf 58829979639883) (lf 819747501627588636) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144620) (lf 1004400582565707784) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 945837291111677972) (lf 9887652990688889487364)) (node (lf 102815948431499) (lf 963877535123947578) (lf 102815948431499) (lf 102815948431499)) (node (lf 6241853461) (lf 981879288041783340) (lf 6241853461) (lf 6241853461)) (node (lf 2023543) (lf 1004413778584485924) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 136352529055779) (lf 9003074047650059616292) (lf 1677910035)) (node (lf 12013838485) (lf 92369445945360) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675162) (lf 837764093925867564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 1004410480989077554) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 774708756574732316) (lf 120959433146436) (lf 8043618171440365453450)) (node (lf 532543) (lf 9150287705672744402968) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 837769593765707830) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 990907379560972370) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 107761535320076) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 107213927350316) (lf 7969939303522319876164) (lf 10773348923200854310916)) (node (lf 14832722117) (lf 774704904257503260) (lf 14832722117) (lf 14832722117)) (node (lf 7584210991) (lf 1004392886252634124) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3178857) (lf 7969741127546529169444) (lf 3154239495)) (node (lf 33538124898317) (lf 1116999922857476160) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511432038939215151174) (lf 100066833055798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 107214597963792) (lf 107763548586026) (lf 14429905047)) (node (lf 65424633258007) (lf 11275206672) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 1116987273641574444) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 118753631862844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 89620667564060) (lf 129756465823826) (lf 121506572230797)) (node (lf 17181450430) (lf 6862963498122637312024) (lf 17181450430) (lf 17181450430)) (node (lf 7986798631) (lf 864793388271534138) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 1099000919389798492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3522881) (lf 8117540246923703418892) (lf 13745036271621)) (node (lf 100616656707719) (lf 864786790463569966) (lf 9003074066341757288518) (lf 100616656707719)) (node (lf 1062970471896088716) (lf 819740899323330588) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679219) (lf 738671709124853780) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3539313) (lf 90163980468260) (lf 5570207763)) (node (lf 129753983303820) (lf 1117010366271782998) (lf 129753983303820) (lf 129753983303820)) (node (lf 1777753) (lf 1116998271979421760) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 1826872) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107194376) (lf 138549404860432) (lf 11945836594) (lf 84628054252200188107194376)) (node (lf 1405158271937331224) (lf 864786790262095888) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942181) (lf 819750794927980590) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 1004421477313478724) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 105564391891008) (lf 9002893911361545863218) (lf 221199)) (node (lf 1630279) (lf 9150368770466037219352) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 105560633245760) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326229) (lf 7231862342004387381256) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 93467615510536) (lf 90117)) (node (lf 778255) (lf 119858043052122) (lf 107756703416376) (lf 778255)) (node (lf 12027736550504384708614) (lf 819738701508034584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 9298276011418640646208) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268778631) (lf 3293509) (lf 7748371182666264117268) (lf 10268778631)) (node (lf 127005338427527) (lf 981891932828155950) (lf 8117540285406610391122) (lf 127005338427527)) (node (lf 1728595) (lf 8043618171436002656284) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 14966489108) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 3506553) (lf 990882084149461028) (lf 10134659219)) (node (lf 61026049810471) (lf 1117012567442522202) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348761) (lf 138549740404814) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238745) (lf 13154902084) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307817394325) (lf 107213659242520) (lf 120958225186866) (lf 119307817394325)) (node (lf 67624059232299) (lf 1135002771930857488) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 7084387489496965791790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 1044942872669577284) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335435) (lf 3211559) (lf 990866690986704904) (lf 1335435)) (node (lf 2214830105) (lf 138549740404803) (lf 1098997064119550008) (lf 2214830105)) (node (lf 1908933) (lf 9150548914451132366872) (lf 1908933) (lf 1908933)) (node (lf 16040943787) (lf 9298276025712291807322) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3227987) (lf 120956211920916) (lf 13624254603)) (node (lf 1400875) (lf 963877534855512118) (lf 1400875) (lf 1400875)) (node (lf 5973368901) (lf 85769423945756) (lf 5973368901) (lf 5973368901)) (node (lf 8389599349) (lf 12819136548) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893637) (lf 3506559) (lf 7969903257133114802212) (lf 1677893637)) (node (lf 11289668611578869858322) (lf 783709901133381648) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 67626072629275) (lf 783720899605282860) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255135803) (lf 14764728412) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 107212585041944) (lf 13556596796) (lf 3959644171)) (node (lf 35738222026797) (lf 138546787385360) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 1135002771931119662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 1004418179181199434) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 90169349013516) (lf 9463472261)) (node (lf 352291) (lf 107213927071788) (lf 1044956066809086012) (lf 352291)) (node (lf 12175328513094792527882) (lf 92369446502428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127639725) (lf 1004411577682149384) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049477) (lf 3440993) (lf 7969876226739257507860) (lf 95118293049477)) (node (lf 129204361715851) (lf 107214866874426) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241689621) (lf 819750800967778350) (lf 6241689621) (lf 6241689621)) (node (lf 7986896983) (lf 990882084351082532) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838659603) (lf 11274575888) (lf 108862791794726) (lf 5838659603)) (node (lf 16376021156) (lf 85767141687312) (lf 16376021156) (lf 16376021156)) (node (lf 68725987057755) (lf 9297996777246626889772) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 1099000916571226162) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 878297595318222876) (lf 115462009143366) (lf 51129237020685)) (node (lf 1564859) (lf 837761899868667928) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 864791191529979958) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1062972121699680338) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 129751768203276) (lf 10134560903)) (node (lf 15369347237) (lf 1135014320024813612) (lf 8560262135479863541828) (lf 15369347237)) (node (lf 15906463885) (lf 6862972507520915324956) (lf 15906463885) (lf 15906463885)) (node (lf 16040943791) (lf 14966423564) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3178861) (lf 108862657576996) (lf 9346855575561)) (node (lf 59926403915789) (lf 117660831105102) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415315) (lf 864793394311331898) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295513) (lf 14966669354) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48929945346057) (lf 10939383824) (lf 127554758180906) (lf 48929945346057)) (node (lf 100617327796375) (lf 837764092583575568) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 981879283209945132) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 129757338239036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 720662262378037388) (lf 94569274638371) (lf 134154915053656) (lf 720662262378037388)) (node (lf 614467) (lf 774702706307989528) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 9298023806540972556346) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 5460866824533992112136) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 107761266884616) (lf 155659)) (node (lf 1319055) (lf 11275075651) (lf 129749620326456) (lf 1319055)) (node (lf 1035945575395639430) (lf 9150422813661565763608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 1135026961187029070) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11342520453) (lf 3227975) (lf 7231871355800711905300) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 107214061436974) (lf 9003002015344788996178) (lf 8486285992611741450374)) (node (lf 7718264915) (lf 9297996768450533867548) (lf 7718264915) (lf 7718264915)) (node (lf 16443662515) (lf 891794096455729172) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 3244411) (lf 972867685371576356) (lf 12013723795)) (node (lf 11142328850567594819598) (lf 13087146080) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120901657) (lf 119858042503258) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521933528) (lf 13288333382) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969714099905612644488) (lf 783715955561054232) (lf 491576) (lf 7969714099905612644488)) (node (lf 94902964506261946789871642) (lf 1116992771199516688) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 9150422825756193669166) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 1098986074036666436) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 9002902895471056437256) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 783720897659125804) (lf 972885277557686332) (lf 2214797329)) (node (lf 15637979273) (lf 1116976278525444120) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 1135043453861691504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3408215) (lf 7748434233061047418900) (lf 13624369291)) (node (lf 32438747488267) (lf 1116992774085738550) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852499027) (lf 9298275991627431346204) (lf 7852499027) (lf 7852499027)) (node (lf 16712114419) (lf 882810541331480612) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 107214597963811) (lf 9002956954059747770404) (lf 10537312403)) (node (lf 12550856883) (lf 83568118398992) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825607806998102042) (lf 6863008545114027376684) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599003) (lf 15571083368) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 1116999920173121560) (lf 15570108476) (lf 12550643867)) (node (lf 68723570860077) (lf 6420169582758764707864) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 1116988373153349678) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 1004423676739420234) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 7969732107153134878732) (lf 11074117765)) (node (lf 1400995) (lf 94564442800163) (lf 7748524331441874059332) (lf 1400995)) (node (lf 14698504331) (lf 6420241642551826022428) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 972852292678778888) (lf 15906676909) (lf 15906676909))) (node (node (lf 774704907278172292) (lf 3539297) (lf 8117513229723985657876) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 107215269249088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544200349672228290580) (lf 981880387553411118) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16712130803) (lf 1062972118612672548) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 94560953065488) (lf 7748515307749944885286) (lf 10268893319)) (node (lf 16375906452) (lf 95668786282512) (lf 16375906452) (lf 16375906452)) (node (lf 68725718605853) (lf 864785692898099244) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 122609640030264) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127537679366701088780) (lf 864780749122306076) (lf 134153707094086) (lf 85837127537679366701088780)) (node (lf 35738222010401) (lf 981877087944785944) (lf 35738222010401) (lf 35738222010401)) (node (lf 16443547813) (lf 1135007169977630774) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 990910671653404760) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 882782497342423052) (lf 13355835527)) (node (lf 56628540203047) (lf 878301994572759086) (lf 9003002007648207601732) (lf 56628540203047)) (node (lf 1941725) (lf 8043564128240474112028) (lf 1941725) (lf 1941725)) (node (lf 70926084186217) (lf 1004411577950584844) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784716) (lf 3342701) (lf 120957285662756) (lf 1224996691971784716)) (node (lf 95119232770189) (lf 13087146062) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211661586583) (lf 1116994973444538426) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 1004418177033715754) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31338296188937) (lf 119859854393360) (lf 972870983906426922) (lf 31338296188937)) (node (lf 1107989974220161174) (lf 981879282806915088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12987084341976450695256) (lf 1116987273641721900) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1139548161054703836) (lf 909834883244310596) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990878240020267148) (lf 107214062026798) (lf 129757942218856) (lf 990878240020267148)) (node (lf 1663171) (lf 6862972505321892069400) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1135009369001033786) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 7231754255613330292744) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 120955406614536) (lf 1204357)) (node (lf 1269903) (lf 11275206723) (lf 990899676335603768) (lf 1269903)) (node (lf 13356277897) (lf 864774698855563288) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 1135043453861691470) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3244363) (lf 9002776801278559600660) (lf 1812045835)) (node (lf 128104447402149) (lf 107214061568046) (lf 9003002018643323879512) (lf 128104447402149)) (node (lf 102158438020456222074355730) (lf 864776897878818844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 972858889748545556) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 3441021) (lf 7748515306650433257508) (lf 14161436819)) (node (lf 131403384971407) (lf 138551552344160) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564384921) (lf 136350717116512) (lf 14564384921) (lf 14564384921)) (node (lf 8389615731) (lf 14966931530) (lf 8389615731) (lf 8389615731))) (node (node (lf 972865490711117960) (lf 878304192119652376) (lf 14093533240) (lf 972865490711117960)) (node (lf 102816351084699) (lf 105558351282192) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 8043645202929371578414) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 1004421477447696454) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 9002983960264349253640) (lf 2483101701)) (node (lf 6509830161) (lf 837764092583575587) (lf 990900775847247932) (lf 6509830161)) (node (lf 15638143113) (lf 9298275989428408090648) (lf 15638143113) (lf 15638143113)) (node (lf 68727060930661) (lf 1004392885984198664) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559947) (lf 3277145) (lf 990873288056438804) (lf 15944059559947)) (node (lf 102816082665643) (lf 864793393975787578) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852417045) (lf 864785697729937452) (lf 7852417045) (lf 7852417045)) (node (lf 16712114405) (lf 891802892548751396) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 119859854393379) (lf 9002983975657512042532) (lf 10537312389)) (node (lf 16308986035) (lf 83570400100368) (lf 16308986035) (lf 16308986035)) (node (lf 120410684874907) (lf 9150404810258172526636) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 16375513183) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 92369446264860) (lf 111063828348996) (lf 12550627467)) (node (lf 68723839311901) (lf 702645109988229144) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 9298276001523035996206) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 1099000918181838922) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 97865930522636) (lf 13221798021)) (node (lf 1315106069726666786) (lf 94565516541987) (lf 9002902928456405270596) (lf 1315106069726666786)) (node (lf 1810635) (lf 774704903049543708) (lf 1810635) (lf 1810635)) (node (lf 7584211051) (lf 1062972116733624328) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3260771) (lf 8707854076080038838292) (lf 3154255887)) (node (lf 33538124898341) (lf 107215269396544) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106587207) (lf 1135002774884286510) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 122606687027238) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 95668450738192) (lf 97867943788586) (lf 14429642899)) (node (lf 31339772698647) (lf 11274928144) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 981879282807193644) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 111057050353724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736230924) (lf 981891931620196380) (lf 134153975529546) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 1134999475275661336) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 1116992771199991862) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 1099000919121363032) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305793435686459179020) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 878304193596047406) (lf 9002956972751445442630) (lf 100617059377319)) (node (lf 14832672909) (lf 9297942725255005323292) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200706664) (lf 990868890211549196) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1543675923) (lf 3457393) (lf 801730897652367396) (lf 1543675923)) (node (lf 95119165653132) (lf 117658683703382) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798002144061571222) (lf 981890283158061120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 12819251250) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210772) (lf 13087146000) (lf 9002956957358282653738) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 1135001672419213328) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450662432) (lf 9298276000423524368428) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 1004418178778546244) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 102265857007674) (lf 882803388063383602) (lf 270351)) (node (lf 1876165) (lf 8043564126041450856472) (lf 1876165) (lf 1876165)) (node (lf 66528037642343) (lf 1135012667535769664) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 666607515668217864) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 7969795155348894924808) (lf 1204359)) (node (lf 1564823) (lf 136350717116483) (lf 972892974139195448) (lf 1564823)) (node (lf 15638143175) (lf 1116976278525296664) (lf 15638143175) (lf 15638143175)) (node (lf 16846266603) (lf 1135024762163822678) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3359055) (lf 107762072190996) (lf 5033517067)) (node (lf 127554691580068) (lf 1135014320159031342) (lf 127554691580068) (lf 127554691580068)) (node (lf 1089988771729391762) (lf 1116978477548552220) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 1062930883168428052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677893651) (lf 3383707) (lf 8707745998485074772004) (lf 1677893651)) (node (lf 1071961176664227982) (lf 1135043458626453624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 1135043456814514296) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 14497079384) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 963859940656201752) (lf 15838576696) (lf 3959660571)) (node (lf 1126004372998078634) (lf 1135012667535654928) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 9298023799943902789678) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 1044943972181205062) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 666609714423037964) (lf 4630618117)) (node (lf 12953329817) (lf 864785690750451747) (lf 1098993765584617532) (lf 12953329817)) (node (lf 50033081278475) (lf 837761900137103388) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 882780300131205128) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 972858889278554132) (lf 9887652997285959254020)) (node (lf 129205167038635) (lf 981891933633462330) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852466245) (lf 94569275064364) (lf 7852466245) (lf 7852466245)) (node (lf 8121147507) (lf 1004418176631062564) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910023) (lf 89620398407696) (lf 93469628776486) (lf 1677910023)) (node (lf 16443138213) (lf 774704900767711248) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029609626) (lf 7896044227642150830124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 1004418177570586674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 774704902311346204) (lf 127556503011396) (lf 1286173)) (node (lf 516155) (lf 9297861658262689251352) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 9150422830154240180278) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 990907373118521426) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 108861046964236) (lf 2617319431)) (node (lf 11611218085) (lf 1116987273641295907) (lf 8117513256112264724548) (lf 11611218085)) (node (lf 15906463941) (lf 774704905331245084) (lf 15906463941) (lf 15906463941)) (node (lf 7449960527) (lf 1004393985764278284) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3211625) (lf 93469494558756) (lf 5301985295)) (node (lf 59927477723179) (lf 1135012667535654947) (lf 59927477723179) (lf 59927477723179)) (node (lf 103366625961301253300994070) (lf 100066833203254) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 1004421475300212774) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 102265520603152) (lf 108863060230186) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 136350717116432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 963864884700430380) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 120952655151164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 107212853608476) (lf 134154512400466) (lf 88521223348365)) (node (lf 140750441922720) (lf 7084324427007554584600) (lf 140750441922720) (lf 140750441922720)) (node (lf 6912794663) (lf 8043645209526441345082) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 1062977068226936936) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188959098322862084) (lf 3547567) (lf 8707854071681992327180) (lf 1188959098322862084)) (node (lf 127005875314855) (lf 878307492130979886) (lf 8117513259410799607882) (lf 127005875314855)) (node (lf 61028197556295) (lf 819740900531290140) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 1004392886789505044) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422740499) (lf 3252619) (lf 882795691481956388) (lf 3422740499)) (node (lf 1062944631225090188) (lf 1117010368419266646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288983) (lf 1135012670488936512) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554793) (lf 1564732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84122774184073) (lf 138551552344080) (lf 11945869362) (lf 84122774184073)) (node (lf 1405189058732695606) (lf 963865983540641808) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 876647) (lf 819750796135940142) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 990899682979577924) (lf 1007711) (lf 1007711))) (node (node (lf 516123) (lf 105564391104576) (lf 7748524321546269409330) (lf 516123)) (node (lf 56630687948871) (lf 9297942723055982067736) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361843598311524) (lf 1116998268757999680) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375385) (lf 7305649318299359805448) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 7969759126551875895304) (lf 286725)) (node (lf 86441664369572614215221262) (lf 119859855032410) (lf 118753161871416) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 819738702581776408) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 981902372551442510) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342520455) (lf 3342661) (lf 7969732111551181389844) (lf 11342520455)) (node (lf 127005875298439) (lf 95663954444323) (lf 8560262143176444936274) (lf 127005875298439)) (node (lf 6107619411) (lf 837755299040804892) (lf 6107619411) (lf 6107619411)) (node (lf 16577896691) (lf 882810540257738772) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 3539321) (lf 1044925280483213348) (lf 10403094675)) (node (lf 11142112669538808283150) (lf 1135026963804553306) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526426882073) (lf 117659019247702) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 13154115652) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119307280490633) (lf 774702701744513048) (lf 127555295051826) (lf 119307280490633)) (node (lf 32439015923739) (lf 837769590141796368) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 837765193437495342) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1062957277017636932) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3227943) (lf 7748515291257270468616) (lf 1597579)) (node (lf 2214830097) (lf 138551552704636) (lf 1098999263142838328) (lf 2214830097)) (node (lf 1613961) (lf 9298122867041077215256) (lf 1613961) (lf 1613961)) (node (lf 16846250187) (lf 136347495825504) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3391829) (lf 127553281785876) (lf 11476787339)) (node (lf 32438747504683) (lf 981891933365026870) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852466259) (lf 1116978477548699676) (lf 7852466259) (lf 7852466259)) (node (lf 8121131109) (lf 1004400584444756004) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 7969939285930133831716) (lf 10182728842672787832836)) (node (lf 11289920813158002606098) (lf 819738698689216528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104575551798932480008470554) (lf 783720900679024684) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114248065300118170422165562) (lf 14967079004) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 6107389979) (lf 89620399128600) (lf 14093533244) (lf 6107389979)) (node (lf 35738222026781) (lf 1135043453861691408) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 963865984212058158) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 972888576562495562) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 738667308461096972) (lf 10000343173)) (node (lf 417827) (lf 963877534184423468) (lf 1062970465587003452) (lf 417827)) (node (lf 12175328519691862294538) (lf 92369446633500) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726061) (lf 909801897895477256) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537246853) (lf 3473761) (lf 8117450179329202356244) (lf 10537246853)) (node (lf 129205167022219) (lf 1116999922454822970) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852498965) (lf 837765199477293102) (lf 7852498965) (lf 7852498965)) (node (lf 7986896951) (lf 1004423674189283364) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659591) (lf 11275624464) (lf 118758396592166) (lf 5838659591)) (node (lf 16376021140) (lf 85768349646864) (lf 16376021140) (lf 16376021140)) (node (lf 53332555816989) (lf 864785691690139692) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 107758515421240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 878301993364799516) (lf 118760544075846) (lf 51131384569877)) (node (lf 1564855) (lf 864783497632940056) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 9298023804341949300790) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 1098993765584617535) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 134149814779916) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 819750793317302307) (lf 8707836088069808390212) (lf 8412490009117514285188)) (node (lf 1810629) (lf 7084333436405832597532) (lf 1810629) (lf 1810629)) (node (lf 16040911023) (lf 882810539720867852) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143082815497) (lf 3195245) (lf 111061680865316) (lf 18143082815497)) (node (lf 59927477723149) (lf 119859854393422) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441748119) (lf 102265856311354) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295481) (lf 882798991828877354) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 31337759285257) (lf 13086867472) (lf 129753781469226) (lf 31337759285257)) (node (lf 135801968418983) (lf 864785690750451728) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 981879284283686956) (lf 778319) (lf 778319)) (node (lf 1153060609606975724) (lf 134155384815676) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8117288054694580748428) (lf 94569275613228) (lf 127558113624156) (lf 8117288054694580748428)) (node (lf 680003) (lf 9150359763266782461976) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 102261024473146) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 6051162634893771505672) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 111059801817096) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 13087604832) (lf 134148203708472) (lf 1564833)) (node (lf 1630405) (lf 9297996766251510611992) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 7516979278) (lf 1925227) (lf 1925227))) (node (node (lf 11342651529) (lf 3293511) (lf 7748380189865518874644) (lf 11342651529)) (node (lf 8486322021408760414342) (lf 95665028186147) (lf 8707908153360427843666) (lf 8486322021408760414342)) (node (lf 6107586579) (lf 864776895597117468) (lf 6107586579) (lf 6107586579)) (node (lf 16577880275) (lf 1004411578487455764) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 3375485) (lf 990882084149493796) (lf 14161207443)) (node (lf 91277957943849737030778894) (lf 136350381572192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769369) (lf 119858042634330) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315186392) (lf 14966898758) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 972865490711134356) (lf 878297595049787416) (lf 13153894456) (lf 972865490711134356)) (node (lf 94905178124558541550665754) (lf 1135007169977434128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 9297996778346138517550) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 1099000917779185732) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1089541) (lf 3195179) (lf 8117513223126915891208) (lf 1089541)) (node (lf 4362346521) (lf 878297596391964716) (lf 990899676335603772) (lf 4362346521)) (node (lf 1908953) (lf 1134990677303361560) (lf 1908953) (lf 1908953)) (node (lf 1941613) (lf 1004379691844468744) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3424599) (lf 9002812830075578630164) (lf 13624500363)) (node (lf 58827831894059) (lf 1116999922186387510) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241804309) (lf 783720904437121068) (lf 6241804309) (lf 6241804309)) (node (lf 16980549875) (lf 882795693293994020) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657349) (lf 107214866432035) (lf 8117540260117842952228) (lf 86321931657349)) (node (lf 12282388627) (lf 963853888912556048) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 7084369473998944649260) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 15839256684) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 1135014318682636312) (lf 15838576700) (lf 14698127515)) (node (lf 68723570860061) (lf 6715317487938654404632) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 1135002771931267118) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 1044946171204460618) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 747674507984289804) (lf 13221601413)) (node (lf 1466531) (lf 94568939520044) (lf 7969885260326791331908) (lf 1466531)) (node (lf 15772246155) (lf 6715389547731715719196) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 990866691188293640) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3162467) (lf 9002956945263654748180) (lf 1171471)) (node (lf 8633913990596238000266) (lf 963877535526600768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544308438262711205908) (lf 95668786692142) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16712130791) (lf 1099000915631702052) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 94568939094032) (lf 7969876236634862157862) (lf 12282175639)) (node (lf 1499191) (lf 100066832859152) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 864785693971841068) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658288700) (lf 127556167467064) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 878307490923020316) (lf 118760812511306) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 92369178066968) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369543845) (lf 963870382258569270) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 1004423677678944344) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 972854491232010252) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 837765192095219747) (lf 9003056050843736145988) (lf 10847144912193109418018)) (node (lf 1810573) (lf 783712103512260636) (lf 1810573) (lf 1810573)) (node (lf 1657386792662171752) (lf 1004418175020449804) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3285391) (lf 127554355527716) (lf 1224996691971784712)) (node (lf 130303739125925) (lf 136352529055822) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804116164759) (lf 1135009371954053178) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926621024313) (lf 1004423674591936554) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 48932092911641) (lf 10939531280) (lf 9002893906963499352106) (lf 48932092911641)) (node (lf 1107989974220062870) (lf 94564442800144) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600517664) (lf 1135001672419639340) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609204256988) (lf 1004413780731969604) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990879889489035404) (lf 100066833752118) (lf 134155988795496) (lf 990879889489035404)) (node (lf 1728707) (lf 7084333434206809341976) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1135009369001164858) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 7969624018563054534664) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 129751499767816) (lf 1335429)) (node (lf 1564827) (lf 13087604848) (lf 1062957271447273528) (lf 1564827)) (node (lf 1777863) (lf 9150449835259330035736) (lf 1777863) (lf 1777863)) (node (lf 8255266891) (lf 9298140915524447191126) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885787659) (lf 3260747) (lf 97866467393556) (lf 2885787659)) (node (lf 128104447402121) (lf 1116988376039227438) (lf 9003056061838852423768) (lf 128104447402121)) (node (lf 133605361377491) (lf 9150449837458353291292) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 1004421474092253204) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7969876235535350530084) (lf 7748434236364146507923)) (node (lf 855780147877691534) (lf 136350381572208) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136903762043033) (lf 138549740404832) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615723) (lf 14094426194) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 864780748853870616) (lf 14496235576) (lf 1269787)) (node (lf 138001260109995) (lf 105559559241744) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 864786792409727022) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 990900776048754758) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 9003001974662858768392) (lf 4630585349)) (node (lf 6510092321) (lf 837764099630121004) (lf 972892974139195452) (lf 6510092321)) (node (lf 1044953874094915720) (lf 774711505353801756) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129722662957) (lf 12818907144) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 15944059559941) (lf 3342681) (lf 1098959680723943444) (lf 15944059559941)) (node (lf 96218878664843) (lf 878307492936286266) (lf 96218878664843) (lf 96218878664843)) (node (lf 6241853509) (lf 94569274916908) (lf 6241853509) (lf 6241853509)) (node (lf 16980549861) (lf 1004411579561197604) (lf 16980549861) (lf 16980549861))) (node (node (lf 702645114753925252) (lf 13087014947) (lf 9003001990056021557284) (lf 702645114753925252)) (node (lf 133602945163411) (lf 1116976278524854288) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 9297978762848117375020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 16376389748) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 107213659275292) (lf 115461874925636) (lf 14698111115)) (node (lf 68723570745373) (lf 702645111196188696) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 7084387493895012302902) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 972892981051457618) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 9395699724) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 94568939651116) (lf 7748542345840383574084) (lf 10773348923200854310916)) (node (lf 1941707) (lf 7895981168451274506268) (lf 1941707) (lf 1941707)) (node (lf 7584211047) (lf 1099000913752653832) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3309923) (lf 9003001981259928535060) (lf 5301739535)) (node (lf 24741897609229) (lf 105564055928896) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426915254343) (lf 837769597523804214) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 1004410480183771174) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 107214061027344) (lf 11408965674) (lf 12282159239)) (node (lf 30239992635415) (lf 119858042454032) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 94564443078700) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 115461539381308) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 89620667432988) (lf 118761349382226) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 6420241640352802766872) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 1135007169977909302) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 1062970465587028060) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3473729) (lf 8560235083095773691916) (lf 1122313)) (node (lf 96218610196615) (lf 864786790262095907) (lf 8560262136579375169606) (lf 96218610196615)) (node (lf 15906414733) (lf 6863008536317934354460) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 1004423672578670604) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 3482023) (lf 7305712384087305895972) (lf 1812111379)) (node (lf 129753983303844) (lf 117660831187030) (lf 129753983303844) (lf 129753983303844)) (node (lf 9076798002144061472918) (lf 105564391342144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 14966734898) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252196339615170568) (lf 136350381572112) (lf 8117540263416377835562) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 819750793317302288) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 6863008546213539004462) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 972885284470063172) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 107214867333178) (lf 945853783786094642) (lf 778273)) (node (lf 1613957) (lf 783709904489005080) (lf 1613957) (lf 1613957)) (node (lf 66528037642341) (lf 981890278326222912) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 7231790284410349322248) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 8117369107938839773192) (lf 1335431)) (node (lf 1826967) (lf 136352529449080) (lf 990907372917112888) (lf 1826967)) (node (lf 14564253833) (lf 1134990677303214104) (lf 14564253833) (lf 14564253833)) (node (lf 15906726091) (lf 9298276023513268551766) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3457359) (lf 108861583835156) (lf 9597722763)) (node (lf 1044928033423917192) (lf 878304194132918326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1089990970752647314) (lf 981870487116922908) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131123) (lf 1062972117538930708) (lf 8121131123) (lf 8121131123))) (node (node (lf 1946329107) (lf 3408255) (lf 9002893903664964468772) (lf 1946329107)) (node (lf 8781505959233624260750) (lf 702645106632753168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 6715398563727063498796) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 14496292952) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107144219) (lf 963877532842246168) (lf 16375513144) (lf 6107144219)) (node (lf 1126004372998078618) (lf 6443089936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 981880382318821422) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 1062958370959122502) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 7969660049559096819724) (lf 2483200005)) (node (lf 105563922071704) (lf 864785697394393132) (lf 990910671452045372) (lf 105563922071704)) (node (lf 58829174300683) (lf 864783497901375516) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788191944845590572) (lf 1004410478170505224) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049483) (lf 3318163) (lf 1062930883168141332) (lf 95118293049483)) (node (lf 129204227498123) (lf 102265520914490) (lf 129204227498123) (lf 129204227498123)) (node (lf 5973254165) (lf 94569275195436) (lf 5973254165) (lf 5973254165)) (node (lf 8121147495) (lf 972882533879054372) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 107212584452112) (lf 11140530214) (lf 3691192343)) (node (lf 16443138197) (lf 783712100156669968) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 837764095133827116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 1004421476105519154) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944730714125) (lf 878296495806578716) (lf 129755526299716) (lf 15944730714125)) (node (lf 516151) (lf 774711505085366296) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 9297996782744185028662) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 1004423677276291154) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 118756651761676) (lf 4764803079)) (node (lf 11342749829) (lf 1116987273641484332) (lf 8560235113882099269700) (lf 11342749829)) (node (lf 13624713357) (lf 9150359765465805717532) (lf 13624713357) (lf 13624713357)) (node (lf 7449927759) (lf 860280996711710732) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 3228009) (lf 11006312484) (lf 11745222795)) (node (lf 59926403964941) (lf 1135012670153392192) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151126) (lf 100066833334326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 1004423674323501094) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13745439023113) (lf 107214866432016) (lf 115460130095146) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 138549740404752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 963864885774172204) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 122610311200828) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682645) (lf 1116999920441557020) (lf 120960775323736) (lf 121506840682645)) (node (lf 1597507) (lf 774702704026288152) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 864793389479493690) (lf 16040927463) (lf 16040927463)) (node (lf 3260681) (lf 1062977062656868447) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188963496369373188) (lf 3178821) (lf 90169885884436) (lf 1188963496369373188)) (node (lf 127004935774343) (lf 107214061289518) (lf 9002956974950468698186) (lf 127004935774343)) (node (lf 43435743043599) (lf 9150404801462079504412) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 1004393986301149204) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422773267) (lf 3375481) (lf 891802890870915108) (lf 3422773267)) (node (lf 129753983254668) (lf 1135024766928781398) (lf 129753983254668) (lf 129753983254668)) (node (lf 8120901719) (lf 11275075662) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 778300) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119307280507029) (lf 878287699444989976) (lf 107764085456946) (lf 119307280507029)) (node (lf 1405189058262908952) (lf 95663954444304) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942183) (lf 819750797209681966) (lf 942183) (lf 942183)) (node (lf 974959) (lf 990899676537126980) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 107215269986368) (lf 8117513246216660074546) (lf 778267)) (node (lf 12027736550504854511682) (lf 6863008534118911098904) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016103) (lf 1135012667535917120) (lf 16712016103) (lf 16712016103)) (node (lf 3424537) (lf 7748371176069194350600) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 9127264264) (lf 90119)) (node (lf 1319067) (lf 11275075619) (lf 120952453562424) (lf 1319067)) (node (lf 14430036103) (lf 9150404799263056248856) (lf 14430036103) (lf 14430036103)) (node (lf 15638241449) (lf 117654187327566) (lf 15638241449) (lf 15638241449))) (node (node (lf 92919001325701) (lf 3162439) (lf 8117306064141126238228) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 95668451147822) (lf 9002984000946279481426) (lf 6715398561535624495238)) (node (lf 7718232147) (lf 837755300114546716) (lf 7718232147) (lf 7718232147)) (node (lf 16846332147) (lf 882786897200971796) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 3187075) (lf 1062939679261130788) (lf 12013707411)) (node (lf 11142328850567594852390) (lf 1135026965952036954) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120967257) (lf 117659019378774) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315284712) (lf 14966882372) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 119307817394313) (lf 774702703288090648) (lf 129754318340146) (lf 119307817394313)) (node (lf 67623924949035) (lf 864791188308672528) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 837765194645454894) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 1062957271447494724) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3309863) (lf 8117450172732132589576) (lf 1335443)) (node (lf 4362346525) (lf 783720896249823267) (lf 891820483057057852) (lf 4362346525)) (node (lf 15638143173) (lf 981868288093667352) (lf 15638143173) (lf 15638143173)) (node (lf 16846250155) (lf 138546787516512) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3424597) (lf 129752305074196) (lf 13624270987)) (node (lf 25841543503883) (lf 107214598307894) (lf 25841543503883) (lf 25841543503883)) (node (lf 5973368853) (lf 1134992876326617116) (lf 5973368853) (lf 5973368853)) (node (lf 8389566565) (lf 105014366765092) (lf 8389566565) (lf 8389566565))) (node (node (lf 86321931657363) (lf 13087604771) (lf 8117513238520078680100) (lf 86321931657363)) (node (lf 11289920815357025861650) (lf 837753097467133968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 9150368781461153497132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 15570821224) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 107212585173016) (lf 14496235580) (lf 10537361555)) (node (lf 68723839311931) (lf 756690509505986584) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 981880382721572910) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1004421477716131914) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 738667308729532428) (lf 11074084997)) (node (lf 1351843) (lf 981879282807103532) (lf 1099005860212703292) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 1116985077034582044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 1004413776705437704) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988677) (lf 3490145) (lf 9002893894868871446548) (lf 11610988677)) (node (lf 6862972516324592599178) (lf 1135009371618508858) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7852302357) (lf 864786797241565230) (lf 7852302357) (lf 7852302357)) (node (lf 7986798647) (lf 1044940127917113380) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 11274838032) (lf 129753513033766) (lf 5838921751)) (node (lf 134152365310100) (lf 1134992876326060048) (lf 134152365310100) (lf 134152365310100)) (node (lf 8389369947) (lf 7896071249239915102252) (lf 8389369947) (lf 8389369947)) (node (lf 68726792364093) (lf 122608700391480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 837759151358033948) (lf 120959567364166) (lf 51131384569869)) (node (lf 1564847) (lf 92369177919512) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 100062001217590) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1098993770618060882) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 801717703512834060) (lf 13355786375)) (node (lf 1368103) (lf 819750800632234030) (lf 9002983993249698086980) (lf 1368103)) (node (lf 1941701) (lf 783712102304301084) (lf 1941701) (lf 1941701)) (node (lf 131407344877742) (lf 882782499154460684) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 115459727441956) (lf 10035172900632860393480)) (node (lf 11068532865973856059428) (lf 10939531342) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 135804250415303) (lf 102265856458810) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 1004410480452206634) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 117660831105040) (lf 134151828045866) (lf 48929945329673)) (node (lf 855784546461073558) (lf 94563234840592) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827035) (lf 9298140892434703007788) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 891820484734795844) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084564) (lf 94569274826796) (lf 129757136912476) (lf 990879889489084564)) (node (lf 1614019) (lf 9297933715856727310360) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 9298122885732774887482) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 76974940848136) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 115457848393736) (lf 1106053)) (node (lf 1826977) (lf 11275206691) (lf 945863679390810168) (lf 1826977)) (node (lf 14564253893) (lf 864774696573861912) (lf 14564253893) (lf 14564253893)) (node (lf 8255283307) (lf 136347495694414) (lf 8255283307) (lf 8255283307))) (node (node (lf 756688309476966532) (lf 3162443) (lf 93468420816916) (lf 756688309476966532)) (node (lf 8486322024707295297670) (lf 95668451278894) (lf 9003056058540317540434) (lf 8486322024707295297670)) (node (lf 63227757748243) (lf 8043645193033766928412) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 909808494965243924) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 3391869) (lf 1044925280483246116) (lf 12013756563)) (node (lf 96218744414351) (lf 136352529055840) (lf 96218744414351) (lf 96218744414351)) (node (lf 12691900407449987498008) (lf 1117012565630582874) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1153058410180968664) (lf 13557555274) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 972861642219094152) (lf 819744752580083736) (lf 13288128568) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 864793387331960848) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 864786791201767470) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 909835982755938374) (lf 2056439) (lf 2056439)))) (node (node (node (lf 872488965) (lf 3244331) (lf 8560235080896750436360) (lf 872488965)) (node (lf 6509830169) (lf 819749701120606252) (lf 1044942872669356092) (lf 6509830169)) (node (lf 1777801) (lf 1116976278525575192) (lf 1777801) (lf 1777801)) (node (lf 68727060930667) (lf 666607518017028104) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 882786895388934164) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 1135007172595253302) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852417093) (lf 819749701456150572) (lf 7852417093) (lf 7852417093)) (node (lf 139104933028069) (lf 1004410480049553444) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537345173) (lf 107215269134371) (lf 8560262117887677497380) (lf 10537345173)) (node (lf 16308953267) (lf 981868287690473488) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139091) (lf 819749696624312364) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 15839518828) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 92369446002716) (lf 16375513148) (lf 12550627475)) (node (lf 35738221912093) (lf 6862891440528599253016) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 1116988373153480750) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 1062960569982378058) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 93467883945996) (lf 11074183301)) (node (lf 1351717) (lf 94564442988588) (lf 8117459212916736180292) (lf 1351717)) (node (lf 1053962173196812426) (lf 6862963500321660567580) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135037413930598572) (lf 1044940126038065160) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973579) (lf 3195235) (lf 8117540251321749930004) (lf 1140973579)) (node (lf 8633913991695749628042) (lf 981891934036115520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262711091220) (lf 95668786823214) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16712130775) (lf 12819152934) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 94562496643088) (lf 9002956955159259398182) (lf 14429659287)) (node (lf 31339772796967) (lf 102265856147472) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 9150449846254446313516) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672121417788) (lf 107758515421244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 107212853329948) (lf 127556905664586) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 92369178198040) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9003074085041038983332) (lf 1116992771199860790) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293443) (lf 1062968266563772504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 972854491232043020) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 837765199141748782) (lf 9003074065242245660740) (lf 10847144907794593103878)) (node (lf 1941645) (lf 783712104586002460) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723052) (lf 972854491702034444) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971768328) (lf 3375473) (lf 129753378816036) (lf 1224996691971768328)) (node (lf 130303739125901) (lf 138551552344142) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571270) (lf 105564391194688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 1044940128319766570) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48932092846089) (lf 13087014928) (lf 7969885246033140170794) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 94565516541968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537184) (lf 1116987273641852972) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 945863686705791044) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 107214598897718) (lf 134156257230956) (lf 270363)) (node (lf 1613893) (lf 783709903281045528) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 9298276008120105762874) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 6051198663690790535176) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 134149546344456) (lf 1597573)) (node (lf 1826971) (lf 136350717116451) (lf 1098986069003108408) (lf 1826971)) (node (lf 1908935) (lf 9298023787849274884120) (lf 1908935) (lf 1908935)) (node (lf 7181262891) (lf 117655261151318) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3293515) (lf 9932570644) (lf 5033271307)) (node (lf 128104447385737) (lf 1116999921649516590) (lf 9003056064037875679324) (lf 128104447385737)) (node (lf 1089990970954113218) (lf 9298023790048298139676) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 990873288258060308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 3539325) (lf 8117450188125295378468) (lf 1220629)) (node (lf 1071961176664260774) (lf 136352529055856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711884953) (lf 136350717116528) (lf 16711884953) (lf 16711884953)) (node (lf 8389615707) (lf 14966997074) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 878307490654584856) (lf 14764703800) (lf 1946378259)) (node (lf 138001260044443) (lf 105560632983568) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 864786793483468846) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 1004423676470984774) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 9003056017858387312648) (lf 1409392645)) (node (lf 10805813401) (lf 837764093187670060) (lf 990907372917112892) (lf 10805813401)) (node (lf 1663051) (lf 783718704608559132) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 14966390792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957921293) (lf 3359067) (lf 882786895388966932) (lf 24740957921293)) (node (lf 129204361732267) (lf 107214866595898) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852499033) (lf 963864889532268588) (lf 7852499033) (lf 7852499033)) (node (lf 1135043461982863588) (lf 909817291058266148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 13087146019) (lf 9003056033251550101540) (lf 1237015)) (node (lf 8929061901273685835922) (lf 1134990677302771728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 7084387488397454164012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 882803389875388466) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 774704900767768604) (lf 118760409858116) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 702645112269930520) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852564517) (lf 837769592691966006) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 1004421478253002834) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1105927) (lf 3424567) (lf 9395732492) (lf 1105927)) (node (lf 1315106069256880132) (lf 94565516730412) (lf 8117477227315245695044) (lf 1315106069256880132)) (node (lf 1663117) (lf 8043555121041219354652) (lf 1663117) (lf 1663117)) (node (lf 7584211023) (lf 860277698176778252) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239499) (lf 3342691) (lf 91270471270436) (lf 3154239499)) (node (lf 59926403964965) (lf 107215269527616) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106488855) (lf 864791195288076342) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1004411579695415334) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 100066497314832) (lf 11408998442) (lf 14429642887)) (node (lf 65424633258023) (lf 11275075600) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 94565516820524) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 122609640030268) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 107212853477404) (lf 120960372670546) (lf 121506572230805)) (node (lf 12953567392) (lf 6715389545532692463640) (lf 12953567392) (lf 12953567392)) (node (lf 7047274535) (lf 9298276005921082507318) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 1062972122370768988) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 9002956940865608237068) (lf 13745036271623)) (node (lf 127005338443943) (lf 864786796906020910) (lf 9003002008747719229510) (lf 127005338443943)) (node (lf 15906611341) (lf 7084369465202851627036) (lf 15906611341) (lf 15906611341)) (node (lf 7852679251) (lf 1062954524816015372) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3506545) (lf 8560090981101837107236) (lf 3422724115)) (node (lf 1062944631225090188) (lf 117660831318102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798001593970114710) (lf 105564391473216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 1564728) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 136352529055760) (lf 9003001993354556440618) (lf 84628054252200188107210760)) (node (lf 66524816023577) (lf 837765192095219728) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 7084369475098456277038) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 972885278027612228) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 105564391079971) (lf 7969876243231931924530) (lf 221207)) (node (lf 15369543813) (lf 783709905562746904) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044900) (lf 9298140903429819285568) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 90169080578056) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 972852292208754696) (lf 1597575)) (node (lf 8191210140627507527822) (lf 138549740404771) (lf 1098993765584617528) (lf 8191210140627507527822)) (node (lf 15637995657) (lf 963853889584152600) (lf 15637995657) (lf 15637995657)) (node (lf 15906726059) (lf 1117012562409160794) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3490127) (lf 115458653700116) (lf 10403029131)) (node (lf 127554691580040) (lf 878307492667850806) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056095482002) (lf 981870488190664732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566579) (lf 1099000914557960212) (lf 8389566579) (lf 8389566579))) (node (node (lf 15944596496389) (lf 3441023) (lf 7969885242734605287460) (lf 15944596496389)) (node (lf 1466419) (lf 92369177477136) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 6862972516317008347180) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266907) (lf 14967046232) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959644179) (lf 981891931351760920) (lf 13153894460) (lf 3959644179)) (node (lf 1126004372998013082) (lf 1135026961187029008) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990819) (lf 95663954706478) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 1099000917913403462) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 8707529812508821061644) (lf 4630683653)) (node (lf 303139) (lf 864785690951942188) (lf 1044953867785797692) (lf 303139)) (node (lf 12175328519692063694914) (lf 92369446354972) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 891817738707189768) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537246859) (lf 3375457) (lf 1098959680723976212) (lf 10537246859)) (node (lf 102816082649227) (lf 107214866743354) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852466197) (lf 1116987276863143980) (lf 7852466197) (lf 7852466197)) (node (lf 8121147479) (lf 972867685841567780) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 89620666875920) (lf 11140562982) (lf 5838675991)) (node (lf 16443023509) (lf 837755296490422288) (lf 16443023509) (lf 16443023509)) (node (lf 1810525) (lf 837764096207568940) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 1044940128856637490) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025421) (lf 783712100156727324) (lf 134153572876356) (lf 33537051025421)) (node (lf 516143) (lf 783718704340123672) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 864791189248278582) (lf 15638241477) (lf 15638241477)) (node (lf 141304157634752) (lf 1062964973599031378) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 120955675049996) (lf 4765048839)) (node (lf 15369314469) (lf 1135001672419213347) (lf 9002956971651933814852) (lf 15369314469)) (node (lf 15906611403) (lf 9297933718055750565916) (lf 15906611403) (lf 15906611403)) (node (lf 7449927727) (lf 12818939916) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 3309929) (lf 11006345252) (lf 11745222791)) (node (lf 33538124849165) (lf 1135012667535679552) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038939215052822) (lf 1116992774421282870) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 1099000915765919782) (lf 2039929) (lf 2039929))) (node (node (lf 31337759301653) (lf 105564055535632) (lf 118758665027626) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 783720896249823248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 9150548925446248644652) (lf 794719) (lf 794719)) (node (lf 141304224653533) (lf 127556167467068) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682637) (lf 1134996726765027356) (lf 127557845188696) (lf 121506840682637)) (node (lf 565315) (lf 7895981166252251250712) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 864793390553235514) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 1099005865245966440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188963496839159812) (lf 3195205) (lf 738671706776043540) (lf 1188963496839159812)) (node (lf 100617059360903) (lf 963877534318641198) (lf 9003002010946742485066) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 7084387479601361141788) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 12819005460) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570256915) (lf 3424633) (lf 945846087204667428) (lf 5570256915)) (node (lf 1433647) (lf 119859854442586) (lf 1433647) (lf 1433647)) (node (lf 5973401625) (lf 11275206734) (lf 5973401625) (lf 5973401625)) (node (lf 141303956283625) (lf 1826876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 119307280507017) (lf 92369177567256) (lf 115460666966066) (lf 119307280507017)) (node (lf 1531963) (lf 95665028186128) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 9150404811357684154414) (lf 876579) (lf 876579)) (node (lf 909407) (lf 1004423676336767044) (lf 909407) (lf 909407))) (node (node (lf 188431) (lf 13087604814) (lf 9002956961756329164850) (lf 188431)) (node (lf 12027664488512300269574) (lf 7084369463003828371480) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 1116998268758130752) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490073) (lf 7969732104954111623176) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p38932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc2b753d9a14646a40e0905ea7af1edc284854f02424ed499493cea11b423425284bf097643028a5c3a527a5423684684b3095e430a846d0c9098e496224dc3ed0935422e845908d098e452a845c4b3095e422a9eac3af27a7153c9cf53d1829e4e9a9e7c227074a4f360cd81cca79712cc92d53c98f5e158c9e18485116e22e448d8911117e22ac9a481f109b94f1e3d785070a9e4ed49e2c22911960734404c87b10114e7e11a939ea787069439184850a4d4f06396839aa77f0b041cd45738abe15ca9dec50709fa341260fc50b0a0e13f460f53bb878a05341b353b98abe1ebc9a486f1276f230c47fc90111fd4ed62af82290a9e15ba9d9d3b3178a0dcc5e053b386ee0dd466b53b193060ddc4fe53af8bc6182a2e6c065008a023a029c5cd00a54eb68639267094e497a9d5d0d524d612c4945449b8d2a126a9c8d39117a14dde9bb8c9519120e8c62e53a9835202f40f153a78ad21b5c20284f4a74b3a7c7e484b11f1942fe85f923b096248c29d1d1bf215212c48ed449b8226126a9d0cc1518160e8c5f2539f8abe1edc2b7931b25714e760ce84850a494e6e1f586290b454dde9bb8d4f074a35029ccc04b05e209929cbc593003e0a321cec3c307394e56103821103114e4e0238065011d20d630980950b060abc46b886d10694e4667c837119bd4e3e107821d03114e369bc82370422079a9c5c10909394e2600b801f011d4e1e0228135270b006c04753838ad214629c0c06505194dfe2b38569092d4df62f585e70f414dee159839a864b09141925379846e06229bbc3a9075e37829bac2e520854dce1f6810909354dc6396839ca10f4dc484184a9210d4dc626184b1224d4dbe1f6849aa6db175402e85fb00fa4dae46f87df917a1f7a972c2490bc60a2241ed2e510791f56069830a8bb3176433e83570b0609c43ea88d6873f0f0c1cf536987861cb41cf5367835607a29b2c629015a0b3218dc3c706354d8e1e0823907ad4d86827905705b6418a9afc5ab0bf54d7618b935b8cca198c2d15359848602541585357881610d281dd35702de059c81d5357a0da059481e5355848e0dac1475353a12e401c0b39194a6a31e3c3c2870ca69f1e9c3a6534d829e13ca9a5c2070422062a81ac24301360ac2441c8bd110540b6103821103211fde45e87f68ff321b43fc405380a60992813d02d206a12bc81352bb8bda4aea9a4c5070add20be3dd87688fdf08cc3d9855f0cb20efc069837f117e231448d88f5101620f448c87ef11e64d1c18580eb01da19bc33882a30bae016c04a802f0c26169c1588833105e22f447d87cf11a22094006858304e2050436282050f060654388839ea68f19641df80d306114d163dd83da87a71ea41dc823507620f4a1e8c7ab07a14d0e2af87b30ae14d061ef85b107e109662d7803304b1236e2d788daa67f16cc3098243012a4bf415792df10294cf699087b90f4149be1f485690815446e04d82ae9093241c4244193832616dc2d9926e8327446c2d7911c831f063c1048192a677044c24f435d877a0d723ecc7d910fd4ce62e08264a6330ee498c5337806a0fc219ac02b25860cd41b553358b824cce175933180960992997c86f265b246c41e532b8abe15c40e593299182200e4888802a64f08ec992c14f03214c8e3d9855f0cae120433892e511354c8639487270b45099612382648517092414552bb84924aea98fc19d0a514c762af8235263215c498dc877118f23244635319846a0f5298bc14d047606420f6c723034a0e320f5c1eb040e07b2984c583261218f212bc5ad04ad4c562ed805f08054c4e03d9311902e1f6648487d884b308fc17082588e1f01c421a470b8e1e1e1c385530f91ce2062986c23f04ad4c2e3e1887ca613238c48388cca5fb08fc01c92fca60f184431c5305846e0632981c0cb03aa076c10f530187e218f497fc88111cf23ec47352fd85c6096297dc6db02b20daa447c88f120e21f297cc88f120e205297bc18102f6087a97ac6db02b213ca979c229040a15bc405891b117d1fd647687f4a5e3223c48387e2a5df1bec37f87a092071ffc4648902a5db082c104831b0f2e0db2975c72b0a7118fe05080ca8c7718fc2bb863aa5d3184431e52e18e6a0e6a96cc1050206087a410d2e110411db61e383188ed71dac3c2876c90530cfc8df47d58faa20a2446c8bd111920ae96c882aa5cf1e0c338891925cb246c4774887920e223a3e1c7c3110d4b8e44392e1920e236296fc90710554b764448890800b00140018613055d236e3a1863c90c3053c10f484f8faa21823e3c7c711b51f363e6884e91131f1c44448a3912623ec45148239046242442552db8c7a223c96cc90711c54b5e3d38670912f24244114315878e0c523e8c7d1112d4b563d686f2a5a7241c41052d19042241c42d52cf909a4b3647d882ea59703bc964c8c5258f23d43f752c582a6055c01552c382aa054401552c18296052401543db87820f6a95fc72b035a14e295ec0d301d94aee038828ca5730ee41e952b7a09e0b8c8b252b5a08643bc959c2dd21b54ac61719064a55f14242838c2389f6308a956c209042207a2955c237255305340c852a78416084c0f44255847e0952952c78d0f0a06ac1ce52a380d201b410f52a1829a063a94fc4a3096a432a94ec2e505b6413a94dc2db05c2436a94cc23507a1) (ReplayFast.packedGroup 6 0x1202a36c55128d151ae39b853ca8d308a405b93e7285a23140fc92c701d5519e364814709bd197e38c819b077615443d482290abe22fc4608863100623b41c7838d039a073c3a7874d266e0254309867901ee18e447192df1092233415783250d8e197c4695465829a0daaa11c6572845518e95c943301d5517e32c945ea8c30acc3b6545fa8765176a0d866ea8b706dc29d48099012245aa2cc1a50e460e3aa2bc1cf280603aaa2ac2a305ed514e0a6836ca8a30194145544fa7fa15c2a26c5e30515512ea1992b8a89306b429d54478cae11faa22c19d0a961c5c29454438b660b8c97e9441a61e18f2a16c229285950bea17847ea87f06dc39b853aa87b04840e646738f2e13d2336c6730ee619b2a1dc22728731ed495c543781aa4ae4a1ac0ed28671fc443b54318f6e4ae2a17c43708f150b69f3942ba652073aa14c8c71089509e3db92b9284b4c6c2b8542381aa11faa10d4150ce1507e4798670a83b1cac29d541b90f223e2a0cd195282f12ec8c65415a81a15caa09c19d0e2e50462428526a81f15c4a06c8c711ed502e44d87eca8131984185540781da50163f98670a8074b1c40254018e2e149a9ffc21903214ff63a793fb91da23029f9d3e727e34b2407653e987e24f264418810a7871f4c45f53bf80c2018c10f53b98f9e20429d8c5bb0c154b2e96593e6a75b081446b539d81d619bc3f9c7f311f14e4600c808ea6f716ec9d7537581aa03b29aec7a9269315442b7533f895e426a99bc74d0b5e1d3a3f7c3c30fdd4c0e0249302906b090c41a4335878a0cd2979c55f25e54c061ef93008633092418c532b84924fca98fc6bf27914c7628393b88bb309042ec52ed878e4d7294cc2292655446e12493e8943b42349d649258ac24e72491c7af269124861dc931c923f0f0c9f8491d8ac24f0a48dc3c7277d24469d88a1c921f0b849ba47d5877e1f52484c3c726f5241e9d9939087a30ee41e8490185c64cfa47dc3df266d23d630b911a9193158498f48bd841a4bb212bc23f04ad0c8e122832284a308fc12843d587720f52184c3bf06110ac612182b0855f090c157444787c6111a45dc231257915c62af857087fb0f841fe440387c2100a1afc3bd06bd09c6120827084db0904136426f848209ba185c3bf06150c161df830488870f8c2214361877a0d821adc3bd06b50c361df830c860f0efc1834253847e094a194c24506510c9e122832690f70ee494c43cf87720f3a1e6c3b907990fc61ef83f087ff0f841ff440187c21002249c3e5092514962b085248a531584294447f8aca11fa406c87b101921e643d8878908f21ec42347f390f61fca102c8c90409201e4648806913f232444f486d919222ea3f8c8c90fe11ffe46487fe801b21b4006481f90da207a3f5c86d0fd51f8643687e090a721b442947cf917a1f3a3f4c8bd0fd123ce47a88f2913b23d444e484391ea210a41dc8f51075229e48088a6915b240445648ed9222243a45cc9111171229648888a490cb24444324839922220e2469c91b11a51f4e48d87d2916f246c45b48a9923622a244dc91b1135218e48d886290ab246c42a48b391da22ca435c8ed10d5217e476885e8e4b23ec392489391f6224a3f3c8fb0fcd2176484885c919b241c46647c1920e1f023c1c9210f0524664928782921724743c148d792461e0a46ac91f0f05234e48c87828e4b242c392458391a6160a468c8d10b05233e4678582919b23342c1481391ae160a408c8d50b0508164088204901f203c102480d90260812405c80d04091f4e4058204801b1f4c00647cf8f9e00323e5c7cb00191f263e4800c8f8b1f1400647c18f8200321c8c3bb07210e2e1dd838a871b0eec1c6438f87760e3a295c5610a55149e2b0852689b3158c26c44dd8ac6137226dc56309b5137e2b184de89031594240444187c61102222c3e3088910fe1f1843e8adf157c2b7456b8abe15aa2b6c55f0ad94a7e25e929ea7b708d49ed53c187864f02975c56725d54e4e1489392a70309249c0534d8ad24d329cdc24b27354dc61e19370a7170fb49c553e784664d0a98cc7b7263140d630b9034a6771a5499d52fd8b664bf20f6c3bb03d94c561f09314a5c30f0c97052bf8ab24afa18bc3c7062d0c761e3831c858f092c16342cb84960b2a164c24b059114d62b38534889f0fac2274369878a0da21b6c3c506d90dbe1e2836e892f0fb424b43a187860e821cdc3c307350e661e18398851b0924146428984920a22147c249051d0b3612582cc893f0fb424f449987da1262143c249050d13de2b484f689eb15a427a44f38ad213ca1b3c3c506cd0dae1e2836a866f093419b42cf84960b3a205c3e9081512761f6849c89df15a427744f18ad213c21ecc3c107b10f5e1e083d68a7b159c29e45398ace14e229bc5670a6d14ee2b3853aa7a30fa49f353998a264f429cbc5c727314dfe1f6937ea6cb092c9b245a18b424e5a9a2c23926894bd62b492f4a5f70f1497d53f9a1e2131c87053f782e64fd646187fd92021ff218cc287051a179c18c53f3a5760a342f184349163232445848579202215a9f8c2b307314fbe0d581e2a7db08e41ed53eb84760f6a9f4c06927c60a2a387c0650e1d4f9e03885ed08154f96126872d0e4e0cda9f1c0df01ba00aa9f0c0170b1609929efc593003e0a2a9eec3c50da205341b553db8abe)) (q (ReplayFast.packedGroup 6 0x22bab11c1010f813af608383369207240c0b9483dab7220f43ea4eb1abfe3ac4ae186ef085e3af2b10c5c30ec21adab0dc0412c364c32b0fc05d00f958763449372ac37205c3e395c2ac335834986561780ba059403e561581420b3ab09c095017138feaff83c5078e17442ea828f00ca38fab08c79507861e7c1e283c705a258442c7862b051e0064163561187860f1c16882d705923b82b07c58f051d583640e888311f5582e31480ad059d58260198256aa2b54542fd54b1a9622162a5cc5ad2972095ab03d31104a958162d486e726d91f1644487c4ac072c941b98b28ac031f3c40e55ff878a0f1cafec5ed00e20a3aafdc58f00320a3aafcc5b304aa4c3c974557b812e55ec05d55f78b720104ae755f5a9b20732af9c16f00f957a604b95e8abe317541fe55ef8136185c22255ed812e02eaae7d5cf04a957ae42c87ff02e557a640e87e90175579e6bb837517d957960f1847303cd578e34486b6abc30f0c1e28dff82261a5419b4dc39bfe0dd46e155df87860f1c1e08c0917da0a945ed55dd87860f1cae54d339a9e0dc469955db87860f1ca4855d9870233b2aebc095017557561c0861326b1574eae7930caba3095cae7c81d2b9b220c1f855cb81420b1aae4c5d52b8f017420155c58436083404684270321570e2ea935eab8310a438655bf8d124e2aadec3c5078e56ee0328286ab73196433755938a0a564aadbc3bb0e32234aaa2c20b04265512adac85510dd56ce3da94638462518aad8c24b04920c5a347c6930d1d56be38c874eaa3700ac9f1951aab5b1db418d82b704ee168aad5c6712a5b17c4a968434a97f036ca5f554984660354aa48572ab5308ec1eb55a7806616dcad2c07d26224c32ad1c22f2b4305cc3fe88c30ae5567e0db87370a714fee3d493faab3b50cc1ea559b83361c641c655998f52150c2b855978466535a1afc6c9028e0d7aacac551039d564e09f86bf09b9564618f86990691563e3de83da9c3b14342818e1cab1b4b0c015832d06d550aea15856ea9070dd4a41558b86ea04f4360835eab13418417190ecab0f415417190dca07b07140e3903c9acf561c6b3854518bd561e2a1855118ad561687491e105c64172ac1c15909ed560638b944eaaff1afc3795483827a520aabec1a703c50436088810d043d520e3d7822f0a1a520aabdc54b088955e61e181ab043d55de0d5839eaaeb06b4224853aaae71534284939eaae309cc18e556f85aa3a8aab6c0c5026607aaab5d0df20ae0b548ab5535828e54d2a80c38f10cb21944385431814220da41dd50107e120de30f82ca8ee708d4a1842e9854a0e8c174883710764cb443a83090ee64ae2ab4c55b0ed1559e12d82fcaacb06ac9b8556384624d1c3da932d2ac321bc1ea555faa6606dca2d839eaabb0354112955ba93e556696480eaaaaf0acc1cf555581be09fc18d55538086032a9e1c55f0a0604fc9e18572aaa3016c138554f862a08641b7554d8e2e1d3aa92d5250399552e0a88366aa9311fcaa3c89d1189551606481e2aa7f1534117953eaa87056427a5541829e13d2a9fc50927f715bc9fd874ca89f1ea4a27553da7c60c6aa9dc3ed07d614daa9cc2a5268d54de0d581e6aa6b1b241ae5533889654c60da853aaa5f1e9c1128637016e4e72450c80d114154b603a80ecaa57502c076540381da500c0e6552987b61e1c3c49510aa4f20240e75525900e219aa91c865107d5486024863eaa3f20243a6551d8092032aa8dc2b50ed954661dd88630fa60e3409b831f06d5545e0ce8526aa2b1f1c467550f84e60c5c18a87972a1d52be240847f0baa52bc222551388a614f2a88c2730636543e10c836caa1b10bc804550b833e0e32a84c7eb1109541e44283f0aa0b0ac402d95038f9e20caa80c5fb29ff1f1c43f54fd80ea53ee13385f1053d53e63ca8768a9ef14249ed54f583de149aa79c73505760e7a9dfc045277e00aaa78d3bf011d53be9fd856ea9db036c15194bca9d70ebca6d54e98ffa21cc1ea54c98452142409094c92769539e11a9426a9cb06dc1ce545b85960b1c314945aa9c7161c16554e1915a230aa6fc1210395537645c88c0a9b74ae40e794d9900e21daa6bc0d501d5526e06a939ca92f526c15983db040e082ca4b54d58f225182a69c8a9117e15ca3e5c13b02720c943e687caa927066ca4954d1907a19baa67c1a7035200aaa49c3ad292553360d681e8a99706ac9b454c9a7ea05e2a5dc65901a622fc462932d258e23cc9a394bb01d5531e3c3878f0ed153163f588eaa9870a948ab54c18da61e82a5fc66108fd1a3e34787a0a97b198418454bb85ba19baa5cc5fb296f1f1c40b54b58f120c6aa59c8772963231c2b9549983565262a57c7d1102152b601d80baa9571cd41cf54a98f82205412a54a781a619649ce54a587661eac95c54a3844a527c32fc3ad0cbd528606980eaa93f15443d48570a93b1eec9f5549b85661e143c4839f04265182a4cc2b3292f5184a4ac791073d524e38c838ea923187c16448618ad22182a47c7ab291b4ae43a7948b91da21c2a44c12d024e00aaa43c2a5071d521605d85fb0fcb1f1c3f25415a82a19baa41c57327ea05da9fec7b327fa4f9aa40c7c711c951fe18a831b0cc60b32a3ec81f110951ee9648572a8f303ac9a39477a65a1fb2a3ac219031151ce15b862aa8e34b0c1b6546f81b6) (q (ReplayFast.packedGroup 6 0x5a062d682549d6b187c1664ea18bae175475093d11d693b1e11a87b707aa4c6c9ed44918f8212444664e8d9d8e3a0a73ec5690bae175473e93d11d193b1e7638f252d021084b279687094212dc7e456879fa612ac7db5681ad023c5eb278f16ad035a0479248a1914211fab42c0d504665a0ea3d80ec9f3f15a42eb85d51f273b549e88f689db715a476d93d11f253e5e2b48edf27a23e7a76ec5690bae175476e93d11f2d3b1e7958e831d8e5a0c7bf85ab00760fc4442881f067e3b1412a82df1eb95a0eb3f968189523c1ab3fd64d1e2d541e01d80bb0fd6541a7d5c61f0c9d3e8ea06866e9d8f59347958467084210942068ec71f463e9c2508faa9d8f59347928ec709423c7a763cfc31f6e39247c885a7005e01742ea8ec7111659fc2014ec791263b1ab3fc7db11ba01f428285fa9d8f1f9c763567d8b5a59ee01c82549d8f239c04b86111c7e111476382e3067e3aea763c0971d8d59e619e8ea4acef1bc447f88d4aceb156c0f347c98f92224cb185673a76e1bdab38c8ad101559be2098190893f165c24f566d8b624c02b35c567015a18a422756698032032ab33d48b0e9539ae2b485671cd559961b5836d065e598e13d85a2a97b036ca5e56618452597eb2a85709c2b15a42b385411c2959763f387daacb71ed432b82312cb3507c1ea56578f664f9cb2ad40d0ce1594e3f387c8a83f507c43a45f9910a1f842fc961eaca3573446f564f8ad2159ca4d564d8d124dfaa4dc109093139ae1f6933a8bf321fc3e388850fc221f43e185d52c6e01742fc807b0cae08aca4d4e5b9cd64f4472d564b8e6e06dc1cf564987660eb4604548d8f561c5ca4656478492091c14d56458abe15343518923276e1bcab21d4ff0bf1590602f826eac7f1cac29a563d812e02e2b1dc3e501fe024c3e05639835a14f2b18c0972c6158de2ea805d080158c63088442ac5b184c16e9358ac4b1cb43b256118bae5542affc5d50bf557463c787870d6a1d92ac1c6db2b054b6e04b861125b6110a7f5c03900663faaae7c2b903660e62adec021059d536ea5294418fa621ba7dcd441261939de11394da9ccb16e402082549cbb3bec7518fb91cca01042dc95cf05a20b4c1708e5d2bb639da7dccea31f723c0aad2c16700f93f1e00583269f7301042dc8fb9103a220c7dfc5b900820fc27dcc25505a20b4caee8ee09f6b1f7c74c4f8b8c2618f2429c8791209204e193885310253e163d88f7b8de6241443c83d49eeb1ec41ea4f6f8766350a7aac5871e13165c35b4ee988660a6a742c165178115f62be83249caf395c7428ea29d9f0dcc69a4e8586763cc47428f029d4f0bacaee4e858672131c73f4e57abc2093c72b85a52c4a16e42db85b31ede3e2c7c2833d0d163a1425684a71ef63dd43b08f089caf3c0c7538e571cbe39fc7938ecf098e578425e84b11f6a1c0c7e34ecf8082578425884c3098e3f1c7dc85bd0d161adc39c8761261a3d547df881905c2239c31e860d0c263b3c774557b80b656927efc0412ba53c2638186b69d4f3a9c7814eef86e60ddc5f44ecf87860f1cb0a4ea7867a578479884af1e293a6602d807c9caf3c0c02095d09c7f025c28e84449c63238440f82528af3395c23496311c7e38c42bc85ad04aa205440e8819110e1fa44738e991c7e395c71885792c6216b472f845108ca3c3c7538f209d8f02ec2a592e89d4f4ba4308957a9d333cb42338e569c7f395c1f785791d9e3a6471f8ea69d333b3c1688e990af20b547704eab8dde17ea72bce311e0615e4b1885ad07e2221440f8e310af2095cb184e318af2010401c8e311d4e395c7814ea79d9e0b4474c85791cba0b5cb164e578af201047678e3f88ea1174b08962c9c633b3cb188579006638fc01c80410b5a094c40b87c71cbe3c24b1c8f028af33b3c75395bd0af238c472b803b084a3aaa753c5791c6238d40178e5e9c6315e47188ea7006a3bbc7674e319fbe15e47188ec69fbf3b3cade8ea29e133c0c23a8f2c9d8f11a475545798af23f7c7638ea31e4e3cb476795bd2c76237c3ef8f091e0638d477b805d00fa05bcb1b4f099d9e57fc784563b9d9e57fc7818f090baa58e62d385fb1dee1bbcb1bc4211e3558d62ea85f8a90317e4a4086389d8f15e47635633a5ba110ab17d5d510661fa4aeb4ec788ce3c0a758c9071ded3a9e2348f028af30fbc7ef8ecf0af256f4b128ec707e221fc3e395bd1d623a9a2bcce351d4658bcb188ecf07de3f7c2bc88fb10fe1f1caff8f091cfe570c77b86e9067e3cc2b18cfdf1e4d58be71a8ecf07de3f7c75185792bfe23ec44287e12c5e0174784562f80fa059477b562d9d9e0b4474c8f031e5a3b8423a82d51cbd58ae344936e9fbf108c7ef562786e22d82afdc3711a393f7e7818fdf0b720f1476783c725ca0a4c14a8e312ba53f7e1e28ecf078e4b941498ea29c63010401a8e309fb71a242d14f998b2e0b3a7c0c2fd05e6187c1674f5f911a20427a6c035110a21fc3f087c700fa0dd49af4f3f86ea0ddc6964eefab7a38d274cc3c3078a0f1c16495fb058d15e6b138f810b623f6c2bc8eef1c9f0bb4aed4579ac4e3e042da8fdf2bfe3e64ade8e4f006a15e47a68e4f06760cfc79f8f5f1d320e040b280f7064e2144b14c7df2c3d589e2d58f02ab7b0a44ade5625ac4a16b42d58eaaac4b3e042dc8ec6915f215c405489d913a) (ReplayFast.packedGroup 6 0x386276bc0d32ab24f9a769c2290f6e53aa490c7b712413b2e31b87a70cdd3b1606a865709013ae634586b69d4b02841664ea18f7a4faa73ac72d06560e7410883669cab195cb2b4e53894e12fc25e8f8d2c9a3dca723c4fb123a53742b64e438452073271cc2332b3138b61b98371185521463d7957e887b1ebc11794d32b2506160c2843d2c9a38b44288e711f6e11942f88459095a3f32428c8511c5a10f42f88e43022e11642328e7490a31284716964d0be221447364e2d88d210f60c28e7d07c2308c2f88f070b5610f422c8e631d063bacb278e2d1c7239c47608fd11f6e3cf411f80410d064fa430686111de23e9a71cc5f1087a3a0cb278e631e0e16ac7ef84a31d7538b621e8f2e830b06142108f06830b17c471c81851c8e10bc7164e478b5617c401a843d08b2586472c4e2d8be238b4428c43d08b10616b3f8e4710a239f421e85ab0ad217c47418eeb1d960104986961b103a1b7c3ef851902b60614b0f8e529c8f17c471c4e43887a3a0a428c5f110a238e621e8e6290a339f421e84a91d0621442b38035008238cc7628ef503c2390a428c5ab07c2308c4288e470f8638e4466823f048a59e271cc5ab1846121c341840300ba0cf471c8ea51dea1b7cb0d4e4790fa0fc2428c5ab0c1a18447788eb92c364c3436f960d1dea391a2d0c2b326d110f621e964d0b423b4c73e88511caa3dcc25684a71efe3c347bc4e55ac9a00f42d684bd09623b747db48518b4200f42d695d3087a59347698f73094e10bc7bc443d9da63c1c2d0803d0b5a3b4c08b8e7d184615a42b384c7097a4e9476f8fd307da4cec24c937f1e8603c4010801b0b2219d42cb844f1f662144192834d051a586c36f8519087a023472a443d8b5a08fc1f0805d261a20543e187c1119a10f4b1b4851ab9a21422d0ced30be23b6c2d08ea11d5e3b562638ecc9d43045c10e85690f32159c76b8ed51f1a3dcc25f83ed267612649bf8f7906d6006c2c88ea105220a3276bc117043a15a43cc8567098e12f49d28edf1fa60fb499d937f1d420dac2c88ed68b433b6c76981171cfa1e7410e82170f3259347b98ebb1db216ac01f84bd048e172c7db85a11dbb3d2c08b8e49271e3b7276dced3022e39f425884ad0966129c7578ed51f1a3dfc7bc8edb1e1b3c342d3846b1f113c3671e8031022e4e3c7a38edda706059436f936c9db7172c12384830f3a087410b87990b43011c0328291067609941b581150b42546c1434ed388ca1084769964d1db63f6425f8fcc9db7131425c8fd29da73b4c25c84ad1f6d3b4e7de84a71f993b4601896169d431e2c2b48799271e1c1c28c4e7d8ad23c349e88ed09cd711a421a4e5b8ad23e4a721c6b10ab9308e2ea85d70be2390c76d8c2308b2396c7358f350942128c76e84731f3d39ae611964f1d05308e10e820f1c86045c0c685d50bae3b6c76981690f3217c43c5870d0dde30ac2b48c229c87175c2ea8ea11cd639f47218f3509623e7c2078f169e6b15a476c93d11f213cbe19e8e829cfb39f4721ce431d0539f63c587990be21c1c73e8569022e4e3c28c4e7d9d4239ac2ea841d1f22390c73e84b108523e7a76bc29127013a867218e7d1d423b5c3c587990be24e0c3838f178baa59347c884b108423e7a76bc5d70ba215a42b393d124de103c00d8f9f0962126476c4ea1843a1e641b585d50bae17449c7841d1dae02349c04e438bae17542f881171cc63a8422c8e5b1e2e01040198f9f081e10a47214f178aea4c3440e88831e2e11a47cf4f178aea0fc2769c5691e924f447694e5b8ad2396a750c5691d413c4e05082ca9de3159c051844e9cc7398c2368ef09cc711647314eff84664b2a77ac18527053bc63c9878b1dd61da47418eeb1de20cfc77a8fe11fb21d1c7b24ef59dea1d043a28f629deb3f5c3a18f5c9de33a0c3c58f2b0f32159c19f87071e4a3cd477c86e91c5215047114eed9f6214747e14eeb88b211bc7314e8d82021a0c40944599d1a115422c4ee385b219de0e380ba88b33a0c7718e8d08b2114c762867708a23aba33bd64f09523aea22cc4591d1a114c33b4e9da9fe4d7a33bc4512cd619dc7768ee72c9e12a4775467788a23c1c79584512c9e19dc77a85a71d3a3bc419f8fc90d060ce47a14ef59e263caa778c03b07be184c16e824311a24c243f385532bad19de33b84c1095e3ef233bc61305ba090c2d38f731f3e3dfc1f287410cee4c2274ec33f1fb111667468ee31d3a3b2cb278fc31de211647eb833f09563f82778ce9d1d963e24b278fc3067e12bc7f04ee39d1a3cac77f8ee30b5a59ac778803904aa207444183f108a23e22771ce831dc63a34b358eff1de23cac78b823f0b5a00e42b483e51dea3c349e88ed10bae095440a881d08a257347974ef587ca184c2ea845108a63c1c792930107e21d0443e8f35119a0cf43418ef49e5f184c46686830cee3ce419e8f8c9dc73a34b358ee29de30b8c16a8ef09dff3a34b358eff05aa3b8a77fc0391e5616b4797888507e23bfa797cf2b103e59f277fce8d08b63c1a746ce8d1dfe119401d8f069dff3bfc797846b1d193e5e75d833f1f913c4e2eb85d5067e3e5a77fce8d1dfe3c4c79585a72d16119479585a707e23c1ab45c611012e159c44288810fd65a2a77fc2e51dfd500e1129402ad17239c05d863d2d1306ecb43c7390ab909be2eb805b04dd)))) (q (q (ReplayFast.packedGroup 6 0xd02ba5c32b26e25d26108836aae8f008409a573d86ea5cf2b8cc1210aa61ea42849718a6771c641d5933aae5b0ddcba347fbae5a1feaba3c50b2d355d1609b836eae8715140ce92f2ad8f1544b63937e9997150c66557418c460b22b9fc01901be51fab9ec7a50446142c09086a312055cee025863ea78f4fdc0fb93c6ae730ccca7f53c782424f1a9dbc375276d5cde4cb8375153d553e4ac8375127921661258249049a553a3ffc35d10b2215446387ff11fa248c0b984c50de55cd60948188ae67144c9a65731846615cab97c22707660f4442993f4ae5b06743e9569b824208b41d9855307a221cc43b87fd100e5a6a481c13d0d82240ab6bc20909e5539619994e4ad330dac1b48155051553f60d982ca90175a6440553b7845e5b5c9db850d0f5e53f2b95c13709ed5b862a996e0ae53105427b46f98df22f942848d6aae4f091474655698f221e24ab45725845e3cbab91c6190c9d5c860d5971f86560e72b8ec249049a0da2b8dc41525e95c66111856f118623043fe88032d375a6c0b9571787f20fbc21a5715ab6e1c641d6890d0e99242e2b18fd10e2e22e448557138bba182aa92cfb3075a066ca9257118d321332b87c5910b2e199ab86c33307395c2e62d83b31ae14fd63d286a30de515b62a781210ada4fd40b8570986e234d2b80c2732e015c1e0248134ae0b208c193570384e60a7ab80c32f06d15bfe3b2846b0ecd5bf63c487970d561c1a79fc3ed07d213ba699cf3f1a65557e12683ed0d2a168aa94d52904e622f2a7ed6ab290653f4aaf4a51949a29442d156fb865e0daab7cc3732abd5bde1979464a7ef1424117812127ee4ed2ad0c7890f2e1aac384443d8a1204fc21e957f09665682b7ac723034a149a3b8d2c509e91be6285850717c11bd637c87710de95b7eb6f8d9aade706b424e56f1835a0792b77c3a70e325bb6351874cadd7023415056e984522d02b73c5550a755ae627a96b909dd5b96117813d2da55b8e38b819d2dc31d34404c80903995b7e3518d98adbb099c14d54efa9de56bab6dc12102f15b660d685570a7515662ac9448aca7594c05d490392061bcab6bc50d2dab1ebc2b956d3a7ee15b2b68c32b25f55b3e0ac836ead9b051c26e55cdab9a51fab65cd6b06ea34ba9e2d3c50ae15b26117822b16ad5b1e994856ead8b1ebc68b56c38a063422b60c88d2c5d5afe3d4854d0add5af624284dc9ba70ddc1b88dd2ad7715441d995acad73054c24e56b784e60a6ab5ac32b26e15ace108836ead6304f41ae56af8a7614d40d8936ea84b1edca12887aad5b1ebcb55c22f29615aa63d98572ad4f04f40b956a58f6615aaa58d58b0a1a52c2b51c5d529715a8636083750ded1cee39d88d2ad3f34841bb8bd4ad3b06dc0d7849ca62700cc7e1805d262559060ac836c800b238c47592df103e001412a562f8bb65902aa6c12f2a39549eb17961aa85f231c44f856b0ae614fc0f9942ea5f322e443841ef88a2119429d41d3833a549caa641d1a5f211120bcc1d103de074a0bac17903e205d2b4dc1f703995a6642b835cad2f33dc1b98cdcad2b097c150569380da0a32b48cbcf19ee0dc466e568f979e1424688568d8aaa1d8ab3fd67f185e1424712568b982a14246fd47d980e20a2a03fc7d900fd573606e95ccacff142c2838c28acfb1b0479756798d8204f49d656698f5e08bc2868572ac8b003cb34564397c214045ef562f8a1a14146ad561b97ca35ac2818d5ea62b1f7c419488d904e223498a5617806a59b2acdc2352b352f5e1b98bd6ac1b1e243cb86b30c0a1c1aaeac0311ff1574e1ba8caeab9b028418a55ada7b64c6c43d559b8f6e52cc43d559983364bca468c03b0bae20ea392c72511a1565601080caab1359cc2b9558184e60db2abac27328a520963f38824aabf1b0437b5543806a01eca9fc7d911f5546e9db8572a9ff06ac1ce54f79a320ec467b54ebac860fc2a69ccfb076a30f2a52c6112cd952866608c35076632caa4fc8fd0de551b659d8b63075a2dca746c3e51d1920ee2d5883aa8bf0b94b175431ab62546aa13d35b2b594f0e11793c2906b0b7441a43358b3a0cd2723c5411c8d3b8e04a8ee2a82700ec1f84f2f8f4a3cba9fec5432b0120f632c883ca74b16acb0d538fab1247aa9bfc2292b294cee3d4953ea63f1cdcaaf53018f6a517a965c501263d3bae2ee8eea9857307c6154ed784663b5a21ec50108794afe01e930c9c2b153470a52af8b624ba2937c2db2ba93fae11d81889fc308c4a504fd9876a51b27ebc233284d3f462a49412924b152449249238abe248a157c2dd055d3b660aa8ed89f9b0ebca1d4fc380665a027dec0411fd53ece1d6959a9f63155caba4fa7844e52927cfc229293d246e39a891a91eb090c47a487b8f6e21ea783c0471e0d3e4e17794309f23045c7314f7f8ace4afa7b2c5ab11f50abe04a8613055d3d8ea3f82c69ebb1504a7b4f4980824c327a1c6db2a853cf62ee85df0f413cd62a893fc9e5f141cb22435d8d820d7278bc2b32c953c362b8954709013c1e14b93389deb06b429c44958e5e1252778c2110412079224ac1ad092a155c29c4eeb8c3216ec2d14edf8aae127276ec79f0f2e15a40ab84f51db701ac10f4ed984f20db24cec22d02e5266e4cd899d0b452146280885095f32be42818b0c9c3314242a790ce98574abc61592af09fe) (q (ReplayFast.packedGroup 6 0x193ac18d1b923ae12c4851582f8c9a1daac16c0c903d560ae1d194c2a8bb061479543cf8f6a51741e75601ac020942b30c7b32cc160a61d38c3ab04f070c0e39098b03f0fa4c0f5769987a33ec1d68ce299530e9c654480990125da2c12c7b30f523802647c54f0a82323a64fc54f0a82327ac11cd0b1a2a152c6214c418a9e3102c10c2d522c5504e2d59412afe316c4a0952cb8a824b2a9d1c2b927455f760f097f0ae7318b4bee4dd38f5a374ab80c7bb07b15bee36a96faadef1b54b8056b186ea5ac2a72c73729c951be330946eac871b54b7b56418e625ce22acc72b0ab1586e36d96408fb317b43ec4fb18e663ec2248c3e5092122862b288a09027091440947cb827a1f2a9abd7ab26ad549eb0d95272c85607e2f285a2a8fb466c8c6905521ba16c4c0f947d25f9607e1f88fbf00764112c0ec7af0add4adebe286eb0dde47b257cc04730312bce5798af913512bce95b89a10a0a2bca95bc50d0a02266a95ad2b52da64adc16a9062b0375fcc828c4bb097a42a25efc4fb0a122f7a820d05105ca0b6c1709040a0a34acc82382d720a14ace17192b29a0b344c68285051799287650e908d097a128c8665779a5ea0cbcbbc57ef8a122692145c06505153f7e2dc8fdea74706cc1cf533fafde4cfc9d158198b8e0992b52d6a52152130484d56a5898a130c8df4fa38f663e8cb524c2189f63082a07c7b3281e19bac0bccd5074a30e2b61d6c317a214045e456c38a1a5b0aa0dd41b2f99605619593c0b02713fc6825421846a5082c08ccb3197e0dcc657580f99662ef41bb8cbeaf771704b8957b7af7610b4bdb56d3a56a0b5c95b4ddd845e5b4a642cc851bb96036a0d9438b01733d466d83731a25602611a82291879506ea0d97c6b00f0e046275805af463532c01c4c1095240c2620c54118814ee602f93b8b003092c12382f4afff4c4412857fd8b6a44da858d0af216a12bc85845e786965f0c1a1428b8bce0a2abfdd1ef098e429abfcd7f9098e12c490f57f9a42e12cc90757f7a2be0b5c8f057f5a3c6131c85057f3a37e46dc25f909aafe301246fc57efa74612cc26391b48887223c22157eda02a3fdc16b9002afd75a5c68b57e999ea310c1d28ce6acbf1eccb2f4c0186e63002bf3c5b30b4e44babf2c3112ea95ede3c487972f6d5f8e960819080ff23ec01a807eafc31a54bbc4ff5807a3fd2befc5b326195f762d88192afb70ebc5d657d9806a3d94a3e82569bbb377464857d5a2ca5f52bebc6b50b9d4a6e8ac82d721c1459694d916505a643babd4d15705ba46b294ec2d9253a4592bafd7a92ebd5f568ab91ad05ae437a699cd3317b5507e3da941f287537766ee83a91a955dbe1b98d2aaecf0dd46df4bd79a662f5c5f24bb986ea240a5d6cbad17715a2eb45850b2edd5d7ebb3975e8deb1ec437a83d4af67043424c57a3af66316c1d18c86975b0ddc5d65737846a08b44d04e2d9c5a5e8c1bb8c02955b5cdc55657d3a19612bc86257d1a38a477c8db93a521d15f3e0ce85451c855f363da83d49b9b1afc6e657cba36e5f26afb90e8aedf141c6085737aede0ddcb9b435b8d820d6abe3c7b50cdd4cfe99f909ea81b503433657c5a32a477c37491e2af87041c09a57c18f66505270cc1211c31537e11194de931f0ddc1b9898eaf7f00e4a5c57bd846a5ec63db857326361dca642d7b1190a0e8c62c57bb8f121e5cbdcc6b10e0d5ede3588708af6b506ca1c57b3875e0e9469f57b1875e0e9469e4f7b8f621b7c3608e2d1ef55996b8e9664acc75c740ac96412df6598aa7ed3c129fa4dc2bd7c3af074a2f62bd6c6bf09b15eae1f483e708695ea6bb3822d044e2ed2404c809074e0ecc64248099bd60e94653474f8e32066c404874e977331f41b88bb8af4f0acc17a57a582121a5abd1ce2d1b9d302e60597a186e236ea556caad13553226bd083a707663222bd0ccab074a37babcfcb3f17355e76046829eaf37084410c80af25815e66a498867118e3e7abcbc65f1f3d5e5635185070a9a4fea37ac8530de95e4e125824705e55e4602f8270af1f546445f577d8f221e242ad977ca87b154ca1e53498f4a14349a44b41822e05ca59fcb3f16820eb45c7578da74e168a59fc3a707662cfabc5c8532afd376e38b8dda97df0ddc5f75789826a0d02bc3c2350ae55e16046975aaf070a8c18657818c92168abbfc8ed0e915df63268768aef711b43b4482f8c9a20baac4c7af0d7e1404ac4577982261272bbbc12f26f15dd608b8346ae9304bc1a5560386565d241ce4b8b9716580c1bb8375170d2e2e5cc8b3506e22e2abb9c7a91e19581eb03807c97131afc5c44bad97620dcc5d6577198120dcc5fe576fae6e0dcc4c84aad95b20dc455654ef8aa253babb6c32b2b9d5dae148836caed332446ee83ad1bf937e608481349ba71ebc3d88df8982730141b98c129b87374c6e15767846a08a41178bb0aecb3b64ac657638c460b3a00ec01d0032003c13c92c300e55d867008c93075a377a3b8cf3f0ee15d7e608822319215d76125824705ed5d6e12d82a09b9b1b046e657598b62550aba7c64d0ec91e763cf87910f3a1e24ba75757813e027410f404d809a032abaac62305955d4e054821eaea3144caa0574fa6fa0a3ab9ad2c12e6a00aa2eec5dd0bce0a7ab8ac6bf2e295d3611b812f271a079c0438081034e06a40158247049a) (ReplayFast.packedGroup 6 0x1e2438646a98d521abc2d159018f0e0f62b61c7bd32013416b618d049a13141c27d8d08ac4b1eecb12595da41e129490b595b864a47dacacd0c7096e4312c4cc24b00ce0fa40219898b2af1b3c27959438c3e650acaaceb90681654e01f83f0b2a3011c12d808eb29f0a4413256d78f0e5b5ac53c689314d65365a883731699652e67a837319b565262e18eb8b28f0bf405082f4b28b0bac789510ba216490419f90ba9f8f0e047e382b0b2873ad416480a50635650623b81e6a5774aec97d93d0b27f053c367851509e564f638d9516b27708a42a2857085df187c1778ea4adab08ccb6a489d8d7e141409f865701aa11fc44e84dcb2730ef436088d6ad270534b4943258cf20c9294ed29d26c1243e48790ef05be418ab67c6db2d9d3a7674e8f64b26f14b4bf0593586764bea755c5d71d5564ce0b7961eabe7016caf9448f80ba0f943e187c1091e5722c98d36b0bf564be2e58264ac5358a440e592d8d1214b424e592b8a2e638ac94c6d128a5649e27e86f6b24b153c490583b84620ebc05b983ab2470cac9ee48af827a22bcb585921874a50eac8fc2db0c7a20ac81a591d83360eb40e741d38a96074a33bc0970ced646e7538e5ca98315a4a60591988da0bf2c8bc0c92acd4dfe34783368d8f218c2a887190336524c1d695b72b5e4cdc9bf86c50d8e20d21c5c19b0715624e8aa91790702462a0f9cdc3185d03be022989281d303a40f980eeb22b0ef409e880cb22712e425b90a88d431a843198748b22308441ce590f8ade133c45288c09cef1eac0ce854b1ced56ce06a95b2aa570354a958ec48a5315c4a6e8528aa030e94a1d819b2a0164363de83d8b217099cb0d570d8e625c32c84d83327615036a0693e6b20f1a643b359058ab61daaba9c2c7014a5d4ac81c6b10e156406368870cb1ff1964c7ec7b32caa6152bfcc7b329766152297c52f092d42c6bfc90b0b1f75f84ac154e9890a564a0bac175045a53a2c46c10131190a2e3cb828b06d963e62ff86050b4563de3c7839cb1eb5f84adf83429a672f5c69957fd8b565ff294ac5ab0b6a4a52c79c58f0b0e182ac78c5930b16182ac77c5950b1a182ac22c24b308963b67a187d92c3563ae368836ab1d30cb41b358e78f220e72c72d4cf03c5638e046818eb1c300dc0e080bab1bf0a64218829a97af0f245eb58dd845a08c459858b58d6262d2c13d8272072071482b43258bae0d3c2fd88d925a6212413880090649636e0279338b0bf0bb4c0c53b9848602543e051ff84824ee2856c4d32b91110e2218fbe879f1eac31b985f079d42ae8ff90ad095e42aa8ffc4c7096247faa5bc5ad1f8652dcaff58d98aa208a49fd58d7b0aa4c6cbe64f5d8a823d74a6e891cb1ab151c48e55178a92545ac69c20907b5634636784eeb19f22e445547fb8ff605ca332c3c70cca1e82a15c22928556336344934c836b1554a9941b1836a06c2c65c14f319308dc0c558c7867a0e72c62c33b0739630ec5898a70a755de6bbc92fab183522c95c572f86e65cbac5ec1b728d6126cc5e58bf836e62f639b839c9f833f042588f86b17716342cf86b6aa3f154ca8f943cb17316f435b58a787d6170cc5358b7b0e21a24342821b09e506c60d8802ab16b1ee4384546b836e51aac59c5550a6962c639787330b4562be00a802702695d1e0089746b15b177c36985a2b157012c065589d8aca1584c4e4fa1b14a3e82c54c4c11f9522d640f88b4b14f18742d158a580766254c51c88f07e1111e2b285610136185c22358a18aca15842af8e08b13f006c09a4e078aca158c2af8e06b13b222c3e1889310fa110400183f0b12b15942b09894b1370784a8e5899814200aac4bc5650ac2184421f55f18aca158caf85895812e1102c49c10900555e361f383f32f1962463e195c8b11f01741ff4099a5be0264158819f0f8162363418324b117156cc17588985da20dac43c611088962162eb805b10fa3d349699550b107195c2a79660b1031454c2654e1ad52538426f54258aa20ecc7eb480b846a509207ac0f501e603dc405587f878a1b443d052a3a5460a3ac3ec6d709e961d6c3a8316b0f71a4434687a0b0f31b4c3d0869109ed61de2559112a24f12bc893587581ba0b32c39c5e3051961c634386850f415e2e11887b12f160f52c37c225076a02dc0e7586d8e2e151c3a4586b84620ec495c5869825604cc9f1586784620e8c95c5865873a045439b8731092d502606d9408a9671edc11a94b307a9618e43b88c72e61618636686cb0b45617e3bc874aaf03096c1a546438c865e02c2ec6092eb5616e3de93ecb0b3195c337559d84625672c2bd21b244612bc9085407846203543da8657280d5676ace80ec933b04fc35f87b107aa21cc3fe88ad11fe2674ac984b30de5614e2fe9852b0ab1eccb9858538c064c82c28c7ad2e62230c46288ff11e61bc43be8670b09f0ddc98c584d8d9e13d2c25d1e323d212d48df45e98bd21e82c24d34b03c94a3e25484c1251d049e0968127078e4f8c10f81a92911611ead8802b27c6019418d584584920c72c21c231301961061f583e708f160fe11892b8b07b151c242928ab0375674075544b829a0622073c2312896039a784c5c31e12193abfac689092d5fcec0d97f52fe560eea2580eeb0735a948dc91e9098e428ac1bc4c3236960d61a583410d160cdac19c5850b1e))) (q (ReplayFast.packedGroup 6 0x27d2400d78f1486525c36382250a7e0fac1f683bd027a64e44008ab7157e159406a8f9f117e1f4c0ca819d157614f4ad7c78507b1200609e83bd044a14fc0cd83ad10022ba43d4850925e65b1c071950d234d20061d6819b027a0ef4112856501aa64543e98205122e2004433991d292602c415182f90c5a56bc3d387a9161564e61128aef15922c4c2b280d50336645446593e716315eae30497aaaf1f1b1cbc780d52b522662bc7d99f1486525c36382250a7e64e4ad489ad1322264c38c83ad03360f644d189a70f0e5e3c9f35939b33e525cc9c819b2b52264accfc55f0aca2ba2c9cd939119656a44d68f9f134564e61de8225101a04dc0a3859d0b1616642c983e907da56a44cd990109ed290e36382250b3a162c2cc859307d20fb4c9c8a4314c6159406a999f2a5228c41de8a511f3e22fc46599ad322a1f4c4c48137028e4fac522878709ed66b61f583ed033a066c524946b1471667ec9c89e8b33b267ca358992b2731b1c05b81bb004a005c06582250a7e162c2cc864f3272418c31b8aef01aa03ac96388c527ce2c4ac9cc0b715d62c64aae8b0ab1e35c0424456e587d20fb409e813f2d572a9cac18af48d8f25bc4b986c7321a25dab50c6372b5d54ee4ac958312cd1b1ea9d895d07761ecc29f9363128208a44b28571118223b440188c7117e195c2b282ff07ba2524a9489590d8e1b044bd88d70aaa1c8c4b5553b8f6614fc9b18941045225942b888c70cae1594a9d89492a5264e44ac553b87da0faca35896b06fe14fc38b871f0e3625ec3dd953b2d6a553e10383daaa7725643d982290ae2230c47f885707ba527449e954f0a1a5b94b5596a12d6204642eb85f51025520e3d796690ad624f428096c112cd1e8e24487a3321a25944b986570aca25dc3d6948331e254a44ac999d077a1b0446988bf12de59a4ad4893ca90725dc4b98965129254a44ac948312de13e44bb87ad0aca25641de86570d82667446988bf2a7615aaa41d7ab290625baccec3eb07da1c4429a896b0e2e5c044bd548380ea0234a41553baa7625baa41d483127954ee2a78541128265fc4b547a389124d8c3d154d7a9ae2c3c3d98b16a9af1eb43d78b0a926f2664c2c89a6900b4b24acb431da54e0c723d1c489004a005c49b80b10196525ccd687a32a762014b808a24900b66741128805323a2afcaae8ab6900b08944028803258e23047cf94d715d11e8ea948225292e02c4cd887a3156e2a7406a999f2e022b22ccfc55f1f3e232cad4953b13262aec0ce99148f47667c3d185452e0254ec58347a38336525c014859d2a520cdc3d19299022e096c1a047a38f460f62ccfc19b05a20f74ccf83ad1f3e5e64a1682430cbd66c6a948225292e02c45748abf154e159406a83bb03365c04589999f323a20043e9813d2b52268acd6c9b52a5227144eb99ad335f64344ee59ada76e66aead4897cb3532714ac189d0926f6104b80893713c2273c31689db0cae1e9c33788f7118e275c119999b0ae124deb8098410c5a162c2cc864f292e0b44112953b126e66a45898abf333a0eb48d459a9b3522adc5778ae5075a4ff249bc3dd163224dc56194a3161554ee1f583ed2a7566a632b940f0aa2151458359a78fe203b2cd2c3eb07da58facd1c6572f8154eea9d8535040e66863c283dab33f0fac1f683d90f0a14d4cced99d0a96154457f599d93ae150c4e9599b8aa615344eb59998f821f5c03e599785660be2ccac14f09e1664e28899918d9e3cfacc7c3e907da1b0435f8a9f2b062b32a58d97f159d505619583429c730b94acb4acb85660bca244cad71596258417f8e3915a61ecc119807513fa195c49783dd07ce0faca5886df0c125eac27c85110a2e15cca0a9549159a265c46188bf118a18b403b8079114e226c96388f31d8a565c33883fb0162025c2d385fb1d3a11e446c853f0f82046c24484caa9632b4c3d982330cae24bc1ee8ad92962056cb608acd0d7e14042b99549118622fc46288ad11364b1c762959700ba025c017807d0fae662e3e0814309121372b60c3e907da54b60a7851309e152c656c8ad30f6608cc32b80d507ce0fa41f689972cd222fc462889b258e23cc76286712a5a146426895832d8252c454f4e3995962b5c4b0998b1c722b82cc5d98b12c166361d695aeb3172b5c56580d515a662cc567823301da4b1c462854127cd62ce1f583ed0e5662cacc4c55732fd38e671c8ad2b30f2ad438b946b159d38e606a823301da4b1c46293e71c723e7c29f8acf32fe2732cc2c2110412079a949d28324c212bc949598387ce0fb494192610962433a4a8ca4912a228e452282331c8d66060648478b2ff06b4a9d597d846a0e9c9fe597ba6e21cb419e8766b2f308dc09781e6b2ef0cacc7541ed90ca07b2481c6a30a16240acbac23903cd608e11b9578ade308dcb784c41874e5e523afcc4130451d663af87590f4165ce359870ab2e361ec24e59578a9e50aaa27c2290a8a4f127edc5510452513a30dc3e9080a3f6ccab46198c32186c3d043498d120d22cb7c64b0c8a168acb6ccf932d733ac1d38d1aaec34d6c2d1861f0ed932a63c286968b9f1acc2e74c87aec232a464383b31bd932a61d28ca8b2d3082c3c4876cb2cf030417b52eb8aaa4baacb2c2b705e9658e88a91250962421270bc5091c2d054e0a99956b2c31a2424e595f8f2e) (q (ReplayFast.packedGroup 6 0x12ec8fa90b9067a48ea9f0c59d0b1616642c984fb09fe2c3c4d18ea111920e941d983af157e2c4c9f08a50a59f14fc2ce858b0b32164c57d8af50a12266c75088c9259e0e941d983af15722bf452293e18e5a1ee4358974ea59f16642c9858b0b3a14244cd8ea111921edc94a92cf15e20674a2752cf84520fac1f6946b15725494c598afca52b0f9c1f684a7097a48a2913c3e707d20fb491484d3244d49d6afa983ea3ef142c4d1516f8cb22baa8a8c4f9229b2b84cc8914d1356141c4d1514d89f266442858509161d432655c946b15e140d6113819d03993d2638b87ab0e992b861f483ed332921964328fb293df27bc8744a1dafee43a24f7d15f05aa4172488c3e707da2444cc184ad0986496223bc477226124461f383ed2186432425490ce90974eec2ed8910904716e47a447cd863e099c1a789ef0bb71b441b44583869e212cc46426da32a287413685830f9a40d2136ca1d232a208c16e897305a23c1c570929527c20a441f483ed250a49d48a885db04d92876570918106722872425c84b112e290281ac2dd12e60b449f0829122891f3641185ab0bae09b61a7826c8b070fb48ea426d848225cc16880250b320f741f48683311a212c3e688970b06290413682a905fe0b2c8b7482392e60b4416e93e105223c1c1f383e907da493492c9263242245342ea805f206a0cec8fb834f311a208c138503585ba25cc16893e105220f9c8a692111e0e498c93385a90dd2287419c995a92e70f9c4b991b69e3312bc91a49739e320fb44b991d49e333c64570c33f15c10c9e0808381064e4b3c81a52ff83560e62570c3ed21422b8496dc4b123a94aae19d91808927158c2b08492a5530ef41dc8378a43708fc01c80972951483e3f190d1910e38fa845d259095a430a7e8cea111913cfe1f6921a9e335f24570c3e7236d2b5e149828c959f0cac1b483670f1e644255ac5d51d3929eec48887c948716c447d4973895e478a31cc65715d90b761f483e7086a29ec30485f107da535c5218b0b12e62c5cb9882331186230447f880305ba5be4554958315ee1afcac486f106ee269c95592a1205a276c08b854f279e1a8c56196b516310b761f483e7086a25cc30494d715d62c2cb9888c5258e22fc44d932d09122a4ca5f83e707da40448db91d52b2e52f430b82dd23c211ac25491dc85bb16c416e863925fe23ea521c3e907ce10d453d860929ae17c455a8acf0912255453e8a4315152b3e1f48a7b238a404402e83e7236e10d430494d70be22b5c567896512de5d6432b82352f812b5e5768b0f0cae5082567cab507d229ec8e2901100ba0f9c8db84350be22b5c5748acf06e6596a56bc231006a635cc2883770b6a2b4ea9f807c959f2ba45458aa72cb609cc1bb88bd2552268a55ac3e914f64714808805d07ce46dc21a860929ae17c432c867111e223fc56789772a862ad42da86f0959f17c432c867111de4cb41f591cd07da475478e8f190b3a162c2cc859331fe4d1c5878acf14a20a9455f946b15fe147c97386b90d7e3cfc57a4acf87ce46dc16895f704b643a255ac6b90d7e3cfc4b34a7b87d20f9c21a85f1141a252450a8a7b13fd2a7e3c787850e1129ee3d98a43b0aa195cb2a4a418bb65e4250ec3e707da423493390d109624a1a4e6c33f03d5265e3c7876492c32ac4ac18afc925f0ef41df8a6a91932b4c4cb8ae1125e669456788c90162122456b8a7b12c2034c012859904663b5c07585450fda273499680c9268e0b2c52082a5153d24be46480b115ae25842448a7b0a7e3b5c56948c995a62b5c4b0848914f6290c29f8ed7132e2b844648555159d23264b0848915ae08cc53d86590a7e503c50e87b327ce52ec4cb96570b4e4b6c45f932d0faa175c9a38613116e2b8449783dd0ab64c244e6871b11912a7ea658ab494872b5c4cb8ae1334a6104567862d0a82290a50ec96104662b5c3d9848914f61964069899715c224bc1ee853f281e4f9cb2b8f0d117e2314a5d85a70baa4cb444d88b7258e4d1ca2380ed012a185c01793090c7a156c2aa88e3139a2b3c247993c93fb13e450e499793fa2b4c4cb89cd0a7e150ca5849fd95a61ea42448a7b12c2034c1198571118a4b1c4fe80b101d527f656987a912c208cc2b888bf265a122453d8a9f0c5a2b5c31b9347148227f4151825b05f52b6611995590ae12a7e54f8ad6959b04bc0f14a9f95a62a7c29f8a42953f2b4c4cb89cd32fe2b3c2a18a43891229ec32c87a312c1265e5698a9f14862b643d2998f091229ec1df83eb07da157c1148551132e15bc45f88c711ae56dccc34a9f89122a7c53d49978a02143456696c1132d2a7e32c8ad694872b4c2a882290f52122400f83e70b260fac1f68a4328d62ad40cd83ad0e32664c56684fb0ade4fec45f88c110c6200c7d9943d1c860c7c4cb81170966131c9ee920f051e2a7c1a7908a94872b4c567880133262b32400c55104521ea427d8fd129ba15ba363c6b92e55122624486c71002290c9b189b513ae4edccd74a43a6c666aa400c6c709122004a949363136920069b189c48f4708cca0746c789121e8c363853f31e2290cbc78801292e0fa41f6993915de2b245588b1301aa0eec0cd958315fa2c643d993c2b27364e4cd68aa72a522832cd6c3ad0e3208947ed8f9f2f3218b446082a310060be4ccfc0b1323964e6a4b8a9d2a52) (ReplayFast.packedGroup 6 0x25de32b8661152524e61b993188d4f0fa41f686bf0d822b8234fd2e32bfd18e64ee8b0f0abe24e426983dd162e535c31c86a7117e2314996889b258e23cc56288d30d3e2a5c4bb8233268e56e406998ff0c2603b42d385d30bf62bb446c946f0f86233436195c88d3f2c3c35388bf29ae2c5c31c88cb10f2231447992c71136230c453869f160624e4269848915da25dc248c2350a825f34be3959701aa3b14aa4965701da175421c843b0b4e00bc02e85fb26da3a7446c81650922132a562c6a7118a23cc96388bf11362c3c34f8b030a822c5c31c893907ba1c5c38f871b158a122457689772f8e565c7eb8ec52cae0b942ea85a726112b1654b869f16061c8c56286a7162e2c3c49c89771637134c1ee977f0fdd27761dc83bf09122a5a353cb0f0d3e2c0c2a094d709a615aa34fc69f3312277234fcb0f31662c6c2a683ed07d651ac56287190a362c5c31c94d71272134c1ee83e707d208a49da83ad033622fc46093fb29de5b1c431889b10061a9c34f86370c5e524c9e68973012a12cc263842d24ba49549258aed08fa52ba42ac8c9155a24821aec96f2a861584a9288550fa65eac1ae81a5063e559455f57ab93ae54944b7819d2a861f4abc8c3bb077e29ca4e7c8c310ae22fc4a097912f561f4c06a89ceaf5706540d289c926e25ad418f96b113895e461dc83bf0912270a4b0c3e907da1afc4b0578fa2aa437416b919aaeff08ccbfc574f87d60fb446995b70e2e5372b95c59d0b1616642c983e907da1afc360899b2b0626429f8c23327e15be63d4986330d55b8e1958340ad570fac1f688d32b6e1c5c539946b150559562ce8029091223249ef823b07b60d143c39453066d57d612d9748ab570fa41f686bf0d825aaaaacc5630ac22bc2aa1c0d515d154ee1f583ed33394f361d693cca9eb034c06a8a7ca89f0fa41f68aa12b062b8a973c3e907da54ea91bc1a12801489e3d784d307d20fb4379885112c31b044b04a7f87d20fb4535958314fd47ce06d8964a29b0fa41f686bf0d8266a27e8c1ab32e92b865789583154926aebbf88c092fb134cc6c93fb045e25f2269cfd109f2134c570999113553f4627c914d09a52bee9a288c889a753d42698fd11625134ea7a84d323e6513c4eb8afb07ce0fb4cd28aff090a152492d84bb0d624a2a7e8c4d325ce47cca7a944f13ae2bec1f6999b1fa2489c2519236a9eb13ec57d52cf8a8a08a43d496e295f72bd4a2789d125ce134c1f383ed15f6153ca7a954324b612ec945833f067a4b3c91b5543a89e27442a794f515f64b9c26983e709461294935833f067a4b3c91654f589a60f9c1f69542a89f4b9c26983e707da65fca278af115ea1504a7a9543a53e4314a9fc4a724b553d609792e6a89f04bc269997f07ce0fb427d929f15fe121486084b924b547cea2791f2a843195cc0652e7a5ce508457a545589424302a1ac7b70f562c4a9f0d0dd2bee4632269c46d09a5487ecae84bb0946487a193c683064d135611b81e304220632269c4d309f2135427d8afb15c226ae28489aa95f7141c57d44d589a613e4cc884d525cf16742c585990b265084284899a93fb0234bd544d589a6135427c89fd067e1c2c30484fb09f2664450049fd9d42232427c999109a614fc1f383ed25ce27f43588afd29ce0ecc1d389d1157208dc9f752e789f6134a8fbc4310e15134e27c84d315ea4536cc88ae123ee2c3a269c4d5284213f458784d3067e64ac50644d387ce0fb426991db097646d285bc7190e2e2aea7e8c3b31fa1135697384d527c254948a68563216e0c7c27c83e707d210d4235807512de2ba406a9435162652a4c59822528422bfc27e819d161e4f740768aa70fda051c3e9543581aa5494a58914d0ac642dc18f853f0f4e50d44eb855728422bfc27e84850e2e2c3c9ee8aa70d92234c46b87ed10da53d4076543581aa0894a2a8489286a3e9aa2ac22501aa52c42ce858b0b32164c545952f01da29443f6932d28aa0c22a92c3b9077e122454552e7a29a13ec58544d5a7c2135423592e6a9bb2bfca358abea5cf16742c580250b32164c17e8a5105964ad226bc7b50ce113569f0914d12de12243da83b915d252c42f8856309f20fac1f682312cb603543389407086223dc477816f113e268c7629447205a135426b92e70fa61c44291853d15fd52c632b8ae8a7c313ec8a650b98f66195c85c51f587ce0fa4ad5514d89f245348fa50b9a172235a4d5c507135547d657a90b7063e14fc2ce858b0b32164c284850713362bec8fa89d1259e539c7e852cf9d4223241d98afd24a71ac41a151f58b32164c2c5859d0a12266c85b831f22a304bc1a050b7a2a247d485b89d10ab62bf42ce858b0b32164c96791f330b623241d38ab927c2494c4cd51f3a3e62bea967c55b15fa16742c583e707da4b3c57d86b70d4648ee91d84a324614b3e2ce858b0b32164c9f0899b1d424b3c46453e18a122bd2967c53f15ea3f5c4b350b7a3ea5084a5893e1259e42daa58c4fb2953156c4eb52cfa59e513e27d84fd161d508627d84ff13454f8627d8b12a59f3a8446483a709f64a564eb8abf24a708dc09793eea3eb47d427e91f522a247ce2838af4a173231cc9d50b787ce0fb494a90b9245247cc85b84a5067a48c2269c3e707d2128c25284d324a542e61f690b8a3eb45441f692cf27c2489c85cd2950946))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c45f889b1186229c46388cb156e159400f83dd0b260fa41f6892f051e29ac33080db297e51bc46b843b08721ae435f86bb0d7a2a8cb6084f7132204dc117880d0a42068426484cd229e16c401f91fe92c3148c31c84d307da0fac2458ac928d62c1c2a08a49118623fc91388ad12c216742c586b707d226b4558958315fa1214945928709ba15742178519026e5dda4d6c37506e62b844d6452389a618e435183ed07d6122c564946b160e150452488bf1136230c45688cb12c21a7435287af156e15941ee83e912f62c6411980d51d8a195ca2384390a462ac4ac1832b15fa12141fd959309ba26b40a1946510261e3c8fe97210ab9148e26983bd13ba234c57e85232d8264544d64ab78c722adc3518aee95d7134c4b9826d05c244ca55bc48b0c72134c1f583ed15de2adc57487a528d6157c2a68a4915ca230c45f88c1118e1c5c45688ff116e23b4c368aeb289e1afc58bc485161f13740fb940095d71e9426983bd0d821bc446b866915d52bc625792708a571b042954aed87ce0fac1f6925724f612bc93f4a498f5e15aa4f0c6c106e61bca4e1c1ab32f1267e16594ca92fb134c57f8ec706e65d2c552487ba3d2475c25791b88d4f0fa41f68ab92b062a72294c78f0ecd122e294887b0c7227844eb8b03091200941bf8599059e2324351859d0b16122c35b802907ce005c1f686a722e645b425890932b5204d2353c87b0c7227844eb8b030912270c46486a333361c642ce858b09161adc1bf84d300520f9c00b83e907da0a944b995a9026a14644be958307020cdc85591f88a532784294997f0d4e2bfc2a38af08d4f14a4cbf863913c21e9438c859d0b16122c35b837f09a600a401285990d4615345818a4909120cdc167920122ee0e043a68aed122914ae1ba97248a5314fc2ab899f149218e44f087a50776134c1f483ed15e2157c58184890a561ae436086a709ee29ac0d28137029e5cac117856f117e1f4c55480d30a5114ae29f8b0f0abe1e9438c852a961f2c0c2448b0b92ee45bc53e4b038e3208d46204af193c218e44cf8a490e320eec57f8aa70ac2291658595ab0f4a134ca5888d511fe5b049fa83751345267e52489e10c72134c4cf8af52b562bfc55389dd319e63524cfc9e10c721a8c2ce858b09161adc2cc83e70b260fb44cf8a4507564cec4cd812f217d2bb6463856a94930fa41f695832ab218e44f087a50e3216742c5848b0d6e0eec1f586a314922bd4ad58aff31aa1214436927d24e6235c23d8ae89493278431c86a307d20fb4ac1834d0f4a1c644cf8af1034a29141d597950e9a08d4486848910c6521c53f4a4593c21c642ce858b09161adc31c84d312e6291428c8a492f2a08cc4b34a4986fe0e9c581499f93c216742c5848b0d6e0dfc31c92cb133e2bb41d383ab14922c0e09795f52ca92bb696587192f2a08cc4b5499f93c218e435184d30a32267c99d897293c3122c589848b10f62784576863912c20eec2af87af161e2c1c2a092cb15fa2c0c45f88d315de195c58c4b0f891621eccc489e09607248c11796c113592bb61f583ed0e221c8cb1c8b0690f72bb42458b0f119218e4589822909a61ebc581856f117e232c43c887b0e220fac1f68723160e14f410383d6961f18e42458aed162608a426987af160615bc45f88cb10f221ec38883eb07da1c8c583853d1182200c9eb93cf135a045c9ca808d144921ee43187af0abe25840cd83bb11a62c3c54d8489074a21ec1b9838f15620a8ca878a24961f19845774b038a9e2c4a576c1bb33360eb431c81bb0b3a162c24586b700520f9c00b83ed0d462bb409a90be95db16742c5848b0d6e18e457683e7075a1a8c1f690be95db1c6431c87a5075a1a8c3a68915100e045c9e78ae1ab52232254bc5632e29122ec59848a95270f9c1f5864d330129661bb822d2f991c862699731117e232c996887930ce122454182a52979122e31c84d307d20fb4a6b848b16162c04965854115ee560c55487210ad6230c47f8a5909122a4c3308aea94b31b0426983732b5a1bcc1d183a50d322964c4589da8e430fa41f692cb15ee560c55486c10e46157c2a0852b8776134c46988bf0ad5122ea6b863909162bfc572855f0d4e0eec26983e907da195c29588d30e3a1c8454b89d30452066c9da88cb15da12244648a83293a036c4cf93c3322a2b82576c4d322952b163269566952f195c499873915f6134cbc388cb10f22314479823507ba4ae4be08671074617cc2fa93088a57134c45f93b52f0e2bec4e9448ba9ae0eec31c84d307d20fb42b08723034a122cad594b111a6235c3f688ef116221b45748a97154e560c57a84852b265eb4a8b852b09ba268c23e89d7026e07c44b791f5085e5dda54bc56129ae52c431c95ab11ae22c448c84d313ba2bd44b795432d82268c115991493bb1214b66448ba9ae122c294c7230ac20eec31c92cb0a824b9c360852911a622fca4145298cae2592245c1a50e460eec1198e470c72134cc2a88bf116e08cc2b087390a8214a4293848b13ba24c454b86c111a6195c5714a9789a6615446288f3117e08cc1ee8a9711a619bcb2b86bd0c2217d4372930931ae5dfc2448a7e93bb134cc2a88cb117e08cc1f483ed13ba2a5c46986b909ee04dc40680d5289d2a5e32b944e93bb134cc2a88bf04661b0446986570cb229f4244837331ad) (ReplayFast.packedGroup 6 0x278455143fb834208cc31c87af118a23cc4608803117e226c46188a7003e1ce426984cf039602d405b8af715c6035432b866f294a511a1eec233003e18e434c949d1192280457b82012f9a0dcc551430d803e62cc2458abb13261214b608ab8823b230440188bf116e230c456801f31661ce4245863909a60f741f6811d125a2afc4e48abb12ba264c3d78229033a545cb6085250eee1c6c38f8ab909b213740a1814503e21a9432e84c7293a5f3c0e588c9075e02d451c966d243627d4326825b225107c647f88a70c72134c1ee830c823b230c47f801f0c72134c2ce80290b1616642c9801707d20fb40f881a10f5e0474194c99b2e5604d4ac183290de65c04556432993221a6400f872d0c7200941f383ed21620d2c1b98aad09121eec1ed8765040e62249b4411d8c7207c40d087af117e22dc461801f0916134cb6089670a46274411995170eee1c6c38f811d0d3252744648a0104022a8c1b998d715ed08060128599065639d4c0a834304e624ba08ec93111fe229c00f848b0c72134c1ee83e907da1bc437984cd099216ac08e803f07e2527443e88c9109223341b983290baa2a8c19591fa834306844d141f1917e22dc99688c311fe229c456801f316618e426983dd0d7e136426e81ff028e07c449a89d715fe2a9c49295170c2a1dbc3bc871b04020c3637884cd099217542d5803f27d1080600f872d002e1a641958e75302a5d2c1a1826705461e1c1868765151609ccc2f41f18c721ebc0f8848b2a76007cc5984d3118622b431c86bf09ba051c5528933040207fc26c8563117e226c453873907ba2c045728657288e0fec46986150cb6133408b8a05011a4e54b5a465b8d3a1a9439241f18c721ebc26988c3115a1afc26e81f7117e22dc00f873907da149429386150e36196c32e81f10dd21fec216842f251240bc235846d006a4a3483a966d05ca48e23fdc4d307da0b74218928483e318e435284d3118622b435f84dd028e050c0f884d909a2232c43c88ff09160f74c9385d510263cfc28c801f07da52748f888c906565f345544749806a2b4a32ec3ed07ce46d232dc4d30c721afc46188ff0f5e22b426c86f10baa22fc45b84dd03ee149c38d87790a4a18540a381ff265a229c00f83dd099a132401f85ab07e221f44668241048624ac18689291cea09cc49340db82421fea00fc01f1626036c31c86a30f4a007c55b85650b3a162c35b848b07d20fac1f68abf2a4a56aca358aff0a8e61b432e890d2e9e11ec576846b2501036e00f848b07d60fb406d854729b914861f583ed12d651ac4ae40db81b61482291c3eb07da4322290c6390d461e9400f8ab70aca122c26983eb07da2afca9295ab28d62bfc38b874d1226243447f974f27ea1984545848906e60ddc55389a3141a0cac13993ba81b718e4351801f156e15942ce858b0d6e1cfc57580db2a4a2a9c2908a450a31148600f848b0b3a162c2cc85930a4223241d983b113ae294406492948a43007c1f683eb09162afca358aff0c7256aca9287a5156e159426983c909122a2c33088d7116227740d0d6c115e9036e1f483ed2b0618e4351801f0b3a162c35b848b07d62afc57a851928d62bfcc1e855d035608dc2368acc803f16742c586b70c72134c3d7852312c2153452488c111da007c0d080db0912007c269863912c2153452488c111da230c47f85230f5e122c9fa83770a421de438b953b029a196c3a983b3076225cc7d1842f2eee276a32ed27708d649e232dc9610a42036c24484d30a9a1cfc9cf45218c72036c24484d312c2153452488c311fe1ebc29186f10772230447688bf156e15943a6874911a60ec42d386570cb61974a4040db8c721ebc26989610a9a292446188ff0a4616742c586b7118223b400f852103421bc406d837707720f2445f932d118e2adc24580250b320fac1f687151096099c42d946b0656233c2ae81ab07320d0c497c25b0595233e2b283e707d20fac1f6926b24ee4a2c93f92010b56175423d82451d1a185446b485ba81229ca425c6390f5e134c37885f10772159424583eb07da2b3c53989930cc2514c9dd88d70f1e42dc046853d272a0ce414e4715a7be27d4195884a8a43036c26989610873153476340db803e134c31c89610a9a292446088ed118623fc29187af0b3a162c35b80db03424fd206dc59d0b161adc31c87af0a4625842a684d314922304476801f01b606861f483ed2b06122c31c86b90eee1afc3a6874915722bac19594650a31036e1f483ed003e560c1a684d30a4616742c586b707ce036c1bc815b0a3209b49338fdf2265036e31c87af09a625842a68a49118623fc29186f1156e2c2c00f834d117e226c99688c70aca16742c586b707d60fb442d885d25a6221c0d0946b08725aac46b80db297e51bc38b95ef14820c3221cc3ed077e3f14541848514fd0686245863907ba24b4bc88ac311ae17d42f987150e26233a00fc4d30c7225842a68a49118623fc245801f153a1b0429593f513260dcc570401f89a618e44b0854d1492230c47f88c70f5e2adc2b2848b003e0ef4360852b27ea0dcc24488c912ee235c38b95a92a75007e1f683eb28d6134c31c89610a9a292446088ed0a461ebc552871730da1d34316801f09120ecc1d889c514620324ccb401f8b3a162c35b85230c721ebc4b084d30a9a292446088ed30da)) (q (ReplayFast.packedGroup 6 0x464c9d284b1095e437484b833f2339122ea308213123d122601284d329650fee55a918e87d71b244ee430d88da078a16ec23715990a9617582a0804b0b7400b80250a2e27f2012c02509a6268c49e8233054a269c3d99855118a4b1c479830d13125dfc4c68489133224dc71c97b0861b617400b42a5804a268c03a8025127a08cc2698999134e1ecc15242dd802e134c186851705ba01d44a48a0d142a08cc3d982a513fd0c36012898284db196418640298f725ee2012c26d004a00a400f88c9002e134c16889730a2261744fa8a01141a4f5c7ae89b533122812152c0d52d0509b6269802505a210bc4b94025802e056c01293890c1209b421780170dbe134c1f383e92fa109b6269842f04d90096014801709a616742c585990b260fb416e8511054a6434464822d004a28e452893d72f6225444de83a71efe298a012c22d004a166416683fb07d625721fdc0250b320b34269822b07d629cc55f977f15850fae26983a32f62530c54542a5802e134c16e82a50a2200a40128599059a0fb4244950f06e208b44ac8a9d154e28c45508aa327ae1edcb7c8e47138a2ac47bf8720854b005c2888029004a166416684d307da27d44a489e914022834152848927aa3d74b7c89b5140a3dfc51242a593ea005c1f383ed27be27ac152913b22ba45643e684af0962454c8b3833d211d0f7645d94770fa90ca642e881684031e443b341f184b60a62014c3eb07da51ac014837103e22a945508aa912b224ac00b86df09a61ed432b8aa72e62230c45f88c51196229c44d92c711e621e424841f18402259401481f1040225241f683eb28d625ac00b832b0bb609cc133997704221b44ba584d312f625544b785430cc24f6c45f932d2f060e62100c0170da200a4100997706565d2c10885db04e6289450684d32df2247c4f4420184020fb41f49583002e1b440f8802906e20f241bf84d306561c54ba585db04ce0ca453f8afd28121eac42288c72e622bd2194c0170656176c13386d12e960fb41f5946b09a650d41949731118622fc453932d28122a0c54d85432df228b412d96e30686045c34c848509990ca600b86d12e960fb41f5946b15fe2a2c58984850a8e0ca2186c267061508060f88029040208b4186435d87720674a6d430d802e1b44ba58aef0f5629f419585db04ce65dc108830d15d10ca600b832b0bb6099ccbb821109a600942cc839905460b2c182825b10825b8c1a188a7022e5c42186c4d30ae622fc996830505460e62100c30d002d07c60148371002e07c410080d515420c364ff82730656176a100c02906e225640f880170656176c139894883e353d48f9895483430a8c183411d8da20db206dc7a90add00a6464801fb21a005e31c811d002e0ddc0f8401787da0fac186946b0402047406d822f0c721ebc2af815b003e134c01483e7002e0fa41948135229a274c0d08923118623fc379908d0a32560c4e2813d139d0ca6186801f2aca0c7c39683ed07d651ac08e80db045e18e426983292e420d7455288770a82231c491435d803e036c08e8639268a613c4644329845e1ebc360813d0ffd0c36100811d01b608bc31c87af02b6007c24584d307d20fb44e4830d3166156c55d85411246230c3fe88ff065205cc08b89110a321344cc286a709ee1b043c3878f320e1bca194c11d003e18e41bb8afa840318e406d87af023a007c24584d304024ed4c5988c3157622b418693f706ea53a4353430d823a122c09e813f0d4d080600f872d07da18e406d87af023a056c26983e903e20ddc9e393f7075e04dc4b9851909ee1e1c31c80db0f5e04740ad801f09a60fa41f693b5118623fc9fb94c9026e01d416e851909ee1ae437986992dfd07c600f97011191036e08e801f091618e42698abf2a4a5b94c598aff12de08acaa181f111921eec10080db06ea0f6c55382072d6908060f8848909162afc00f80250b32275ca548a93133d07c64b79543023a08ac00f98b315fe122c55f872d2dca18e4a9284d30f620ddc06d89d72e422a9c1ae956081b7158406d411d803e62cc245863909a600942cc83e707d20fac1f6811d0ab62a4c100892d157e2aec4ae8993061a0b343d7854104665b0493d927124b645c44918ab90c2e230c45f86bf115a22dc26e81f70a4e1c6c0f884c7025e432a100c11d003e156c0d5820132f2268a100c01f023a156c54980250b32532c165848907921cb410089c32e422152100c01f023a156c0d5848b0a8265e4a9d411d803e62cc08e81a1834215042a789d28343275c2a48afe823b007cc59863909a6047419495252b56268c4b789d715fe550c0d0819d044a15842428201154e27740a396708403007c2458abf302a0a8c506801f09162afcb5a8ae91cea134c046820104e64e5434c8a8b022e52f426688a5107d0ca626987af12464ed41198940823b0ca4268811d061a007cc59848b0c7216742c984850a4254ec1ee8699293a232450282010dba25f21eec639003e62cc57f88c311fe214431c801f31662bfc245953b126652744648373140a2a9473a827315062c6c5804329823a0c3446188ff09160ca4b6083dd0a450ca631c81a10f5e007c269859d0052162c2cc8593002e0fa41f6832887bb18e40d087af023a0c344658879118623fc00f84d32d82259c4e8819d07ba0fec08b949d1192280404693952d6a) (q (ReplayFast.packedGroup 6 0x16340114355802a0934123915080470c74486967f0046007e32c801e804f0c7401386f506ee268449d98ff13490c0e18e8ad112be2b54b4598fe804f0c74586897531fe2c52011c98f071a2aaa00ac01503a61934c008015804e093412581d327820c741248015146a26e4526819b04520f34390913f070e0c0c1808355145e008c38f8a3c86ab0c7418083030abe0efc1ab87b706a90f36126824b03a64f043ff8a3d071f074c12682470dba0d02011c55f063a0efc12682490f6e1dcc43b886f040a233c4694015804e091c01180150e2a0b4c16c80cb20850d56b808a3c804f074c011801506aa0e3c3dd93eb06b2032c4dc8027049600548ab904f038204d4847438f86aa093412581d327820d6451e87ff22ad0d561aa82d1049a092c0e993c10046005406585d9209d0d56168824b063a091c0118015019641041aa89d5127e276432c87b329a24d1a1aac3a90d99074e1aa846f03a6091c42d435586aa1b340e9435586aa074c168859b049a092c1d883b50ff64bfc4e5435592f2074c18e859b15ba092c1aa982b158d0d562cd8add04620c7406981d305a20efc12680230492092c00a83e7073222940d58b05032a2abc06589df0ac20ebc05b904d20ce0d3c1aa944107990e361b8837313510d461c68351071d074e23f81d29223091c86f48c9849a09242ed4359848e092c1d041d38b3627e40e9831d077e0934124824b144227cc46487ab128a44fc77e915722f6034c118875106060e1443b886f040a56dc09b83590d720dbc4f6490dae6e2b441178994919f1ae4ba248c994420e9c4f941d39442093412583990356166c0e989f9076626c20e9c59b13ca0934125839903560f9c4fc8a0313621eac11381d2914b0934124824b07360e643c796b290ab5e4c17a80b10c5a529a2cdc247049a0d0c2cd98ba90a314346ee47cd84725332353c62d05f5197605882fa8bb3271c05b895a86a30ab42ec431d86a2197418e885115a10c7618e865d06a22b9c123824b0d4e56c44b68651161208c4ad992b330191a9e18e835115ce29344b682311612195cad9980d01621a9a18ec3510cba1f3455e885515a20e8c1d383a5149a2c4418e89d48b37616c12682471d4262bc1a0435190aa0d422c6c24d04925b3c2cf858d0b3616549dd85db15e50d4632e835108fe27e43e689f307460e9c1d289e514420c744d8435188fe0d4442a89f890bb053cc40485b84965f5242cc7b30cae5014acb43518f6e08d423f865d0492092cad883150ca203341a8946301622844123824b301a18b4b69975d13c90d4632e95b10f2e21641258249062a084c06687910ca2258c4b8835112ad11fe1238249053210c4b2343a185ea11bcbc94351849a092c1d0895b046a11fc4bc8351127e216c42e894d0c6e603242ec0c92eb9216e316846b08aa4ff429d896888ff539c3b98877113e11fc21b85412dce25a242ac8510cb90d4638c8235077a157c0cd8f9f0aa222fc40588630fa60d441c64851ab62092c124831504161e241ed431d8492092c2ad977d01920c721abc38706aa0d5c9d6484b8a0e5afa420c6b906dd20fe2a894e6902708d4a0747ff8ffe26e41d28a348fff0e8c1d789c68ff728f456e83ab15651f36126824b07320e6c109879130891d4e11894208ea30e9cc1f474bb19e2472392c6572f8d1a7609796f08cbb197434e8a290e2b091c12586cd08de5f52366c247049655aa32ec69d1452197453b83a3076229bc31c8a9883a7091c12582f505e618b405881d28d4f18b4bae469d8d4e197453b86cd15321a741d983a713821c54537469d951e1b3454c86990cba29dc3da869d13821c5453787cd0e321d2c48b88790e4a0f4411889528e4b197453b824d048e09241a0812f131662ec1b885db14cd1a763668a990d32197453b869d15021d44392469d8cba29dc54786cd15321a643da83e714de1c6434e874d0ea3245c43c8fa68e4b152c7a44715849a092c97f465d8e4a28a432e8a990d9b091c125864d05e9197638a872514521d444e08a8f0f4e1b3432e8a6f0e321f343a589132b52262c4a9822b0ea61c7c533824730b62a542c9850d150d1f36123824b0c5a032417d47538e3e299cad4898b06ea643454a47518cba29bc38c872514521c54123824b05ea254c3168a871e6a2a3a392c71f14ce56a44c58725152a0dd438a82d1049a091c2c6859b04960d0487c91690dba0b5c327920a8e4b0b4438f8a670e2a09340118249002a1ef44a993ed1382032c05b904d20d20d3c8334721849a45ea38fc24d04920da41b3878731a51c5632e8a6f049a091c1a183410dba2a641d689c130b662ea36ed345293a62ba366c6990d4f093412383428d4b1e9cb50469d8aa22a1a32ec24d0496196e1cc820733420e6a1f3c1b707cd18e6126824b2781185611785090ae516763a9876f0ea116663c787872a9e0e722c9c6c1027a1ff442b88ff02e65ac437981172b21162e2f18295270115be1ce83990c4e3c4a292c6fd0e021e82291d0e9094e439a290c5b90b5643b2269d0a13226428a267c6cd0bdd132625d84a524b5124625b84b50942497a244c5490aa6153c71043edb04e4f621f4c229044e08945ca43e7849a092c39b83a0804b05940b49010803f1ed4b2c4017802e007c24488c8802f283400b8609004a005c36f83e707d20fb48cc918d231e) (ReplayFast.packedGroup 6 0x169c2ae876106763d02137c0f907ca05940c289a900620904611851d0f16083c03e87d70fba1f8496987c10fea217c470961104de035c09292a90bf60d4c1b981990dda4bcc1ed8c1093fb17c47318f910316147479284651c79062eb26818b096239220c5c5ab007e083c10e8189184617c42b489a9031627f428c86df26be237c3ef807d02ca12c47a549fd89623eda4fcd70d0b4527d628e84651e4927ce17195f693db4c444f5418b9e5613e44d48c23043a15a41078e83031617a460f993093d700cc74c49e98e8659b24f2c0210599277e9de8d091a252776377883a93b71c3c14649d9869e0cec79c49d785ae3e2a24fc5e315ad113e24f844e93ab3db4b358ee693a7207c41149d18c02168a4e7c519137914763c989cf0f1614fc28e876893973caca2e89c9b10a3d924d8c4591cd914764e5964d0a3a27244e789cb2c9a14747ab864d136214fc3c5820f042e130c74883db32f6159c64285410a9e323c62b83a31905147623384ad095227444e7864d139626c42b38f511eda3a2428e833f1d5e274c2378e6893a70b7c0e38c5693a3273c32689cb13621e4c10b966b08c6116c1cf8ee71ea23a24734833d05b2071cc038f3893971e2c3c9853f139e272c3b149cf9362159c24489cf0a82151c65349cf8ace1224650854d1939272e4e889cb2c9e273c2628e82939f3a7c26189ce93a312ac25489cf88ce3e324e5cfc9098227262338f72938f0164ccc49c5843a083c3819383086606224e1c083005526f66158f1e936b1c2461549b1842e14fc10781e9136226f470a80b10ace15342a084fb1c1626d411980d5138627042b949c38f5e1edc711985b1bed270646292c712ed26f610b853f041e07a406489c3138226f423484a91ea127062b485671ab612146b149bd9362270c4de83b10a8e1e2c2b389c0938726c429f820f042e079cb2781e901923d5c4e1846908ae11bc7b98eed0e8e35b417084c11f2d270e3c585671ac638841d889c1a7da37d24dec5690ace386c2428e20936b15345cf49b18a7e083c10b81e90f261e2c2378768935b08d4c0649a980b6017473e49a78a0e4ed24d2c6c92a6a266c26f86832e0a58ba4d1d649175e0e9c5d849a1ad6e09ccb7b825d04be0e844cfc7ff1291244e48a886d122622b458b499b8d925b322ccc5992c060dac3c298d2933319043238930932b1acc35585a29327141c2848bf893232644283850917a126465e6850b1a25263e28585091c1d185e30b920f0ced263634f95c89317592c19b46e390ea23cc3d38659284a56e43718670931302344c1c12f031d25f605b955a92f71f8caeb4979a19e4a7c8624977846603aa4bac7b30ce11b8e31986370cb208cc06987b30abe0efc43b886f118e1fc499698550ae203b4075934706161cf401780950bae234c371948492e7200cc3749718a9a539a4b7c715031525b65ef8be109fe356a4b5c06f1db525a630185fd0b45259e0db87372e3d259605b94628c5302b431482ca92c708dc9ca81e282ef07fc0bb4961875e539a4afc2332f29257632182bb2ba2168a4adc23327e510067af84008b2b16542f185e100e600aa4acc72b0ec9255e38b854311a622fc06d49558f2e1e243834953847e5802446c88d148117a601895a48bcb17942f4474b8e960faa4a8c08d30b9005e00b97608d53005c354494d802e65ba321c0170c85252600b953c81df005c0774945802e63e24a0c017318524fe00b98b0927b005cc5641b1802e06c249dc01731c924de00b9846926b005ca674933802e614a498c01730c124be00b9868824f005c093492d802e51c2495c0172fc524a600b979a924f005cb324925802e598a00ec0170039245e00b97649223005cb9a490d802e5d32467c0171dd5229600b943090b7005ca134855802e5632420c01729111ffe00b935a8ff7005c9df47cb802e446a3a8c01725d91d3e00b933c8e43005c990471f802e4b0a38ac01725811bd600b92c48057005c01545a3802e168a2ced48b0b391b76126824927750d561148354866b142419a46cd84620f52352c7ab0ea117661d586a4899312dc26444d78cb2135a2cfc3b31ced166e2b498b68b1b08d4c6b400585ae00120bac59f02e915b63db97868a5f1a44297447f8e565b9a221c5b92ff910f62d692be87cf08d4c6e43cd84625f321d0c15131d10e3e3db9824871b005c17f831d27c50e1e1de9678870b08bc21e4359875a1d3a1abc22927890d563d494ee866b088c2b64303848a1f2a154c3c917590a9e111943c83a71eacb7740058b6600120bac6d50669008e1119348802b00540e99345048e092c1d080230e420a9c0ba831d077e0934124824b129a295451e80d30cb208c43da943922ae44fc77e886f070a0e1c3e9835711a604dc4208a2e854f05d4011831d0496530a0bac023049a092c0e993c1063a091c4ad8359146a2b041c78ab312225f543669157046218b423a846305520a9ca10919f0886468a013d04f05a6410a011c01503a64d14013802302ea591c4fc4175ac8e093412581d3278227cc3da831d048e092c1d18a09128a279411a8854804f008c56a8a1116121edc0e9824d048e09241aa89a5053a0d0c1a080750d62045c58a802706ee05d2011c24d03a6091c9298022804f5fbc5844023849a091c1a183550be20c0c34c8355121a17c401383550be2)))) (q (q (ReplayFast.packedGroup 6 0x37045728dfa96332e545c38b992d5a2ca258ac22f16512c4e2d48b118dd22632586c7350b452c2e9b28478961340ec7f181691fd90436086936e960f40ec7f44b05884211e20f2c23703c92c0658084c3098a485a580d213098e489257fc4c121652bf625e84bf097249aa57dd0b3244a12cc90e4af78db21b542d14af5836214ea273c4e727a11896312843c95e7187c2d14aefa22a4214261912c95db04541c64aeb81523ad2574d9450b0e4cc2572c37518212b8e1da8c1695c3082c10c8a2503112b7600a87211549198e33187ff2c820b32553c16f154d2b5e64983a91bbd2b065608ad7248e1bac91f4ad78dd21bbc9204ad5846e078a568cd7f06e22fe2566c6e924612b264988706958f05f40c1821e95870f5c1ec820b29692b0690692090dce481255fcb8f07562e6a192c6e906492af61cf873513f12aee552878f00512ae63968aa4956f02842b782c6956b027c0654ab39b8a0dd460b4ab1802a084c105892f03c52abe2e38faa955b145c3854aab9bfe578c1a24aa98ace193a553c16521752a963588aa38f721d92550c2c113f3005412f89f89533084c10581e68bf31e3c3c2870683bf00d42d58f650baa17e474e87ad153107660ef81d9043d2a76a6983af076231222b3c9310acd2a6e2ea8a998b5653aa54acdf11b7e0dd46074a93926a087a547c1070055136e3a08747235d136646188bf115a22dc26c84db0eee07dc2934a8b8cae507a543c71526092a0e87892b123dd2a065b28b6106e62dc253fc1b10a7129f6057802a94ef24fc29a41f39b86304c0f94a739be20dc46e44a6fa3c612cc8ea4a6b8f2a14ea533d0eb22c20b5c8f34a63ab0e466a52ac6f509e1074630881d0814f02ac05387a094a3584c9dc87e2949b184cc8f4a45927e14ea51ec6132e4d28e60d98a35835e00aa518c3a32f7928be1059474945b59a498d984e9453592cbf04a25825204c41c6459986561662510c2bf036652543b6426f8aa609ba50ac06d00d2087a192c5a906492846023992e941b075410f4a058d9e14543844a039406281486684c12181281625484ab218d280ebe990d494031cb43b349ffa5f657f24fec0a9043d27d638c83ad31b108e611c93ee93db1b3c288870c93b3106421784f492d716cc12940f981f225aa4eac0f929e1179607c85e48a4b03e4292461981f218624e7c0f932e1272e07c98228eb303e43ac49c581f25d4a4dec0f926fd199607c8664936b03e4bd949b181f261e2093c0f9024d26a607c975691c303e4c3d480b81f261c23fdc0f925451f7607c987e8f4303e497b479981f23cf2347c0f90d1d1e4e07c9578821b03e4086474f81f21fea376c0f9260515a607c937c8acf03e43a7451d81f24bba22cc0f925b110f607c87a0843f03e410f426f8f4a5bb2107c50b1771062e0c585093025062e5e484fb1799061607c82490eaa1d6c320937d0b4503e610780f9030a062c218826f1f6e12c428e8f2508b211b4738426f841e062c07c964d2c9e3f4c2638e94843b019414a944c842f0ecc405420f830a1474792846d086203e41f787930946394cb2689b081f327d407c8f79031710bc0c240f98f26147479289f501f211b473440f981f21164218818481f327d407c8e531ef103e64fa820f0316116401b80f8841f025c04a89d481f359344fa8f7301f2061420e8f690316517402f8f471e5609041f287c10f9e2054413843d14822764757418b8866061671b81851fbe062c019851d1e4a159c4fa8f8d0b6e4c3440e87e908da11ac2298e691f123db417189a9012e5a2405d418b830a062c4fa820f1fbe3de2107c51d1e4a11b477c820f13ea045c21689cb08b239a2107c51d1e4a11940c28fdf0316061477c8f791d1227140b2826e8317062c27c8185043a083c0c8851d1e4a59342b482170f32159c61598b50aba3f7caf28f73094e3a220c5c4f9030a3be410e820f032200cc28e8f250ad21e642b38c2b316a15740f08fdf13ea39a40c58f5105be5ffa0c5d5f33266396a0c2c1850a3a3c940c58ec10dda1f7425184651d5d1bb60c2818b1d82087410781910dda129c75d418b830a062c21088e08317062c0c28e7b0fba26d47958703084e3b342578eae8317062c10e8569041e26d40c48518936b06147198ef9184617c428e8f25022e116472c84731d5e3a744e586e91d9926a697e881911ce16cc4eb94431dce1844b358f6c91c33abc2588ebb2c9a3b523fac5890c151f7675d964f1cf51e4e72987931f1a3a7c251964f1f911e4e72984bb094a3a24b278f728f1700cca5c46ed8f1615a43cc964d13690d4e019957a84df3caca2e89ed2c11062e2168f2a830b0874107818b030a06242b489ce830b062c0c2821d0ad2083c1378191137909be28e8f252c9e1e643c983390d2e3e442e0804f048e1e2c2b39383025e15743b286410c9a168c3009338831706143cc878b0e0e10b4384418583160614795964d067e271474a8fb713ea12c47bc418b830a3cac2e5851d1e4a08742b4820f042e159c27c819118560cfc358855d03c603243049330830b17c47318f9103161474792818508ca3d1a0c2c20f043a17c47c881891cc606144fe89a9006259340b2807d0fae4b4cb08834f04de0cec79d426f830a17c47318165135200c403e87d725a658441a787dd0fea1474792856701f2129c092826f0376) (q (ReplayFast.packedGroup 6 0x5cf461a4837a40a30d230bcacb106e0f5c104820707b21e143c393632e02432490480470b8e4e4cca88aaf125a019c1cf9387155613dc28c8c2b23aa469c850905d22be11ac22a803723ba185c8e6520da56e5f148cc86e72339482656593632e024e1c1a59949068120de565883715f210bc233899122d520de57c90c9078220dc75a8ac30b321612902ccbb19820d546585201a0c243b4c10916ca3ff311468c8d1106aa33a28fecc2b2142477425691d4a3f71ffc18d51f9a0b200dc84d51f588d660e28f9c3771a2d47c6aaa88a4a2ef154c1ac5173a1be3f7c8cf5171a1be57dc8cf516f89364cfa8b6d1bb2bee43b2565c42f08622b2a8b5c9ef2f9545a67ef90e8a2a30a042d14ee3b01e4f82565c46721920054565804730be2be42e393930c8a11ac866890720aa46348cc918b22aa465c2d5803b07e2542477150cd95ee24b2565d151219a241c74c93e08b0b45742e695bb27020d041a585850b1e164419b81851596193a866d169078a432400a85cd069643341a085c3030a0cac1b287bf0c32168c32782811f0145a6b0d8d04a2bb004c9c25157a1d2417416f91a6a2a343a482e91a705be5f2a8a7d0e922be417448091e085ab0b548d891bb20b21754bdf42d585aa57da8a6c20903c50616323818492cb0ebc4b249138a8e244a30bc2d90c2d0d76113835c915f1e944574017802a005a49dc0151275049e11b8126933b08b44ce49d78b66275a4f0c7b113c1262e345898a929356c44a449258db6249242dc01510b51d4600a8750a0d31cc4834513b85d65cea719c7ad1c6544e6114935c95d30bac5744aaf85da2aba510c0dd144144ce0a6977694031eec50049a78f5e269a894c08b010a446e00a802a8ad3099c2b45115844a49d230dc61b309942e6111951e9207158485c435d8ac20d72457c375120516061de88ae891f160424743cf87620f3a04cc2430131267627e899c81eb0ef407a41af835e61921c2c7af0709204e32b88128d431eb435050db846e612242ad71d10a9435684b918d098e467216acfdf05a943361978340a1974bec140955ea19300449c84eaf9d5e469a863cfb71a9d431687091bd05c64162861d07d214e0b8c81c50bfabee46da710c4b51c412bf685f8afd32b1430633c8834a17f498493384c5218542de6ff82bb2abd388625d8e20822b1a2c08a50b386d65c7438f4e719ce209241b34bad895a2eb492f50ab854618aa849ccf51a260ddc5e64e2da6e614f2496d71d12592b967168ae4a11b30b41b88dd0a10b0af417b5075821e087a834c3330735419e8349066a0db338c66a837319d5304e6098bd2a09b3d5c8265069aed20ecc1d28ceca0cf3124c148c3ca09f0cc41cc504d9a2a2f3467a969b188505e6a6c8178a05f40bc81148e191c229da820c6f509e540ee05482ce973f4eac5cf93cb140540be921910d296e48ca4d5c7a9135615c27f4c85d029e145420f81909fc74844afb91009fa72f846b583771a952e665cc843c9f233e445ed4355875a0d5208ac689022937c64988df10eaa10f27e4c22707a93f161d68d369f6f31741d98d729edf0e947b74fa3a96635aa7cbc7910ed13e465f383a717b13e36095813300553e265f383b317513dfeb3392b89abf357c6b584fd1ab5357e28384fb1abd3de6098812900553dce6598bbd06e232ba2b4c5790ad13db60d8853694d708545354f69842202bc38f4f5f8b861ada7aed20520da0b648b545f78b5659442fb4f57979a33d41b88cda9ea30caca324f4b8a9e15346244f4790161ada4d8c9b130fa168a5c3c6d7170d3d069b7853c9e7f33641b98cee85ab416487082d522b132866238c3906e630f2205c541194101be037814f08153cf6007801929c6099279dcf4318553ce62c285910d6d38f671e892a9bc733d41d78c42992f1c5401584590319322e31382c898ff378c6458c7f0756325a795c62708793c968c590dd05c2466a78fcd152f7a33ea789ce5f1e5a0b8c7514efd99c233ec1b98d1a9df345548cd82db23153bb682a919b05ca462a775d29d2f524d82773d29b23793b6e8dd84c72149322e1d183b119153b564d18bba9bc70ebc1da83a91bc53b3677082db1e593b0683082e523d53aee4108a409d5f478417090e89d3f3b841698ea2804f55ac01382df05b2436a349c69306853a0e16895db1d053a668c58e95a0aa0b7c86e490f921e437c82b82e323593a468748e8d9fbe46da744cfdf23193a0e770956f1cbd39f62d585a7237939ee01f907c9cef0dd45a64e7195ee0daa736caf728c92c2609e95eb2b152c1e5848b069cd3105c7a14e63882e13d272dc42d031d3966106821b03111fee3fd82989ca71cd439889689c93339c38c8d149c7b01240c74e378b824cc2719c7af0f4a389a711c5b50b725ce489c4e2195fa43523fdc5e30ff5385609889109c171e5c3c487089bef1cc439a89448bc31784c3e4ddd8f1e37726facd7717da0dd46cc4df192621c126efc6190c9d37763158af69b931ef44f64dc38c8e190457b4dc191c24dba6dfc5690ff535fe360972e9a132bdc21e4c8f932a1c1a641c0a12aa5310628998ca98471b4401447dd8f721f7260fcb1f06e22d32609c37119c12f7eb7d828c979308a41128b56975b130c5014b9f9406131c9d54b99a9821b5c2d14b8f9566380a5c3c4050bdd2c6e2a38df495cb) (ReplayFast.packedGroup 6 0x2012943d05d23c20b948d35211a2023f7c9085285963e2d6c1bb8b50a5030ec41d18c0c837300640dc8a14a4ff2bdc1b4527da37a467c1729058a4f705bc0b48ff08a3b1bfc355927b0a3a1e643118994a4f7092c3138968a18b5a649724a83950612ec8625279b1b65fca914c5cb266140863f990058d563fce00a89689c3716f437d86ff0d62377a66cc637186528264b487f38c46189c28e410b82160cda2ced83326ad141671485051c35159e22c9706879f108c235920082db05b44c84287a72e0d2a0b6c16d2d1e0a1c38586990d62062c93086cf0c6e1c343de8509178a15341e983b10b390a1eb478287204262d2143c5f102da0f3c20b9229050e2f4c5e3854d1ca90a1e0b7818b1e8649841198fd9050e23dc3f89375187e616c66c416d879e2f340b7816902da1c2c358818b1a2a1b3c38687bd1eae33d497d83b1067a3fca0b6c5fd0c0617c41e78bcd02de05b46888a0919fa48a4a0387f319ea34541e087bd0acd1fce6888cfd26ea1fcc14343cfa4f21c2c34c86b103165a3c367870d0f7a0f3c93090050a122f121e7d68f179a345467a822d079e5f3293cc5f1245249e42848bcf178e2164b2d80b7178a616c5d35279802a17f430185f11a2233f432b80d52cb633d41e087bd27da310ca978d150acf5edc35889330ace19043b2522996ae142458f52059f5602ba132c04f04c94086367818aa00b4c641e7c87111da0f3a143c6370cd9055ec7682870fb20a240ab987c9fdb1964be04a359fda408416c9004857f0e6c1ce82bf146947f6be683d51c4b374c712440b891215342054d059a0a37841d68e02a2bb5db451a83988e0b1ac43828aa492f34a7c4bc84b928a925e694f953f12f138863f8937495fb388457e508b9596658cafb908aa29b165c902507598b2066c69e4ddd8a226132554c5bb0bfa2aa2684c6590cae319a252c4bb094a48a2682cc8919292eb63ad87551a110b56108914c80c706c429e4061886210bc68282d500864574064813505aa11b4212806105aa010c047806700c661340c58bac9a0b10bc16a8043011e019c0308063309a1c2c508846908de062c75797ca80c310940304ad78f2e3772085c10b20e91266bd18ad73009018616a80610782341403082d50086023c031915d07ae0f6410387870f0a10bc236845713b214ec24c91fc80c3018416a8d051d630f147584d05a70e010c0ea81db13a901862178061120e496a030c2d50086023c032806306ce586c1958061067648c2030c42f00c20b4468297ca80c30b54021808f00ca018423797d51dc549d661597ca975b42848db84c323b92e7e3cd878d0e19280e5cf8a03098a2eb2939c72d0f311c1e3cd878d0e0d49c62e186190eaa193a930c50917a5427e84d84a9213d497e2d595c30076594292dd195231a47e625e90968c4b5c3c40546218c421892296d8390a5a4cfa8b6d1f9007e00ec81c428b8ffe0a2a4d8d16d213519ce33989b0a4af1de4a474ac98f722b2292ad1bd097a429a8f9c7b90ecd34261e28d0894fb24d453e516d894e46d2867d0790382433a609cc1319f50e4e1c98f999f320cda8a8d79919c5430e15b91509e7b189c2924f3b8da2215276dc6d928a10b56217842505a927a68648770926f2f3c8f98cf685ab10c449b990d13d2106416a91df20ba47148db92331cfa00ec2ea83f110fa21fc96987c7008e477c8ca9393011e451402b85fb04e248341a792aa93d327a402390c9048e106449b8c2b32021dc270bcedb23d927a616a947d22da1bbc17e890f197d24de49b82d508621e5ccaf8e1713d248ca70bc0470832023c9c9805700c60db448390c293d3385ca3e4937883210c4864915d1e76011c047893700c627a438586ab309a4dbc19f818b236e4b6c85049e9808e023c03180572726432400a841908620b5479e82d104c6430c4838f4306ce433419d860d185627a48f050c3a33641548ca918d2332463c01d85b107e2175443e87c3080613446824f3d85aa284479e92251dd6603a79dc41905aa51f49198e171e760b5417e4f3ba46651f40c59233219200543678f430ee201147b990c5097a430a70bc4191e76241a610ce17184230a270bc4ff1c2d12fe8d784bf2131494e0d5903aa48f61344b647058f1e1e143824061a192023c0308f6293d3469c82e91b723c600ec4f4523fa1de57dc8de5239a34e0b9482e5233ab0a5f2a8b6d38f22d948c621797f28feb16443fa522784261db2907c4a9250d33665e38cd906e233ba904c3a719cd47de5e183a717a5185e34b894c85ab10bc16a4585a31a425c258919285ab119c30b91f70d56005416a92090c2e47dc355801505aa657c91385852726483a2c2d2270c2e657c8fb86ab002a0b5416897cb0b0a253426795bb31da062a2c2c2d50c2e657c35583c7242e133c1408584a44f185c8fb86ab002a0b54168806732a25f2c4a68405031547de8fb8616a403612c90091b709824772912d419233948768cf91af098e42626f8c7b91be1486e12581131bfe0ae40155217802a2532907c4cf129948262fe894ca40312ec25b91b8a1af148c83e4af9b226134c25f91e891a308340f142d58862119c57c86170dbe10bc20c870b32e61ac47d59833240245ac16a93811e86009c4b642d585aa410c86b88d121c148162c4864e95974984afb912c955733045de8cbf195e))) (q (ReplayFast.packedGroup 6 0x32ec0b6818f022e40b461a854f134e2304465880310f24f3c65893191f4e0dcc66096b5195d05e60b6818f025e05e422d85df003e05b40c7859d029a21642e1833d0c8239c22cec45b003e216400a817908b6177c0b6807f0eb61d542e187610c8216744ef919523ba19cec0585c58a9e32822cec14f173219cc3cb98cd303d05e622d85df003e05b40c78117025e2a740bc8ac10b86578c35b8685269a277c8d34179953a344c6238b5b19f2346c05b855102f21dca22dc01502da08ec0c8814b264e177c00f8759031e40b4a4e8e150dda16742e2845b24091bb623785df82da063c097816d11f23a840c7801f0e160cfc3768abb0bbd1bb6bea86ed121d24a62a78fd691f3007c0b6818f205a56a447c8929197632fc61a8cb30bbe4da46588507229524a6ad48eeb2faa02c419f8339241a0e646898cf9188e33ac2a7819b1da523e60b695a9003e063c08b86ed11f232ec65f8c353012374c9068699067e141c2a7990f23c241744f990e891f356a4487833f10b348346898b5b19f2311c2a783af1fad1bb63ac86ed031d20de0a78f4330fa0a3200fc837003e05b40c7807f11f23a8400a8a6710b208dc096819108aa24a242cc01514ce18b4c6d85f113de009c65e8b49196a32cc42c8c35281a071c3a94a678b76187c7d589310f721c2493887990d5123e6237883782da007c7508837031e636c2f88a67256a32ec65e8b49196a32cc42c87b30466195c06a965b280e39540178671264623dc47c88c7113e21e4c2a9423287264ccb2e867694cf05b400a8a67046e02fc71e4a6782da007c75080b1106e063cc6d85f113de216450e846908da3b9c25a8a66906f108c41b816d031e1d6437698db2466243c65d84fb196d27be65d8d11188633d46f18a8b19f920de00f816d082e21722efccbb19662d2461a9425198101fe106821b0321007e0b6818f1552007c9bd93b12732177ca29812f15d2636c2f8846f004e32ec65f8cb3195e32dcc048836803f2ba40b6818f31b617c400f807f256a39a465d8cbf196e32f45a4850131fe453a03fc5f1016239a403f8cbb10b332f45a48859196901fec6d8bc6803f2aa4574816d031e636c2f8875902b62a0c70d814f264a1784110820d046e182cb2285a50b7a16fc18c89ef062a01fc65f8cb3195e32f46568373003d01fe0ad97ed22ca5e3c77397eb1942602c03f84b528d1386e5e38cbb197e32cc6578cb706e614048ca4bc793be2872574c16d031e636c816815b04961fd4574990926f64ec4467994327324dc419e89df13dd2ba60b6818f31b61d643768a831cd2108c5748cbb197e32dc280923295d3636c5744a83955205b40c798db178e4e6430585bd0b7e2a0c65f8cb3195e0dcc9f04a83950656125e3caa902da063cc6d85f115d232ec65f8cb3195e32dc5a48231106d1bb612580490142577438a86ec95d3277cac24aa982da063cc6d815b04764c5c993819107b6052c3dd98730fea277cc5c89efa28a43a48f1901100b6569a41bc3732b111d6610593fe89bf65345ad4385880e01ca0b6c16d13de1d641c28cbb0e162ef411786b119825afc4658879197a1ecc9a884df19661ac46608b49232a1a947b98cb1106b1b44b0144df8e1608bc3588cc12d7e230c456854d0d325b0cc2d87bd195e30d438689ed027a048435c8cb7321e5c5c26f43858eb205b4574816d197e05b465e8cbb0eb227bc5a49855117e226c554843500a605b45de83852ba632f45a48cbb0eb2615445f889b15523d0c65b86bf1182200c4318599196208bc3d9855f13ce27bc9b19701186a20dc66085512fce64744fa94932b6e1a6c32a865910690e160b68cbd19761d644f78b4930aa22fc44d838500a610d4554c3f91d8a32d21c2c16d197632f43ac8b4930aa230c47f8bbd203e01dc4f792210bea17cc8808253102a1f0c554840d24320e142014aa98eb2484232fc65f227127be5e387591e3627bc70d8aa900a649e25e3c75913de05b4c84970115d3603c8ca49ef9552636c71b84230eb217c40b6802513dd2aa6211875902da5f2a012d195004a428251accbb197a32d4c418c3493df2f845f18bdd0f66195c338942f11ed1d660b68cbb08eb14245de416d82da1d6436f89ef0e1665cc3588a351f5611d4808919523be46dc23785ab1d3a2f1c8b585d5228a0cec95d91c4946b28d48db8fdf21d24cc494349ef82da1d6478d8aa91c3627bc8af8ae908eb014c23a4ae995d24e5c82e82d9234d2ba68f191b70b6a404401a961921d127be70d8e0b049627ba554c16d146a05b4943816d15d246da4f7c61f15511d663ac846702da28d43ac447588ea27ba51ac05308d256123acc16d236e1d6451a9195234e3d7482e915705b260642e3915f0022013c7d58eb521425c0439680250382241cb908ba69ebb4e5c8b44ae99c6e45a251ad1e1234e3abc16d82e522be417499a93330b0e3a9421a870f26565b449e847598eb205b48a291b7202246544e491de8eb30054574816d232a46dc78d87f532124ec446797010bbe3f7c483875906d25d2c874836d0672650c2378ef1146a2012574c16d23c246548d38eaf05b60b948af905d15d24cc45618587120e2b3c7524aa795ee0db251acf5d154e28d2583d9a3187d2a9e5838aa702ca0b64848528dad92668a5e3d88511f520165e88bcd163e2e9c5e396d5016e) (q (ReplayFast.packedGroup 6 0x75e00a86450c961464492825b019219341a193630f7e075c90292a7255a106c27b8a290d2a5784881955f10b64b0c2ee8b988837107420d41d7af02096c0eb81dd025604cc28c80c90c9a1efc3498dbf9dd20a62349c6450c96249412d82670af2285401582f3252e0ae43498dbe83d324d40f4441b88360a829b0cbd11a02345c9468d12981330241b5530398a2316462d858d167548be6898cdb06ea2f32566cacd245d44469819110a6b7187ca7e949096134d6c584935d97b652cc5f0535b9a5a52cc6974395872a10f2554c22f15514d4e139961aa69b164436a9698a6930e343ff876ca67b555413f879712594ce604489c2a66b1e1c9025333a32e4674260918ca647424c49b8fed26432efc6688377198d4c4611996e8a6071ba488752f7a22e3ef4128881d0fbe01f4812d025204d4bbe0a692ed95ee249a94bc2b5252d4b9e19b8a21051d2d1e2178b3f885a0a8257cd79f167e2e441d28b4694d706a405748e18b2229ac470479d86221e72269caf909a6478c26291dca2bb41a48ae82850b454b8e20684211e85449e89391e4a5b740ec17952d9a93606b493652cf8a9a643a893d01321d652dc8e34327a312476c8b3832723a529560848a54a23b11bc1795119a24e110c88e85a922314b16ad48060a4231efc28c921109ed4b0e30f92bf2b7a0cda960c1b10a794a760459129056a4a72820d7471bf2410295fc2b9256f0cc489449b1af96435cafb89b0a5670f0c833493d927a5502958c9912f954aa678192a3abee3a8a94fc779281d4a761c68314a5371154a1f529784ea00aa94ac4c720b14a4e5a78b5d06aa2d5a91dcd1b1a26154462349e585a248aa4e0cf4b13c915ae4e0856a8de71ebc37944a5894a48ea947c4c71e614a2e8cf91af0976469a81dc1e926ce40ea944d1b5237e12ac8dc5287b06212b4c1b4fef806a00fc7f7527ba4f607aa940d06722e149ee0958133114949e605e80c3005525be05e80c312dd190e3aa875b0d5a190a4b7c237108225ba8d2c4af234949b69b9949b0b222912935d5f7236149a627093d0904b2094aeb5267a35620ec8cf525d88d607aa576c3150426086457652598426082c0f15241af9648ac25a84a1894246d218bc3170ea20c543cb8791071a041cbd24b1b8912102c58d8b453086328a916c38d0ed948ae87595f72371488632c88d6a43f3424be0520f97a62f2c2a18bcca11738cc3d487b31c5508063c482008a531e1c2944dbb8d823e124bcc9792115190e2b4864298fb31f46eb83ad1b7544ae05786f4a24f110c2db85ad24d9445e88b912b241d1326947912689231244264520fb0ee447289ad5f72255449e92e84ab24d9445e89a9127222d41fe94b9269095e4a22814d10d2bee48b2812d803204a12ac81444918922483c260907ea41f12449079266a4331e1c90852099a2a482467a4691ac965f8434844c9a526132493584a325151a461cd83990d225a72653c1ad0a6d2c6e58d8dfc993b329c2a38c9ca427003cc4f52118f1e1e5c5cc512b898212a489552058f1e1e5c3cd8b98a0ff12ac92c4a29945237fa2f2c5e50b45411e886907f0386411a1a4d7e1069212724f2cd1316ae2f3466d8d15045622ba093c27f024d26f61958f510f1e0e6a093c14d024e4de21cac627072a27944de453d927e14f2901c517003d2b4e01a805b15a545ae19f9395318945a62a98c42a2cb1c644af497d846625f224acfb1092a168a8a7c7af2a361ebc3785091a12242ba881cdff0e6e5f82880cd4b1ad60dcc69750b58e421d92848c12f212142be0978962a123030c05e908d8e2a4de24fec54f1d8d029605289fca03f3c0c7ef8ea29f57004caca4f7f818a02fc38a4ebd82fa2ec64d4951c95c72b8c75e8bb095c70ebc5714f7386ea36d27b4c5d70f150c3618681e69ebb0ec4ab94f1997ce5c246a84ee797520dc46264e1b9c362c8276ac7ab1efd3b4e8468dfc9c7b38f45f04ebd87622eea758cb5d16a20e9c5a74e3d9a960dc46974e1bac4e2d926f1ccbb296632ca60fcc1f16a1374e8d791ad0e831d048d446938d261f62682cfdf208532de1e08eb0991341548aa82d9231530ee5a8959b16ad2c065a88b3907662d7257fcb01215e2bfc85a4c33abba3cac7524c2d816e0aa61548c7717620dd464a4c2596ca52cc5b64c17af7a47dc1bb996a981308647b44b8f876a0ebc5c74bc7988e0dd461c4ae996ca2dc41bb8b208d1f1a3c4058344957f2afc1d88b9b07462e42554c23304522c72545c8fd0de10eae1da83ab18752a0e9098fdf2205299e87c8fdf240527be6128c2d0a0230ca4efd281182e0eac60449a3a3ee2f1247cd21f30ad21669208f192455165638a85948fb30d0c75e834a8ddb028c15e862a8bbf031c02a459d98da361c1d28d9489db480cafb90f881c3038422c445b93463b5460b83a518190d666448d0486a7013cc0c41798b660d4a012d35324f600920b6c4ed0219007e0b6818f022e007c2ef862d08b605e438586990b3a32ec65987b7046a640c660812f186a0ecc2a892cf06b232e419e98bf196116760b6818f025e177c00f81790e16170c0b6995f00fe167400a86411be116762ef801f02f21c2c2e1816d031e0cfc36f845b0eb2056c54e91ab2012437c01985ad26da4684c19914d002e1f641a9913e82f305e44c1816c82f305e465f845b1966) (ReplayFast.packedGroup 6 0x192e2e186b72bc64d342c289071cb218963df857a8bdf0a342e186b70d0a578cad483d70a320824b9444c98946420a248c18f07ae08844c883ed10710a161428854883b3ce4af1853c851b1934146440b846e04bc583415782ae2e1a1e7d06723510c9e21e85ef127d0a36233828c862f0c9c8d7428d88d648042178491079e005c289842d051a2abc22a846f082a11acad4815b05a20d0cba4849b15a2132494d906708390a3622a846f08d6192c322862d051a0d1424d8a02851b0bccad487bf09f2005408b804f0672060c85781291cda24f42c89069051a0c5c333933311c2602ca4d840b10f50a36133828d0f960a242bc8a150eda065432893333016328484583e90a9e18941ab493da6e64cccc058ca10a9e21ea2e3d1d7095e47a2248c25b079e005c04682a1084600541e78017011a171c816818f05421914325846b082e115449e926d0921171e1e78017011a2cfa1e7c3cf0b8e1c2c21197f28b8f0f3c23583450a22126c2108a02879f171c1e7870a8b8f10b42fc8da105da0ce400a846b1b3a4e5c2e3804f0842145c03086df266625546fc864512621a5c4a685d1171d255621689550a2e13e4c86862d02564ab491698eb199136862888343093611ac6ce851700c21b7c237842d082a108416884550991367653e825b168d2e3e81292891d3a2e3a687d2c10ab93326b488f57183e08cc7f68cc3177e0dc46634c9d84160864512818c991f65541a54c89882a11ac9088a67255a419a60bc46b08aa14da5f7c41503162fba58dcf4b20992a8614085da89931324550445f88be14f42ae4a778c5a005422a8a77163512b691e9235095a42ea604d25914d52fbecb195f724c62bc62d68e310bf529f6304870a81c35d1c07081348f1707ac953812b14f9189664397c1101115ee2e186250d6d132688c9117204a132489a8fbd261a1e2ca5b88150af6492483990d124952a8688b902520fe52dc9278af124ed29ce4648aa08cc7092c3314201840229ca57ec4f915f9190e12486428e631cc41ce439381520e4a5e4c01523f5268600a89a0933b0ddc4ce4bc79d063c4a547c24d151d2bce1258af2934b051c4d243518eee0d422c9c3750b252e6649f8e2c957b0894a2b49578ac2255a200c3e108012a863688c8e8cc7198cbaa495d95422af231cc63912b9186e288861a9283170c4a04b8f899247925b3c40b19392c1e0f1957d12c606a499c4ad18ebe4bdc88b902700ba57dc92742bf86660afa566d37b0e1d276668785451a2527066b68d630a96316241ec6f91fc520164ec8e630541005e233846b002e4802349d2d90b124dca30bc0c92e0d0d4e8d2919e84030ddcbb341d795a23662029c3d932d20f5a00bc83d00a6075c235842f082a10b422a846f040213e4316801706a61a4c1f688052d9220e200bc5c7002a5c041ec825d053e0f5c5579833229a1e1c103820b157a02bc00b8917051e006c19b921306890806237846b05da0f641eb87870f0a1e24110820704160e7c3b6826104b6193427c862d002a20e410083ed04ce0ce46fc85ef0c2d2496cd18b66907b115420a846b00a60f641eb834b0f0e1e1410382090a761464c7a84f69073310c5838c448d2732f45de8cbb251a32d220eca67159a3f7c8884201a6c238cc10042e7978e2e9a100d29323fe2f2441e8ccd33463322029c41504020b9c20e805306a647d220ec46708391776108821922551076173826105da191410093970b8e075c27c862d002a11ac22a841d06721774329caf718111076baf8015068a107450181130d2a4d2220ed32326650b9e237820103ae0b9c32997470686179c1fa8ee3004e3ad4195841c8ca711ac210983885cf075c32686450c960d2c28c974705ce080448381d706960d0c083813507ea045c23589c115050b9eb68961b2b06432c7c0420183ae11ac20a8455168e096c12e82e70a3200541a292fb2e8e04d46fc86f5020a13dc29b852904022e62173c46b08422d1c19c98388403080424482a8840334cc1548b8b15ca07cc5c7946883af4d8c0eb41e99a4252cc69141d788de119c10081d708d655b4c0c851909f2005477182e703d210764838e9883d355b4c0c8ee3004e187c956862d2da25becb0d827f050207a42d182210c8e107474a8a66883b24dc84999a3182e33ba173c1d7040211acab698191dc6009c1a1834b29220cac98f890731ea2a0c8ce84ab2325080623784670a3211ac0f58b4706724bec2e3824f02564a9cab681d709f218b400a8925002e190410095650eda2524151939304ea09dc0f485a3082a088433a869326662b945c581f330aa668cbe088c1118a194c32a883911e60b9c336841d0dd217d48e5901723120f8402e82450801005ec19914d002d249628c846b03d60ce497d81d709f218b4492935b0d2632245728b8b03e608ccbbf99a31b1e2fbc6d0492583ae146423581eb06724bec2e384f90c5a0054c19914d0c9e2abc24a92e127161a4c4928b99a326465c255919c924b2b945c581f304665dfccd18d9d1b1e3614cbe8da28d2734cc999441d94e64e820ebd36303ae1464235982d083a0ce497d84670bbb241c999441d8a32075c322864b002a19343df920508d660b409580c9255a4a9cab684f906860184179841d056a00ac203807309ee0a0caaf441d81921914168862d25b60884991846727c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21964328fa697df5ed426b4bdfad962f825c7c7891f2d2e2696480e8939700ccb03438d84961c5416682cb071a272a5c3c5a324e63a925b3c55b03d52c6e67b8ec71a212c5661e915119f52c1e3c38ca8959b1ebc5664aed85960b1c31394fe95d7189c1654ad195a240f48674ad1a17641bc0e1923c959b1ecc6b74aaf956e06acae548399072380c1da8c94938b3164bde8c508f270b544e282d50f252a867d18d4e929b11b4c1c4745ae163532272c94d09ca32041d18c8c89cb0ea41d78dd8821b139408644db8e8a136c8f74a77a3ce1d0c8f44a679f8a3542501c5af0b4e47b24eec5d704e11d963c487910ec9276e1b38edb28c927664878aeb004d27064ec8c4693630d3c66a4329812e621a12bc32904ad25e6c7d92fa8ff71fec150495592aa153c2a68c5e8327388c0c94071849201c401549559ada154c62c494d9a8a314c1d28d38925f1cdc497493d8e565aba390c0150e4247ca497d5132b3d13de99a84f68f974b843e548e18f1a53e2055c1110155113e3c7878524e102ae0558533089d21ee56b946490733edc1d883af19551f2e83485a28ebf359c4e0473b8cd21cea2f2c3e70bc91a3e1f3868f04562e523a8c6c117111d2e2a585511a151bb615d82f48d1f0f9c2f28c108ccb32e465d85431981194e62c8d6d075a34f2312c6ed057a0be2290c52121c216b48dd46179d3e3bea2f7cd0520b117b66a38d2d1a921d2c69b45e584662c522eec55b23e515ee30c85e48ad315548f944cf898212a48ed44919e621304790448b996632bc61a8cc11afe32fa244c3df07c2492222fcc01181d116616897ca815f40b43ac80ae879f0864b7d43139e9645a468a42ed8bba61320abc64d02ad0a3635489310cc90a0e2b4828e82af0a3400a82ed02ae0a0c1e7894d0d160d041898131025202340f88275252e00ac06082f28627117c176828d002a055c14183cf129a1a2c1a086870d0a19144ca83c70f7e10f488e83c706220c4c14c929d08b204ac11e445f85da0a3400a815705060f3c4a686870d0a1a2432289950b860b449b183d7040e082422f85390916119c244448b89e6106e20d84f6891314646158acb081712245b343cf8c020c6613b829a8507055c1468283063202344a881f104ce15e4312431988ce0a3400a83190c8a265414182ed05a21efc954857a8633119c23782ed02ae0a3479c985d0c020c641a082d105e60f3c0959129015a3ce4217846b26a24ab4a2493a72fea49021e7c157051a3ce4c2e808501160bb4141860106320d0414d82670af208f407043198c020a6c13d859125864472141c15705da0a342e1990d26c656a41eb86b71e723ae410496fb0682484c14798de82af119c0ab8015051a191418c82ed0b860b4420586ab132a1ffc1e7851727324d4464e8bc90bda0a0c21a845508d6022457a88a52fea04a44bc43cf802a0a342e1815708161aac3ff990d05da0b44248833d09160f3c5e4892f25010f3e0ab8015051a170c20586ab0ffe124419e848b0c8a2654550831900c264342f68283086a11bc23584f9079d124600a8645051a102c4ca8157099e0a0424844cf85da0d0400a828d0c8a0c6420589950ba2170c0ab86ab0ffe1b7c1688b87099e126c5f7449180c20bb42ef8341002a0a3432283190b86055c20586ab0ffe2654c8685ed050610d4452846f08d613e419883cfa4f60f3a205c157051a0bb42e182d10d6e3ce475c8687068224242058491025e4a02248c157051a170c79c8eb9002a191418c8061092249fc13f92fb0a324d5a248c28d0b860bb40ab86b71e723ae41a0840b0d0e2424af183c7002a1914168890714ce419c0648c892561102e9b195a907ae2b0c909820917bd055e00a828d0c8a0c64233815686330c64355896886333ce49d8415785da191414682d1002a0c64355990d132a102c19e815731d64f7497d82110412054430b937305e611ac60b903b0ebe48aa0abd3e10c5a055c28b939926e611ac920440b85da0c6400a828d0c8a2654316840b05da5b8c1689171321a419c064925c88170d04168990d27c2055c28b9399093626c20abccc909f2062ccaf815686330bb414685c30d320b4431686b72bc63ae4342934d06820c648b893e1120e3bf4bf5812f2e661e9c8338ca1317e0ecc6798cf919ae33c4c3686c109fa244a18cd3632b520f5cba382072e1a11bc7c042ed88ce0a3420586ab002a19142e18995321a0cfc130825b05e20cec17685ef09220f1c3a887ff09160a0c18c95450ca6145c64e465380c24cac27c846b079d192e8cf9099098646a21e7cb1b079d17be22a86528923096c205828d0d5600543228969132a0cfc2488517031e657cadd8419099d1246178828d067e096c205990d22da005432289950ba21aac4b486df06760bb4030849126a20094235839b24ce07ac22d449184b60184205990d002a191414689950ba21aac4b486df0c5a13e4664918d23323a74803440b88ce096c1468f392762170caf186b7067e0984178833b05da17bc248840b15da4aec4ed8acd086a590cca8440ba0d200549a6828922da192c2059067234e467c8d5918b227e175c4ee464b920e1612248c5ef051a096c19f82f10c5a4d8c962846b092117be21785ef05da0a342e186b720d2096c79c95e3067e0bc419d864b078e11ac3df81eb0d1e19448338a772351) (ReplayFast.packedGroup 6 0x124405884691cae13cc1a144919d4e11a4248853f0162395c2bc83c3078a0f1c7798efb1dc20e0477b834f1aea36e46db8ed7170912462348f0309e612422f0c53b271513ce19f8ef70bc213cc097833d0e3b15e41e183c507823bcc77d834f302e335a2f0c5e109e615e41e283c11dee01847518f271c6a4ecc7b445e18bc23c6c27983c5067a15e4218807f1dee3bcc71a834f02de2f022f0c4f3078a0cf41e183c707821c0cc7996151dee3b847798efb0b370e0483644f389e615e41338dbe89e71c74304871d09e6571480f44f3802a086c3cf878d042a1e6c716859b09e61784c5c95bf2fba25044704e2d98563c6a38ed6dd0af10b3eb0782ce86431c74190950a92df00544b74e238b4e4db26eccdd9098612f48ee4dd9a14212d485144a7894e658a6d1c5171b4308dc0c682110619367611b801527de4ea406187149aff08dc28b812f031a4fbc6b3c0151efd34e6025834a9a0b01d405880e899930a7400f4cab94724da24d6c65713592bdeae88af689b313ec242854109b24f6a55dd4d512112a8e0ab8a418d622a8c55d46058c0a2aea382ca410e0932a690c84ee9913082c10c818c98bf070407a489dabfe58d4b1b95c9113a587a62ec1831d79316e2d6805d139505d6123826304c20ad40ba90c28fcf025496687e711ce58b405d83ad1f153166216801e98af1c641d68fda906349bc1c0883110d60eda62ac097255e5314a564c5389f25de46154c5185220bf2627d429268d313667194b319cd312eca39128986b096c0304c238ffe5d8a5d4c30f05e9181600a87b90bfe181485a4b3b81d625dc3474ad1805609e419b43e787ce0f524cbc787132d2a8e00a8aa294e7055c17e48d1842a23423abc75d0eae1ac43cc860a948300544998aa494232844064988b067e2d9a508c64d139f032417e49c58e5a1da22e3c25b120d133e94484cf0b8d26ee19f82fc93730a6c03049b78bf21d8a01cc0392bd259ea002c00513ad235601c80331fcd22ae27a84f10f0e1e3c29d89ce904b0a8400f44c983d62b4407a44a7894e12f426444a7a226129c84047dd817e1c7a393c19d282115a602e85ab0e910afe13a8277057e168a1c1ca11003d0c160f0856681eb31643938ba9167608cc07a84f90a0e13ec62e8c5510ba0fe462980d5060a317c4aa97730cae316a182c6cf316903d607a8c5a83a7099c18240f5986a074c07a8c5d0e4e2ea459d82332d52231447988bf137215a46289303138a0dcc62688ab029a0e0c26b98510cda312c34c862d2b0257443c386d921690e0e6278c5106e631341dc932d0f66157c59d85f10dca26846258659268e0e0c469456983a61c9ca4e8ba883a715a46268c5f0e4e2ea459d82332d52232c43c88bf265a1ecc2af81d318aa1b6cb0d882504ce30d43ee95750efa34120e9c0f518ba1afc61a8569189a317c07a8c5d167608ccb5488c111da22fc3d9855f12aa1f7462881d3189e22ae59d89bb136e1fbc567827318951f762cc95290fba313a2b4cc5f01ea317459d82332d52230c47f85688fbb3224adb45698e4e2ea435189e12b52314207ac72717522cec11996a9119621e445f88b71136230c45680f5189a1f74628856918be1a9462788ab18aa21741fc8ec518a522ae59d899b07d6120c62b946b086e508c62945698e4e2ea459d82332d52232c43c88bf116e03d462688c3115a1ee43588a0518aa0fac62b872b0ad11f763938ea1175103d63938ba90da203d4750882481eb1c9c5d493dd01ea1f74396872b189e315cbf08541123a64fc62a482598a21c9c5d48b3b18be1a947a88c4e8e4f03d461a882518ba1c9c36888d52a2222aa46ac50918b11c9e62c872702b623546288ee712aa248246ac825321a3172455cc59045e316c59d96a9118a23cc96388bf265a232c412872718be1ea44dd89b71896196465498fe904b316461a8825276e3132412cc59186a316c59d9669119621e452c8c51118a4b1c45f932d0a1a08bc1a69529189622ac32c93470faa034cc7f80792c22209407548b99bee29ca393cc5902b603d44dc85092e0231442b688cb10f230d462d930314b23b9c62e87270fb922ae95e8c4a8e4f1c9c394894518451f9653e870d80c2007a07acc590e1a314c59d80d5046632ac07a80ea83f71afc38b84852b2622ac45688b911aa07eca00470d98ba316c5208c5d0f121e5c3f285170e19290652087e58fca2ea2520cb3b0a2e17c4328879718b2595cc5a89548fcb316452087e518b932a665495b89483316462d850d167661544628c53258e565c07ac507046632ac9ba802f01aa1ebc2af8651137626dcb6a9549117e025c996889b09020fe402e8cc9175228b462880bb0fc64b4c3e0813914820dd407a95a2948330d43288c4d148254a4682c7d518953326b6a88c3115a025c0178797137626dcba88c550d7e02eccc587e29957035432887970fda4b1c44d88c509025b54b3483f90a022ea4ba88c548fcb316c28486df167608bc3d9865130aa5f0445f88c511364b1c47986710b4e314cb4295491d8a565c03c80972bfe1f9405d4ca98b4e08bc2af83bf01a61f549a3897701da016c2eb8613005e02542fd88d925a61f0404c95510282203264aca7d003d322632c8c4a990332043d996c4990334443d68d12982f0f041e28906954724cc5514c0f8c260ac2600ce0b2e25)) (q (ReplayFast.packedGroup 6 0x3c0a14bcefb05d2124477b829705e60ce472795670e390bce2bc826705320bf43268dd2852f0ba477b82d11e064a8c19c82970e390ba617982e91dee39fc10d820d1c6a05940c485791c6a016c77d8f0307860f0422d864d095e3cb2174ce7f05a20bcc1748ea685e7032446842e99df60ba44268e5f22763972174cef71cfe0f1c1e1960b1e1e3c0c1748e5d1d4616e401c42e9878e0f0cb058f0f078a0f04727913b052e3cb472f8ca11dba1c0c798409b81361d0c1798f271e5a055c77d8e7f1dee086c3ca83c3041a0f141e08f071c6a06240b295df0e825ebc1e5861705d234cc07a86b10bb90ba62bc83011e5a3bec1e1820d042a0b641748e5f32822eba30bc3c3078e2f541d18bea85e71d0c151820d042a397430b80b103c60bcc741474385463c0c3a1861725451d0e04d8339092215e41e183c51df6397c7798f2d05b20e0477b834f02ae34aa04dc2a30c5a026c2488eeb1ed20cfc19c8efb1e621d0c7794f69813612447818f691d45026e31682a3041a085404d82f51cba5f540588f2183c63a0e07a884d9d0639fa04dce7f1dee026c77995e106760c8e78a84b31e61026e151862d1df63b34781857907860f141c0834f01ee34ac19184c305f2213479092cd08c2026c7874f978a365a1a7c8c081010e00aa7b6ce651d453da64f98e5e936315e41e183c513613d2e07b81249e27178c8624ee989c258aa773c7b51f91071e37495fe838b071485e903f038e434a771c2a305f13b761728611012e236ca6298e081370b6c1c0809b181d071676e81c5038241ea76ed0710386491276dc2e522f53af605980770019134ebf9847309a53ad621697f28ad71ecc2b54ea79e0612f478d4e9fa51e3c0a74ad29520c93a0e0e08efa8e871d0c2d786131f16238c96f88490cf23f1a73bc1ab0add398e84c82db211d1e4e92c879299570ed4b8c4c238cb20c2a5e0c6090a2e64ac19e870a94f7401c8c6918f233229ec7b24aeb993a0c6a56ed39715b918163588604919323245e048e1802a32aa1f2c3e511c107462d981d0955b092c61146dd8dba4bba393c5490e4d05b6104816c8d1f2baca2d45e58a9a2ab21c9c5e50d1d043e087839289130f8c2444e598092032c506c1db09222832718c235262126964d2835e9c5b00649734e15a63247f26e9c3c1256536fec57904092af1ea44ab4db9802a4d225d8c4911761337e00a90b482db08640b64c5d8496430a5d6c5c317591f362ab80c90f99300682295f720d52f063688916970b15447cf8c572f32230431682a31006667c17b4ab784b65b8a556c22f0a12036a53bc3bd0f4a1b043c149d18c0e2742526c24b2b3e582c7b64413853e007a207c3f50826103c495454b846651ec59d40e78f6a039a0e8c09725fa074430882e30072152ca214a439d564dacaf94a3d8dde05bc9b649df82de272a3e2c05d0f8a57224a0ce7f09623c52447c1eb01e913de344810c84cb1bd427b41b9892201240dc82651f56223c62e813491c30914b1148ab87ae5b5c1ec488f88d20cfc236920084cb09940f0833f08d248023cfc02b01f21bd476e88aa84cb10b413244db9ba6136c53b45d1957e2dca132c46904c90d4e0aa836684cb06e424881d503b6012400a812b017e00ac50a879f0ba20cfc19c81e1025e15bc9b1829f04ca16249cb876b156e0d4c2fc84570a764e2c26743538a32586c48383528f3f075409581db002a124405f874e8e83277c7c845d1802a06e40ed849103aa04ac19c80490ba2196e05f802a8ba32854b9f98e7129106e612d81b88b3746a48c1838122c112862cd84a1236d13ce89f900900b613ca2cdc4a9096a47522cac88f148513ce80491ad233e12be2d88748895711cc8d4435983c21daa0dcc01504c60ce40dc82eb05e2012422b80c109e50c5e9d798f324fd0b9e970915d159d06e619c81b9067e0bac17880b1062e4d8cc8697010cb6014c1a9835905ce48bc2a884af0956345c5ad8ed719a112be5df8bcf1dae2c7a255c3751cee330c76b8cdc86b32f4c67083751a350d4e8c5919d2336624c3a18cec862f032419c81b9067e0bac17882d106a61dac23984612fba0c5c1ac82f1067e0bac0dc833901920d4c520890686b34634257919286a701241a98c13231604d4082904f20cd0d4e168835908e61184bee831709561d0c1a9435985a201246fc84cf08ba0c5c25587430e8106e619c88e1002a01240dc85c102520d6430580c10b2a10b43ac43598372105c00a88e103720bac19f85c10a2e0bc48168c01153e217422b862b126225a434b846d24d906e619f8aad067e02c417882eb2b52250400a826303720dfc9e087cb137a1a442e883590b3646248b391ef23b6184c50197268b37166c255d1d9095e12ac8de847323cd166e3a18efc86b345e48ce91552336464c2d78a3c837312443cf812f11c2060c00a817d13523854131812901620bc4175833f2b5225040dc8359233a624c8aa919b0b5e1d0c5269067232211843b541b990f64eec736844903710d6619f82f10b360d64236876a8b370cfc175859b0dd241b48c4838122cd166e8c2859b22c525068c591ab235e1ba468b8cf916b656cc680479f91c20bac19f8469241a40b41cc95a9025e10d495d93bb0f3e33e46759893074a3282470c0c1002a020c7bc479fa2f6462c89f834f19bd13ce56b90b28923) (q (ReplayFast.packedGroup 6 0x284230821d05d60e347bc851d00e60acc04180572b520b440ad9067072a0c4c2399243221a408c2d689ca80e71474230824b014210247bc8f55071a087417596150106012419e98bf1ef21c5479c82d10aba102c30b828924560fcc35b8731040e084c20780728c2f3d5473685c924551476230824b014210247bc8f55067a0874040975b03e262e413a96150e6210b48164409843a0bac20496eb00fe092c3f986ab1289102603f824b0a3a0284230824b1ef2188c10e82eb0dbe0e34ad482d10496185c83382bb132a11b41898409224d185e30b847322e5188e23080830142092c7bc4617862646a2230c6230c2e0874175846106811bee8d484c3233d118602180a10c46092c345808300561bcc19884608de701fc1258a0888c30284021824b010600ac08986230a2e0e3403a95a901624d440318a7f081611844048af91dfe321a230c6f300c7157423080628de729fc20591a88c470e3410e82eb1eaa323c2e485bd0c46023410e838d05d6323c2e482eb08da0c4c4f2462385d6323cad482d1031e5a5418983952c2a48ac2ae84610a2662f21cac31305d60b44159906708da40a21c6c0c9043b0284aa6821d071a44ec64780a1071a554c89d804d0b7a0a840c78fab0a260c4cb15846d30610e3610e8f551d4a0284062838d2c820cc435b85cb0681087603f80a104961acc10e82371efe35fc0978663031a3cf4166421d843a0284a90913b2aa6063c38086fd00fe0e543118f2a872b01fc35986ab0142092c16587ff072a0d0230cc31f0d32045c1a2445f8aa208a47cf93293239095ec3a8bc8830b01fc0c2421d9d42145cb2193dd065a64a430c82570bc608743798f0700ca053400a8c9d0696382c098818108be48b2379c07f002a1acc4ca80890fe636e212bc6d11ea205349ee834d02b61b7c01485170e160cec19e93050bd6462c8d5909921be0df401e82568bd731fc2f546198c32480a354c07f046e26a41c0461997824f7230bc517031d17ae07a8f6f14cd0b9e175826104c6091c19582e6850b17ac14245ff84465a9a2eed6b113c20c7c34c83448af31ab435a85a2892318244f6445f80fe029464b445b80fe08dc549442980fe063c0438c96842f154410b43e3956e5db47bc43cb84b60c021e3c90f07da223a1e2c75d078a0f1c805901309863fc21e3c75d20260f147f884b9084240421e2d0090eb6405419f8ff705c20f14afb900a878b1ce43ad9015067e3fdc2d9900905c225ac40c88e725d2114480643c3837225321e0c51309350e0611b893a800721a443592df1036094c128857700060ac219bc07f0b761bfc37d85ff0c321aa46ef4325abfa4bd49e8432385264eba180c0150da22b3ca0a960304f61acc3558b0c852f02040c4421b877e488210ac2b30732084c55d420d8102021c51c4201852638da0f3c0d312ed039e1f180970f91026e100845f183501fe77b809b01ce3c9c18081e700fe083473f407f8136039c793842b1c6a0c0410a8f310af20f1421383391e3601fc77986eb02de0d3c603420d8136039c79382151e62083437584271e3508360738f270602045c14b83c10436026c215820d0312096c71a816507864e8477d4301842a039c793809b0f1a1e6c2138708842b039c793809b07860f0410a87031e360c042158e3500fe05bc5e286b123ee3bea180c0e71e4e182410ac0e71e4e026c2bc83c3078a0f0410a842b0676109c71a807f1de63c6c0b78cb7069e2ffc5fe825b17ae0e8c77d42978136086c106842b0312305a10ac09b03cf15e4133842708560a6403f8c1681cf026c2bc826704360f0c1068215078217c40738ef303ce0a5c19d829b1df6579483386b1182e0624214818c852f17c40738ef303ce39fcaf0832283cf15e413383c50782124419c833d05362f1c3838a733021039e2f8809b01ce10845cf40e783ce039c2bc831f0be2099c19f829b182e04bc38e41e7852e15e2073c579069e39fc07381e6852f0c9479841e79cfe0f2c2bc40e78be2026c10d878d041a0f143cd84292b823c6c0c686ef02d2301a04dc5790786083410a83c507823c0c77b83371cae397c72e8ef309220a5c1a78e7f1dc2026c2638f311df60e046da825b1a563b341d783b118ea36f43b081e68137026c03a83371cbe0a5c77085791dee395c779834f078a0f1c1e089b119ae330c5a683810602039c66e409b866e397c2488e7f0af23bdc72b8ef3069e026c1e5c5f104ce086c10683c5053e38d40c48e84866f0cdc2ee8f31067e3bdc19b85dd1e620cec22d80b1041a08540f183cb04b61c722eec3371e063bdc04d8579064a3bccaf083391281116e19b8ef7013615e42ee8f3108b60c9419c8ef28bbb0cdc0588ef70af20f0c1068215078a0f0419d833f1de6078c77d884d069e31dc1d18c7488b73a7c73f43cb8162083410a8f20866f3c0c01d80b101363a8c5e39681103a220ca0942f38d821bca174c1bb2a0d0a5e058991a8137026c781857907860f141e38f271df63b84b058f0f052e5244aee82c9058e3cb472f859700420cdc77982e9069e3bda174c2e507860f141e08d2b1a5a0e941d38c54852f0f1c1e1960b1e1e3bec781857905a20ba42488e5f0076025c14b81bb01761f8c3f587e91092221c475881d05e60ce47278ef31dee3cb41a78611310e236cc46851b1e6256fc78a42f39eda) (ReplayFast.packedGroup 6 0x38440fe8533287e11e429d8de50c5a170c7af873303ea3264956861a83eb07d43ba91768a67157c2b298a10406155c64c85330ca507f62af856504061a2434c877b03fa07d43ba81ad2d3a32644fc8de486df080c278868926e66284107811703860fbc2b2855f0e5611fc2aa821108f20cf42e1875b0c82061400a93350b460dbc2bd987d0a72371a278c20f314251ac101855f0f1e58fc29a8537194e1e14103833f07b62024278478fb142083ca358557116a194ec5085550a7e045c10186990ef615940fe81f50eea157c32981cd100e24543a68e108ca762842ab855508d6080c2af878f1bd60cfc1da82fd0ca51e3ec5085570abe15542358203075226ec329425991460962299c33d317d13c60e18e611ea63aa44a69894841f083c2af85650ac238242258ae71c0e101c7bc85650abe083c703840509e2371c2b08e0908922b9c08b8203183226543c7420f8abe15942788dc70ac23824229844908962b9c703811703860fbc1018539041e1a240848533131e30643c786cf12d21dc40228434931f550499a85bd086a06041cb478f8abe159470782030d3207d43ba898f177114e610186990aca07d43ba855f09f2144c2888c191772383a278ce0713624bea277d71b2b05083e10186990ac207d43ba855f09de634427899950f1e084429c8e1f041e309a4fcc3ad2dc126c619e82028d3f113cb9185251e11070e730869f038626c42b285610abe38244dac55703d526c674385650abe32640e08f4e83871a7c23281c28e9f1d3cc688f54838707ac0e1477fa5e257b20e1ce6108ca1dfc45a81c31e4522d62b2855f19311dfe3bf84511d1e6254448888913321034745477f8efe1094717477f88ca109472684b90842392a34fce610d3e103420a841913aa3ddc71d82030ac6157c19f8f451d5a1bbc0b79609116a143a34fc2030d3e3d9c2338f9d08a2108c2128f8f1f363904c4a8899103e26d419f8eb28dcf26642188e3a8d3f3c142288423084a16bc4458893312a3c422d7d5f113323942249c33f0405096634181010925080e12c82030b5e3ccc23284211ce612dc737425988d2080e2d782031e661a7c373877f1cce3e1c7be84c51d0e06e475689b1102a09647a749b1910e115c4d4d8971ed51dfe373869f0b5e080c79984c10efe26a47ea8e7303723b0c4d888150f8626644f2c4151f2926c612c8f5a8dcf1b9c71d869f1efa3ccc25b842f1eed1b9e34f8f33098226a42178e4c888f028c05084468d3f16bc2368e608b5f26c42d784211e0916be4d882031e6616bc7e78f87081a108c7ce8fdd2be216a4373869e8b5f26c42b285630b5e27547828423084a3e6c728805d07fe222c449963108a23eb24eac40d082e3e0a2d7c9b10b5e272e2068f048b5f3ccc4d88f1d0b5e3d9c79984b708ca3e522d7cf1d0dce16bc34f95f0936b0b8c7e149b1936226d479985b5314a080c4e58faf0982114c7ea49cb8b6a629401d934110fa1f0caf88f8f08a613047ca49b1936a00ec10189b1085a10bc7cd8fdd1ca24d04985899893633ccc2da98a5136126d679985b5314a105479989b1897626a42298fa484073ccc23389b10b6a18b422a846b040662942608fa8936311bc2b285631cce26c421884171c763d9c02e83ff1116224c22a98951ed5111e77284471ed526c64d88f771e663e0c37385650abe1c2c70749b19e66158c2168415085e3e0c7b38e3b0b522c447a249a9897662a23bfc4c1098e3a5a101c77f0aca07d410187750abe2e749ce8e0c933315942b1988e92df15942b08611087e2536443887d1f7d250638c8dda91d72664014460b8b7a1c0c30548db884651f2468c5171929223e12d82f488b708c4c0d412d802a04b40bd845a90d70054043808108b5078e09798c902964d2c11b896f03c521a6b2189bd0c723d42430c0a701dd0e1613f83848c4f189c292484d8d6a1ab442d482b8c6e503a405cc23265e3b9a3fdc6f92ea2357a3f9c5b31f711f2669987a1985a2e2a12bc27704ad1e7e4158f8a8f3703d4113822516c91e66b0480332c511e5685486e921491e4e307950082171a643b5407f80fe042a27bc07f09ed1e3603f879e814f01fc053430580fe0c12052c07f01491d5e03f87568e9f01fc654474380fe1e4a398c07f170d043603f810c8e3b01fc3fd457b80fe15ea070c07f01c10c9e03f832683b301fc0ec416d80fe05b2383c07f1b811bfe03f87f2889f01fc227462180fe1882379c07f1be1188e03f8f468c2f01fc56345ad80fe285207cc07f01f1159e03f89d48a4b01fc292451d80fe26d2230c07f135110f603f880a881f01fc430440980fe1e821f9c07f0f310e5e03f874e872b01fc9aa438d80fe10f210fc07f043d0afe03f81d51f1a076c07c421d843a0afc15042cb8356631215fc07f043a0a9419d80a1057e0a7cc8697e50496189c29282cb15da0b04234833f00e600943a09099234e12f48cf42cb843a0a94b9d424b84960b2c13b8994857f087415280a104963ce47aa8ea505960a8412f825d13f20e5c15f829e843b11a410e860931721a1434385bd2bc63ae47aa821d00e6092c1c682d105d6323c02480c92f12484c081810500c614e4205842d100a30ac565438d80fe3a94b869641040e084c2b3913b191d0a2635586f2843b01fc810821c80e7102428e8073043b1fd4c5c40738496)))) (q (q (ReplayFast.packedGroup 6 0x7ee00081fa8a53000439d450f80024eb2278c0010b0113ae000991489270004b3b438780020e1a223c0012b6d11060009518887f0004407420580020812219c0010fa5103e000880c881300043c143498002246215fc00111ad080e00088d28147156c00a94c7057e0d2476c82031422156ca63974b2ad25444ae580290d6a0054cc289270e5218ac05180c5122d0e8e85384c323cd0d2601486b106924d1450883fd1a660e8c20482bf0ab6531c220840e8837425c8c684c3232d103e6998015081e076c0ea812b017e3e341cb85ad0531103e37c9985068237fc7f1841b0a310e8e1a4840900521cb416593e08693102415f855b00520e8c396956506620b2c19e81c30692115c2ac43a3857e156ca639569142200a41d195112b965f5419f833b330a0daa1d1c40900521ac42ad934507fa0e4c508840f074646a48c5919f15ca12d4bde43a38d320e8c219843f1e4a11068c69197067e130c84b443f95ca10fc28493a0886710cca59843f2f424e8221fca2d2ee110ce6f48f7b1b6d103e20482bf00521ac42ad83fd14224d14b45840f04ce10cc77c8f2501420cfc54c8f62886702c457281f317165dfc3d9854b019a57346fa440f8d625a2c0588b19081e2b940f987b30a96035454a440f8d623c948ca913d04020a4428c841509a229ea204c469057f156ca6380290d620ff45089345139a07ac956890f067a0dac69983590d620afa1ffc3ff1cf643821ffc041007a426a1fec55b12190dbe0648b668053156c014876a86b3108c21282a083532a3c8594029835224342948015002e00a449991f2857f298c5a3883c850f29bc850425982b61d220fac1d5035627620f0c40900c106a60f0801503ea04bc11b8ad512c60d2cabe81a9008e270a0fac1f5002a6414475801683eb64140f081f5041f04bc5b341f58b76005c2fe855b0e4107860fa820f037207840958359025e0d0c9f291f3002d083e1a59397320907d600a81f50426082c0629675013a07847c6852900d224b20fac1f5009234e20fac01503ea24d43ee81d9043e1dac0ed8286840702fc7c641fd802a196a0fac01902aa07643b593970696032472c41c3a50e427cc1841b1803e182441241738baa450a07cc7af164208bc09e837501f259f45b9934527ee03d207cc375027a14341178b6501f206c43fe88ff02e613144f041b196ca1434461856c81f30dd409e850d27b62144461811710ae23fc2ee406b8b7a10f42d1400181f200040e1806b036200040358f9b03ea07f4bec8eb280d707f40358203082a3afa101cfdf139507f60fe857b1e0907f60e1806b03fa124c1ff8e9283fb14e400089e50002124c20a84c31d1507d60358f1d000210bc20a8e4081f3105c0fa406b80d612f407c41f580023c2a07cc001038606c42bd84191c762754219806b02ce158c2af88951166143c3778f4480d7070c035853300d6070c0fa80f903b607f4ba38181037210342238ead1c762264019881f038611bcbef8f8683fb070c1038049002a14e40fe802b02120dbc22e820e83fb07d420681f504060dbc344840726e503e603581f503860afc00a825903fa075407c884083fb01ac15f80150386012427c82590e2a06e40fa820317620b4429c83fd1d5a0dbc22b843308de1a249b995bf02123dac4438f870f1a238c2d981fd25d10ff627c966e86df0dbc10142598386080c04e80a3013e103c19e961d07fa11cc2238f7104b23cda1fec5650ac2158c29b8e04857f070c15f80bf2e8d0afe0fa82bf081a080c0e180491bf20dbe7b8833d1e6e096421942bf83ea070c00a82be841f14dcc5041f58002070c0d8c4691ecd01ae10781f50386080cadf804900d60cf40d8820703b637e411d98bf038606e42af853908ae11bca0e88091ea63d844b78ea880d7070c00a81090092000404e802b00d612d42368f948363070c101868926e60054adf804909f200041fe81d5036214c46fc932500ce0dba1fec1c304061a249b98001043e103c27597dd06df12d47ca41f5838611b40fa420f8386128c25a846d1f7500060008f292be20ff410781c308da115c1b743ff898613c21fec0010af63e0c2d795f0800315ec00084331122222429a40018386115c236820f00020dbe1fe836f1f490ff644588930aca1584c4e8577087d0dbe25a8fa88003070c22b85650ac2158c4cc83ff07fa001c000857507e221f4443844108623912107c57b041e0dbc71d89990b5f222c4498433838611bc22b89a91f0d0dbe107857b038611bc22b8f871ed6625c44888892be210cc7c1420f86de222c3e1889310fa16bc7df820f0ca6625c30d465384063a6c19f8ec88c373efc101861b1d6e0cfc747461b88ae070a2d7c5650ac2654c2bb85b1087e083c0e184571f5d15ee23481c28a7311b40e14535abe21b9c7c1453388d23a1a278c46d1f950dbe217842d0b5d083e23781c283eb12f425a8e96838715842af85651c1207d4740820f06de11ac22981c307de39847e084b10b623e82107c36f0aaa11ac229820f03ea070c73085650abe22d45ce80b72bee13c429981c1097a3d62299c1f5038639847478e9b0b626292278c55f0aca381c10185130a223064af181210b9639e21b7c5650abe083c64c81f507d9083e2b0855f0aca38244da81f586de080c278868926e66284107811703860fbc2b2855f15ce) (q (ReplayFast.packedGroup 6 0xff42f3480d9f4e0ecca6c82a68ef30ed411485510c6e20ac3bc8fda901306ac195891e8f6302c4ab3453d8b1e188429e404d814201323aed1f92329128625091d723ba128c8dc472188de5dea136c0d304d91bce3f793e684db63fcc2a85f1117e4cb4136829c8d4f0a8c35346bba57250e471246afa336401c8c691910c22585a1fec049009e29ca1cdc3fd19c50a36357828c80cf0aec1cd402b8d9e144400a877100ce00aa34dcef5242629fa315c62b1f7a3fe40179048814f029c7bc464f8e0662e22e6d63b1141045608a88cc8b6f119421a415f8aa2057a2c5c7b10f5a353226ac7ab31823d22262cc35010606040bd80a51ef1127e0ab86f30c9d11ce05282fa88e31c043ae95e2887f108c3854411831e005426a8043150d0d1e37796a2866f10fc4218308860b0ddc559427f8106022451c41f79c620fa4648415f83ee057c72141a792422f6a0bac27f02e90526023994e822b1aec389869b0f4a080ca4f4103820604540a481a7022642c42398afa834f006c24f8103068d0456081801b093e052446d8347022642c42388afa8207006c24f85bd02061aac3568c8e8207040c00d9873093e182446d81853171040e00d98730bc60a3c2c58103061e0874001884d1f55040e00d858b093e040c1828fab0006069c08a98b90e0606c2182c01b30e60c1424f82f4860b09240ab8fab066e000c784417d85260d1a0a4d0970a7e13142138afe8207108c216925b00da0524081817d08221734182842d003e0b4402793e0860b10b4124810300da00ac0a4817d0b9a513400f82b5060a16ec2e09966860b51342e6801f04920c12208c5cd289a09242df842700a2007c182c02b056a1c820bec293029243740be84271d1105f62119195043208248c684b5232e0c14235947c8293178c0ad969305260a540a4880902fa401c86e9195233a00cc2db930d103a1f7c25d918d0822587c8c748098bc65a4c14a8e5a8293178cb4982951cb605f4211814f029258ac8ca9193094646323ffc42b084e007a37bc0270ed91b363d886f710a61b323eec45108691f4e0208fee807b00fc01e95d48f1f4b74c43478d8a2e29f23c5c49b2c3637fa3c1cef126f11deeb4f8d268eeb1ec43d58e2a878f0bf41e3475b82225bca39dc839218d1cce046902c864b4f4427483248e632a74a50457b95c20c6a2bbc57b0aed14de93685368e532f24b0a4721b0e651348f88db92b425c4a2bed2d3109215f4aa846fb8086011c17e46e78f0a3bd2342c51526dd0e061d9883e825b04b41c040398b660b8c01c465b908e0d22329d6332c6d18ae01d803500823f92162c5eb03665c342d182c52955187e6ac8bdd06ee351230ec5cb0c45186eab3825b328e030c48b45af846208ac5ed4581a3de1ba48f5457baee20ddc7b94577981637822bac42f054115b65e9837719f5159609f96bc8ac709e41a941d783ae3bbcaf345619bee4d422afc50130a9156618f98be8a7308ec7f48dc88a6b3c1c00f44c5897213149114533988a30fc59c8c430466668a264c15705f50ff65e1837119a90fce6b497bd1a990f165c496d4876f634434496b88747376484d84b9236d0e5e12d84c8871b10ac0c7431d8182421218cc3df07c2493207ccb7116c203e45b6428b80663fd202ac0c300a9086e7d59706813b0b445318c832f1d01ae435977680534b24c2a402785fe0c743ff4003800611bc03540038006027403080290d62009c508934504360cf400f84f90a324bec4838f251bc5086e0018a11013a018400f84f9004e0d042ad94c7171e01ac01486b1268a1ce41458f252faa0374483909304360cac1e28165178a28c45e1428b80c2603c803919b232e437484b8031098657e48c6845d2321095e261901283ab037437d81d5041f43ac26190e083ab0b841d191bc81bb41f485382e12131028e37c8de2813b01ac01486ad004e04bc1a0809d0ab604bc11b94c7330a2a64a9b938d08c201fc021885500ca0db204ec027025e0d0411b80290d6a1ab400180150ec2661454c9537271a01fc1458641175901ae10780290d62009c0018a11268a0184035876103d60cf400f84f90a324bec4838e991bc501ae001806100521ac40138a11268a1ce40dd890f301e2d9c19e9565121e415486e919b231645e4803802f10624bf48aa881d26ca1fa4af69190804f000c5088029067e48a45b340038052028c3b08003067e11bc0f5400381ba00a40518761000666142e186ad002a009c32092ec804f1d543ad8015050619041f988cf00d5000e12b802907fa009c50886b1013a0c6400a93450376076c0ea8049067a087c3ee8002813b037412b80290146170c3b080150426082c10c8a99013a190409592ed072e1c7206ec02901461d8400a838d01ba037c7c68a98871b095c18c80290146170c00a85350ed9095e00a802901461d842e181eb255a243412b833d004e28449a281bb0d6204cc0018e7106ce187413c878a80071ce4699989322aa462c86e8003076d0a0e14d82a100ca0a0a12bc02901461d8412b81ea804f00a405187610a6607ac0138257867a028c01485c30eaa1d6c50880152aca4d6c12b838d0a6b1ab43ff42578c3e170c3cb868504ae2bca299c46f01450c6601480a30b861d6c50880151f260bbc30f95650d162bcc39883188437271461940018002086a298c00114ed) (ReplayFast.packedGroup 6 0x5646ae84fb044635341f98237025e2dbc2a683a71a7e35fc9f78d6f016209fc1e28d3100ea512a111c1591aba051407a8d6909f62dbc7508d6f0d7e5b5446188bf115a22dc11185571aca089c2ad8d70844f121427d854d161d088e7508d6f1ad204bc0ac8d5d1fa265e469f81ad259635920a2c1451ae252740ac8d5d1ad213ec0dd8d4d07e60074c92414596de08940ad81591aba295c5298d691f3e230c46288ad258e089c6b7822303fe050c0a2897701da02d40599998844f3e7c46588791f4e3a846a6422382b235746b488011aca13ec35f86a309ba27d4241883f1a7d05666b4822301ea05645f182270a9e0db42488d4d124214546b7850722961dbc69f451582b22f8c28a98b48923089c0ac949d17c50db62a7822702b22f8c36d86cf1a6235bc13f949d1a9909fe1b98920844f35c42a68d71044603d413f8d6f0a0e089a13fc22302b22f8c29c8d4d0e8a539a113c15917c6144c89c88cb10f23e9c6a69327011a32f2111c15917c6063611b812f029e144c0c64159997a35a41138d6f2cd222fc9968a2d1a9a2dbc1178223268a35c413f852b1e5e34c435c877d02b20db49a98267092109fe6b482271ade59a445f932d06ea34c49a98d251aae642ca044227844e182465e42278d9e35a428489ed0f0a1ee43de8d711a9a0fcca5983a706e209fa111c0f50bfe35c41118d4d044e34c41b882171ad1089e2ff8d7101ea088c6a68fa710e223b4437886310ee201cb68822689231f5469242239ad203d42ff8d710aa2088c2f281211182200c9e68d3f01ea04842ff8d710446166469888af1ade32f43de84908bff03d42ff97011a9917fe6b4850913fa4f5c1b88d3f2da234c226cc3750bfd12666b78375027a2b349fb422781ea35c42a98d4d0f561d141138d3f0e324f347d986190e9909fe69896031a7d0406a9a899b020226920d9c0031ae100766a684990e8a0074b5a8d3106e20dcc5f18cbd1ade023435888d0803b00541088213036e06cc6b2889317c609fc81693950a2e3de46b7837309b232f469883f90039224e1bb83711ade65dc698476fada234c41b98d6f0a8f1ee43588a048a4f30bc66c8be4891b3e9c97c944488eb11d465d853f091a32cca7385550e61123623a85550919147e3ea95050611123665d8475091a56a45de448d81ea33047cf88c1100608a429f815b02424f3465885990e6e06dca7298bf155632bc198813d066a01d400f851108a63d0223acb490aba03d44f18cbb13ce14fc65e93e7119621e4235847519660f34c908cb10e5a1fbc5528cad3022603c7a8832b12361de223ac53f19721574a4e8cbb197a4f9c460880301ea06741148893039622fc45b889b118622b45de851f0e4e038c65a8547288e123423a85268a8f03d405980b5197a278c65a8a350a8e3b12393c33503fe256a28fc7270eee159223ac89304521dbc391851f0ae232c44619625114e1a64266949d08e9224e090949d1779197e2a8865f016e6472445cefd18720ecc66b48899d2a40e20d7d36f093606ba434d06d18990b9e17396e290a733d4046812f145e33d442980151efe01aa429c12f05aa49640358cf48d4f196442188f3268e1a9cbe3485186562adcbb68563009228e4c7b88549063241c8ca41e98726309455081e901a62cec96388c510ea5b547ba8d4a900b008452a407f8d1601fa349c693194d14de00a8537273229123bac2e518bd15f607b834f0af91a3668f8d29074e3482146c7b9051919164188f50863b191418e456589fe1592273c00f26790a5e0978da28297052c14b41c78b52071a033c73500cd0c963da87748517139c192404180820a2a191c5c10645043610c810c82db1a340b640e1a42603823e2cb471009151e1f087c4862f63bc18b41fb8a8e07ea420c24d15a11f9e16d87e6907f06dc49745298cd614a220ed8bb083920ae0108e2c8f970f2470a4779802a2bda3b9c7b9136d1b8e0a689da8db300543e54249802a267a093c249024d13de10c84f6821b082408646d586560d9a2d0c5a11a25197692b980c8b43168468b464d92fa3e7c0fc8973118116862d08d1b0dc6311c3268779197d19363718c470b42346c91d864d19d6345c5ad871903360eb4a168f35016218b477197988c9b285c50d86e30b4248ec168864d19a22d6c3798d168c9b168437194971055168636a8cf90ee620fc65f86e30db23c5c4e089210566311cc0a8907190216841088207032a1cb4484864d1082062408b83390cba4a62420ca1904fd1b663b9883f1a2e2d6c3718c471436285c66887ef0a9e4f9a36acb5b0ee620fc65f872d1a2e286c50b949719a21fbc9f3853f105d18e6ba598150db21b5431c483f8ee6345c3718c47107e14fc4e0943f086e34045ad80b72846502cacb483f9a2e1b8c623822916b602dc9f389611182231467c8803258e52740758bd103f2537a3b9c6e3188e153c6758d1716b64f9c46588792e0233e41d28772907b09fc81648318db221a21f3c7b7276a232c43c83e68dc7345c9b18cf90dc632fc0018d1b076218dc4d68d00870b05641c246e396b64d8c67c80031a361b8c668883112e11b8e9b18cf9046a345c0018d1b05a2286c50b86e3287265b43f7854d27cd20e60648a7290632864cb6821529320cc406f9279156120ae68d8cf9188e344ca128b5a87bb19641ee480f8696))) (q (ReplayFast.packedGroup 6 0x91c12d960b2e820b1c6458327003211c457a4187903e208c0c384b121cd061e1d582e7103e208c01f87f9024a03c40048f4b2c563ba4268818721ee126487a418787561fe401f812501e21044173881f10460024261884f022e140ccb081870aaa43aa0c3c29b00ca0934344810d1dd258ac141885d030e3e440438f5f0d52651c230890f01e90a0e14d868906f2440c1be87010a4a1acc013828286fb1a2479c882b22510de6b15834d2da20df41bc90eb0d123b7c5dd8baf16062ed2281d62b09a23ba4882849921f912960c380a51f210eae40f88230ff212f401f8f4b07de045c1d590e88823207c411803f0ff2049400484bd098e3d2c3f084a5082201f4819441180fa10447ff44a585ce207c411803f0ff20494078800909623d2c3f084a50a06145601f807d20023ff42d5962b1dd213441e88ffa8a071f843fc803f1e96130c092800905ce129407884b10b9601f419d9019203a58accb085110aaa578a252c4b1098e00fc8c484a500fa40c2252c03f09361344270807d206e40ac24cc5ab07a3175420187c310fa654a173c81f104600fc3fc812500123d2c3f08431085a00fc26384bd05ce0f4481984118676406a1e8c03f00f90eae95597f285cf01f47ff4215802a055c30086091e1219042bc4213825e08dc9d4841083a70d3c13892d106f906de109820b1912159a0afc215036e2f3c0af801d03a60b9c2d086a31a223d7499d8cf70b3233a2173cd1103a6057c00e8215036e2f3c5ac85e51eba230467b880330b6166462283ab05cd074e0af801d042a06dc5e78b5907a216840e9969130b6344462285e5076a4ca417341d387a216840e9815f003a08540db8bcf30b631146558d1083a7057c00e82150e7233dca7b81d287a3126466e41d3842a06dc5e78b5904560f4443b88c70bca34420afc1d3042a06dc688968f0a9a129467b95ad126e085468881b703a6057c6228bcf30b655cc67b40c3818602f479d41d382be311410a84a519ee0e9c674850310120cac66792ff05462d640698215036e2f3c68885e5117e4cb40e98ace8a0708542528cf7036e5a44688968f087112960af93631889126610a8b59036e2f3c11583752cfa34420afc215036e2f3c0af83b3075a33dc674859919ba5cf4214d90d0b41057e10a8553036e2f3c09081bb05a22d641158a13141e005484c92132e8e10a4688968f0bca5c6426e88c3118233a43fe88030b320a9cb6d97cf02be33740ca8199032e02d468681712e7a53ccb8698bf00ee3af42d08969151e0ce44a9888500a2443c7b29108885306dc5e7821519ee10a4674880d033a34344b39691231510a610a81b7179e33dc1f3c19b10190b9e2a980b72db5085610a8cf71a32000c62281b7179e3444b4793d727aa0f9c6748cbd0c725a4210ad7011a3106de0db8c451a220854686854116b208cc11b812f2b5233dc2148d190e2e12642d089230a0e2c0c4af86a3118633a4a7b88ff27de32f44f082e719b912660db8297188910a60db8428842b06dc62281ad0aae65e20dbcb591426283c11282151a0e06dc2d084fd093233a4688854f12462304401865f1a3252748a58cf68933085468381b70b4213f424c8d19094a344224ccd11293a33dc10a8d07036e168427e854f27aa32f432297eb163506de10a8d071a22153c27d85031d42648c67b8cdd27b6230c45683eb133634342418499036e4bac68c450399d208546838d1109f62d645098a0f09ba3464a4e8cf727aa2a8c65e44dd844a44e4994865e842b085468c8d1109ba141c2a385a089bb085468c949d19ee34442a78b59044a4f6c46588790a8e1374bf587ca89bb085468c8d11293a33dc9ea8cbd0c8a452c67442159a220854252d5a90933153c67b83b3273d085668887a90a9e2d641128a13141e141c2d0993f10ba33fc1fc80d51e1a1264a518661197a33a466796d1056628a410a44998aa21932214c0031889020600a81e3025e08dc0408c89275210a2248c7b5046202dc7e683af3076259443b97bd00ea07e440384f90392045c0c7448582ae020c0c0817b1ef211ce230847287e71b2c34b43c58cae1eccaa441858b7a1d5c0c2436d8f221e1430e427f894a2162111c223044f096c9624223885e088c8f18f07241a089c2128419237e472c2ea85f720a200ec0dc9064844f478c783920d0e1647bc03a8425237e089c13f8369a0ca0b948d7427f884a06e42368afc844f2dc46b58d5901aa12d44ad42239e0e47b20d9c70b0b41028ec0780a2830b1c0c79c860a82b34ca49e64145959e0cacb90827b254a1cd445c401d828a2f8c0ac8d5d1ad2140c00e86bf030a35c42f2899d0d4614ac4618d4d1a6222b42cc95930aca34fc2418d6513ea03d49f685570dcd06160d98d69003a1b7c0a28be302b2357400a899d0a3235343dd8223268a1cac07a84990ece1da470c8d310d5a06146e1833d06d1088e0a28be3003a05646ae899d1a9a1b7c28c81b31ad2140c6b292cb090a150469f92832fea28020d9c1591aba007435f814517c635a4281822f0a7e1554c0e8d65118622b42b2401d9ade64340ac8d5d028a2f8c6b48503002a353400e83f32966000c1b88d71197a34c41d386d11a7e59041809603159e097c39a827b0b4500766b480f50a9e35340ac8d5d028a2f8c281939f003a24820a2c14501ea06cc0a280f51ad2) (q (ReplayFast.packedGroup 6 0x6ca04fc09f01520bda281cd4b2cfa353a264c12f1b41127e38c826e866f0efc19b445d94726312166c33d0d6a0f420f8c27303e20534aba8ae10daa1e5c1669570887f2b3c13c83e3802a0f8a215c0b10d4d0d7e762941f016a18cc9b64319802a083418c9370832304bc3c1413ba8664dd2078d1e52372404c01a91c7153646e2057c25d122d02b66f98dcb06e23072053cb8d17360dc459b406f86e20d7a028c051046e01bc19e85c90302060c11d820708ca1b7c078833f081a108c22893510a6e0e742058359003e419c168902e80df01440c1843e80a3145c09d8517002a0144037845d015e1c2c0568083014d02b600a932512561f7405693d1067e132466440af80de014428b8503002a16fc2fe842b0eb24c94495844b089a14744988969132a2c1c384406f8846014428b80150e160cfc24f8995084a00540c8892b00de39ac05782bd1049127e28b870b00a20cfc00a995f0b92163c24f84251256651c41245038a060ce419e851714fa1c2c3ff850588d229ca281c517027710940c74139827204ec3e744f584b621343218ba889d311b4a1f44e381622b12270c19b04090afe36082be898f1e1c2718706894b586c24d954b26dd126694f89aa891f1924beb447798260e9c1cd44718bb60c5a231c3711b0111864f78e1d0a09116692386f8876f1b3c1db44438f6a162c6a743e18c2217541f085a7119a01741f088870f82123c91b9886883f0a842d044119bf2484c68743d186d639c4c7594c71ea90abe04a9503055d0eae1fe8a8e8747055c625437da846551c9f34379845a04f45a085dc86cf034c4ad431986621cb49d18f90848f587424d834284830904218842d031e091c18c84230372116218cc42d086209040c78247037204bc211952108de2874be54247885a10c4120818f0846091c00f833f042a48ca123c157086210b4120818f08460cfc91942418862091c120842d0c12007c0ab828905f1091e218842d048e090430480c9003d091e2118431085a0904304801f05a242fc21684310482182400f85fd0b7a43a41758add0676643436c9067234d090621691950482091c19190e8848f10b42118e8c848310b42188423082e16f42f8824106f220c410a837d236d09062188423082e090421685bd053263bcc7987f5003e0c5c55381570656086417a872905f9090621683190b7a091c19f833b062e0d9c12e871f012246dc8e291452022460401290a100be090401a80f733310df61bc883131be0cfc8e291e1228a4044012805f095d0de61ec878707ae082427a820704421e14b809363238a451475c91a70d320e748c0834f0b0631f444691d50d7e58748a7802518050bbe280977e836b1cac0da42e7977e63fc58f42df82ce425a169c0332ffe27aa163c231046a2db201ec03d21010a4606a854a84cb578c28c8f5504c90a360b28748850716ec3b585c13231093636892e484934c3c12a42239ca64d420e4c0e3039107660ab9916836f1824cb94187888221ba0c2d60d004d05b659c8b570aa22d720a5c7550519021e09782370296258c043893a825b0a8cb25412582ae1c12086c12f21b502260418089025903c628b86b115463252021c12f1881002e6ec83a32371002601f87f91e9612f40049181085e1042004c00b0086061c345803f0ff2049407880090962207c3f0810d0c9e0cec0b6410d8006061c0058117103e0614086833b036e0f045d341b79046421a0c2c18706761f8440f87f9096200fc092800901e204340c38043001606140b6c8230a29002e0c384b1097a207c005833b10464492005c043030e043401f87f9024a03c400584bd103e1fac0db833b02d906decb0851b097a045c19d81b7325a07647ff9123050611da0ecce6505a2007a0dbc3ef10462bba021c187021a00fc3fc812501e2002400584bd0986207c3f5811707de0cec12499610446010c5778e65036e48f417082d3252245d41778463287d06de83c82df2479010e19d804302db455c73294ad2095010eb15804302da01940478419106d05b6b15816d325a658428d833b0d160934411912321b244bc2eb81b705226264b0d898a836f134436784e92c42447c898878f080505b6021824d0b7a107c7a1829114521b5c0b681b7014242dc0ec95528523010caa089e88447092408682228493061c19d84b1097a207c411842f2249061e0c384c713a643c20c3c187022e0fbcbf94187822e0fbc99f8187021a00fc3fc81250016130c3f587e109365f842708249272e0a4417582c70b62146c263803f022e0fbc296916723a6628caf742c7822e5fea148c49b09a2131c1f78e37202e472c7688a7a8493131c148824923dd0a4623591e885071654c434187821a088c0c34249a35e419417294ac8447126c27184e12ea201820c3c11707de4cfa086c03f0ff204940788009098e3d2c40f811707de208c17384110756061c8c4933f098e045c24d84d109c20434221913707a24482086c49b09c61a5408697e1049a0a44023976b0f16097c12d8691049218a4252943f0a220fbc11190d51dbe0aa2111c0170445061e1d5841105ce00fc3fc812501e212c42618f4b030e0cec8bf9961067662fc141917b32c262fc8a982c70006096c07a82db23061d848c342c78d12172caf18685321a096c3a04283ac56138c2e5804705221a241248ee932c2) (ReplayFast.packedGroup 6 0x5bc3a485b921de12f419f90a68c83526c9c586d32ea10d4e216870c850b0984131828505ad023e1a9808e8c17603c00f85e189f2378a2eec75d0a79174606880ec8b77174455f8b63074e2d922d5c0d515b1032e0ef80ca82e7175c0b945879822214c64844e988ae13a22b4cfb10bb9159608b91950eba059c29e449581424adcae54405ac3a56fc6fc84950aae1014a9985aa8a7b46342129006859b0b343b541f78f4a1afc2b281f7122661b445486691515147e01780772ca513ae32c80d3077e08ccb5480f12efe3fb4c7f8029117e232c03b8079265a4d1c3ea8613012a04e404cc0990a3e25ea09cc4eb0866584409c88268a3f034c28f453380b60c8228fc19b032e147a190c613012a00bc03e99990fae1f6c96f88cd0fce0c8460744f78d621e32181c3f92a550abe2a893e7118223b440188bf10c6232c3d483bb331a3ecc0cd991d0e325e64059874d0cf20c0c38282af0865139e35887b92d190abe06882ae89cb1ac43dc87630b761dca263c7ef0ae106be9b981ae891f098c247449f875a127a237c0172acd0e1606f838488d7005c52044558a261c0a227c797098d0fa628b8988850716f4141401380261b9a1cbc5c92bc50b6600c84e6857f04bc6ce4225841213da0fdc33f072d07d616881f483ef1e940fd41f18b0e14f20efc12f0d4d052e1de82be805300a44bb404187d238c402081f681e34fc4c2a4083a08643b4870925f21c5005e0ab808301e24534233814b08d660e426793730a22144c00b414b8b861a7a078c14b01e2119c11280830c5a11bc216842f082a077c05b8ba1173a195cb8083e9172a0ebcc0641df8c5a41648308fe703be416a0a5c0f10c820894001808302ae18b45a28ca32e02324411887b5085a10bc64c80d50cae61643a9939d283623bc64282d9265a1aa49a38ca518da0ddc1b98a2118862ed40f88c7a81e3113cb80846b08ce000c04184f902ae10b4217841508aa052c64997bd2f4650fc64f80f08297020c217842d0006113cb808e310c8213e40ab862d3346487c6468b4302961634bde8c9b09ca28b41b98a210a662ecc0f88c78889f11bc1128083045211ac27c862d0a9e4f5482f80b72e022e5ccd18b92844b055c112808309f200745b6800301ea18b41148924844b000c0ab80f5003a020c27c862d044a056c2279855118a23cc233842f082a19b4235854f202646e42b491c6889f055c00e8083044a145c6b587ad0a26356c27c862d08ce11ac320864708de3554c2c88f1115a23fc22784cf09060f044cd860b1a5d113e0ab801d0106145c6b587ad0a26356c00180f509f21a64b80957f07da440419e860a844b18b40ab80830006007407a8225085a113c6aa86572e02352ca0d86a91fa5113e04184f902ae007400180f5044a18b4be0878133461ecc20a842f085a119c22781210a9e1c9c25080e30bc24bcc9e1816114f51786001815701ea06540ce8d5308aa11fa250d29903f22b62227c0f5044a13e45f099a317b9020e0ab846b08ce1784250920100160424adf844f067e19ec022813501061b64330467b803e085441245f9b1c6023419f88248bc3119c0ab846b00064534c1984a12402002c3ad844f0bf217820a5c647029619ea28ac6290a291c96ca383aa8e3f2cfc0c745ab8d9e16aa38ac3f50bbd1c26b8694f305ad0bceb3488c311fe215c28687af06ea04f4b5882f30c32568a2b3c7a50acd1a1e343873505ad1c1e2ab982c80a3063c02884348a8706e40ab82f8821b057c95c94e710ee21d43f8889f11e6150c086854d16b9150e2a68d02821b5ef427c94e70a7e01d432b959728461c94058802f0a86312408692608a87025c2a18ecb0efe621a09dc15f02762ce46218c3f187a0e3ca1b413b8e0e33ec5ae8d03027650ea383c70716a233bc67a80d50aa2256a383d43b070221dc67e8e2116ad1c161df80d3081d06a61fe88a5004206a2381c23b011a4c92187c30f10b501061188b44807b1f4c020803c802b005499c40af802a02ba22ec01508b9104600a8410890b005424246f5802a20f2111c0150445099600a8264829700540a54145802a0512373c01510091a4e00a86928af300542bc46db802a214229ec0150a791a6e00a869a898b00542624561802a158236cc01510c10b1600a82c48daf005493c461b802a186a365c0150e9d1aa600a88ea8d4f00548464063802a018a34bc0151f19083600a820c8d2b00544e84685802a21ea33fc0151ef119ee00a8ac885db00541764661802a2bd232fc01525d90c9e00a83268c9f005499a4495802a1252326c0152121192600a8b988c870054866461d802a2b5a305c0151cd917fe00a89948bf30054c5340ef802a03ba2fbc0151289177600a978c8bb7005449f45bf802a24d22ddc015126516ae00a87708b47005448b4595802a24422c7c0150e29162e00a86f485af00542d1424985ae09244eb45678d4642e2270c3bb09c1038602280e0836748340d94445812e57b40dd861110fa220444388e7088a3e5c957455b869e017c4ee424d849a3c4a1efc3df27925fc2054c18f0152469c25d833f235d02a60c7862d016217c415080a91376007a096c12d0611152e1d390988a8f0e7c1cc833b0bf114e633d867f040514de1f087e28a5b169c0178a42822b18bc08a4515a87e1a3c645953085ef05bc25740a99582))))) (q (q (q (ReplayFast.packedGroup 6 0x127623481d4809b075400b800305a201320eac01703aa243c04d8017093a0cfc3b5449d802e026c0ea82d11dd62c2c00b97010136000c39694c715720fb477696030551075604d800305a23eac10d84b70d5a0754c5581b5093a070a0eac00305a2086c04d801703a912de00182d1043660e404dc017000611b4b80855508d63bb404d849120ae469c62987a08923005c01f800305ca417462997db2d15026e232855500060b44236853f002e00fc2178415085a14644bc849103e62b945c5809b0f923b0433585aa892313444bc8a7b03e62b94154946917150136bea804d121d119e7d993cd063e5dd2230c56127450c86437886310ee1fc445d8fe106424c020c3c187287110ae2158fe08393201c0cd81c909c110769968863077b14cc61141398f6664ec46288f3258e22fc431932d119606742a28233077e1964069870518464d1c0f383672b72595c02c85d7012a02d42d3813906410e3e05889f301050c0e001838f06064d8c7014303883a000c1c78e291c56056c1b885a11bae0c0c2f8842d0862105c0128f43025604cc61598ff31fa36cc328827312910c0e001838f06e2375c2d0841d002e26846d98303322e35ca181ce291c5608ac0ad977f09f211840b78e1306063d0a1c7c41d002e000cc2d838f1c4e37f43da83711a2a374430481450da226846f5861b1b5a35b4c33932f2a710e3e20e8467071e000cc2d8cfb0006616c7008adb15be18244d08d9b0a1213aa1c7c00308ce616c6e283bd02b6304c20e8e0115b62b7c1c7822b002e00fc2849855118622fc46288ad11364b1c47984911aa218d43188df30cae4dd476289750baa2634a8a85391335119e284837102b610741e4822b0f6e15cc46292c72f7a12dc3688466896f005c01f80031826124478c8e3901591246c2e8d052acd119e233841d04561edc2b988cb10f2231496397bd002e00fc00184b7092238e4c3394bb05ca03a403a8d030c120514b818d8c896f005c001861b143e288c25884eb19a512c616c80c305f20bf415b82b502ea098c130864289231074bde83c9000629846608a5f0c1205144d084eb0d19119e00b800302be37540a286d11bda186c518801c883b000c5d18ba50a12000cc2d8b9b174652cc0018ba302b6005c5cd80a72f7a1b445ae861b028a16ea0bbc22d07aa21cc3fe81772b390fc63c385a286bf002c17c413b80ea1772086c46b052e0c4c0868cfb052e312409d815f16ba12446608a1f14461ecc020857129ce419c3f786f50446555c669413b88d63452086c2970082057c3d38739002e0d7c4d78c4313662ce401f863701ea043483387470dea088c2639557186d043661e8c430082043409d435f852e01040af86df02b60d7c1c08b5119de3e7c46288f3258e15443d3865701aa557472a8f0d26ea616405a8e2286bf0a5c02087390dbe057c0ad8b5719ea0ecca1d83f110ee195cad98753113e0d7c09d43f1987e0e0467e43c3a4d6438a1cdc4bd09724164232905e85eb483420f42f185e2119c01f8a0308d21194210840d08a2483417a919d232a12dc8cb42f585ea419482e84b720bd0bd601f8425073600bc17a91e323ba47148e68b13038e4db430884d111b2009444383291c7e146ca4d91d485eb0bd48e584b7238d0e6e80b9011096e404a17ac02f14790bc6210846523da477c25b91e485d7034c11584f084ab002c17a423fb11a46220e8c5552fe9002e02581d104aa002cb80825b06760bc4060846d231611ac00194c7235242cc339400b83a2095412d82eb05e25c0419d823f08d6000c2e581b908d211b40e1800b044a13e41e897e910d2166c2e2989284ab11b40e882f105d606e4234833b007e172c00581c30c96089434895e3321a63ac12d82550b36465c28b839a84ab1d1c12a84c322b257648be4255a11e576484a423f86764f020e8c469078500e612a8421007e00e4088c9f3201500e601f824f085a0a840af811111aa27cc01f92fd102e1f1c40c88e7103a1f7c40a8887085a16cc8dd8669047e46cc308803903a20ca431e81bb1f2e46e211fc42d237646347808437047e0b8e20a91b0847f1f0c11f805d2b92587cb1b9313027e05ac06a85cd1139095608888d5007e16cc7f38255103a220c21088fb20b10446127803f05c610842f7403f807e46f41f88425202900fe08883f1202a109401f842f23c212c48de43f1807e0fc419f841d0a7616048cd441d8b4a47bc20e853b23d646f47b2887f0f8e570c8e484bb082a47822d2c3f1067e00fa20ed19b07e214ec8f5803f0372418c017833f23de16a421091e1147a10721f8c3f1121e48fc2d2845123a11696877853b23d63f0c40e87e9247e0fc4831803308ca479c33b91ac87e311a41f890ee8a77108c2f884170b724722258c33f0c8d04467ef90ee807f04448f090a70cda40548cd8165006210848de803f110a1f84b0f807d2392016c8a384b124d24762088d2550222107620691c88223429c3308111084647aa088c3f909f2429c33690152336059401885f1147a587cb0285a51cfa1f5c8f787c32b9242b426891d90d1258acbfa84650fba044429d893d26a21072336c66d084a46f2336d0a7097a10bc8f043f19fbe46f201fd1bd214e00fc21691eb1cfa0fc2330c4bd237916e68f585b9085a47822dcd1bd0b72191e25d91ee8b730174216919b23c2) (q (ReplayFast.packedGroup 6 0x52619d80b681bb017c11380dc81bf043403040dd885e0374030810d0b42037612d805f816e10bc19f80750bba037405b85cb085e052419d8f07084a017c8db914523be460420c85d726be0d3c75d91c480bf02dc2e58017007e03740a4833b067e3c1c212841901be46ec8be91412362426c0b9805f02d2074a06fc5b1097a422484e9095214a3aac410855a81bb02dc2e5842f070602340a4833b1e0e109403a84190dbe002419f85cb01ba46548a291c52302160c8ea80df2bc65c0469940dfac360e84b1540dd8bba1bbc8dd84bd214902de06e80b71e0e10bc90640dd885e02dc783870b0b42037421780b71e0e1c2c03a808d001200745b88d6b17ca03d42a7872681bb10bc05b8f070e1601d406e808d0012000c5b88d731ad62f942f28233118a4b1c9ba8d5881bb10bc2648060816f02dc2129230816f13142a140a98012007204dc3f107b1013609781e480930e4c5848aa08013005c05b803f013618dc02480092faa077c054804d043a057a05bc0a903be0024bea82d100c202dc6418495155d02de0ef82d100125f5464180a900c2021405b80a1225200fc04d863700923c949b198df04e607cc1a081d502263abc0a98c20816f077c00497d501421a5a04dc1df00125f5405080a905a2026c0308c83010a1a5c004809b007e02dc170842522e502de0ef8469001243840ef80dd098611b4875409b8092077c00497d501520134168809b043a0d4a04dc0b701520134004809b1e4a4d8c150856d06062f4a05bc1df08d2002406e803f08da02dc325404983be0024bea80a105a2012406f989b08d2133a06fc049041e4cfa024c1df009211a4111404983be0024bea80a105a2026c024989b0212091c0fa81db2236162cc7a868f01be087a111c00901ba00fc90e82e127f1083e23481df8012243a054c0a90012005c06e890f007e11a42369173016f0b8410740a9825e005c04dc00905a2243ca9097d4801300240dc809b085e002419f8017007e02a450182f1037249f427281df0496017412c8009067e02a417881b9002e02dc01f41df801206e41b440a9801206e405440098012088c1788469084e026a004c1df009a00242e580171dda3be423481af8836496c0d7858483bf002400b825705a23bb477c804b245218fc050808d03bd095e11182f1084e0e32111d0d50013005c004420ba36e1bac8df40098012095a100c2f12fe5002617280090402469c84c84bd233e12e4255420185a20804172804b325e00fc00485f905b6082c9b1826522760b2a105c2e500960b44c97803f00120a3404285cb02920b6c10085f90676088c1658c8301420b442df8663155e0c6c105830c8597398c0b4915e84470134168874115c60b2c111836c851b00fc16d82d104020b94025992f001217e4026833b0b9600942098265051a1d0457182771ced099602682d1321a4d8c293913b22be1bbc8b14201807e0b94004804b05a214d410085c11e0e638c3008025009a095c19d8265051a4d8c5618ab5092215bc1d483b518190a36168874115c61a1c1654265a34e426489f900922f6016c2be87d70bd1095e00484d305c90026216842f007e0e6c16d841505ca012c1688469051a18fc05081bb00064d8c065846d00123fc484e909b214a428c02e89c90b6200d42ea87470e92422441d83050f2a15b4139833b155d0026172804b05a2032c234803f0012402c8dd91b12372059401885a726da1d1c36f856d2d4a097c1324009807e16c4ca988850012059412b428d9cc64564801915b0b620174146439b882a0b9401f9099234210bc8d585a7201201740b284690e92467a172c03f01360b9420a824a86d3105404d42e5807e0da4054809b07361274172842f1fcd12761cd950d01350e6e04d803f00ba059424e839b235512760b2805d013600fc760839b8b4e1d24210927c86d3426417290388497416c17291a083ab5f94313824a815310b404dc017121e0b440548f0703aa0cfc0c7809b20ba127485041d58152108c1b440a98736075404d818f067e0bc404d8017007e49f42569057015246aa1cdc1d501360b44046838303650da61b481d5a47207521b4c369073612ec8d782e503a90e6e00b927c86d3416483284bb20b906be11286892bc61444b15852f035e00845568524816f18b493e84bf016e10bc27240b786d213041cd8453016d0e6e82f82e5235102de05b8369140618b425b839b0c5a243c19c8edb20a50e6e25f8f6510fe1f1c1cd44bf813648e21cdc679048a18b420a839b20b6071c776439b85ca468c30883df0baa468205bc88905ca487204dc09b002e02dc212839b24f912b601f82e50976419205bc4f9002e02dc16884ad0a6a0a4c3048423007e026c776927d097e13967f382e5201112fe02682d102de0bdc293805b0dd64522256c09b05e2005c256927c896f3b048d544ad8136005c1cdc03f09760da204dc0b701360cfc81c8017007e0b9484c409b813602de00b890e8137005c04d839b022e00fc17284be8137026c0b480171dd9026e0ea839b009a0b9404d80b7097a12444e68465233d12761688383022e08547838293007e009417283ec89232eec31b8bb687db108c27941d5802e00fa04dcb370c6e2cca026c1d5009a026c00b84e52e02000c3b586ad067e12741f68eed0552114421092e3127a30ac24b84910959) (ReplayFast.packedGroup 6 0x57c5a893e71186229c35181f70a5613346788cd7090613ba14dc265187a005c115829b0192155cb6c8b05255a11e4349872f0ad10a6e1328c3d0e0e08aa146c265187a045c1468bc504560324aa282dd01124e52146c265187a057c5a8823303461eb467780d50cae3c341fc81a30a1a045c115815f06de60b467d855719e61a8c0fb852b19e225e466b426582be2d449f388c3114e0a3400b823303461eb40dd826520ce0a6c679872b0aaa33bca63876b0a0e035432b837d1e1a1a64356843707f25abcb1f975109062f1409084cc8537057c5a893e7117e22dc1328ce32dea120c39183bb0466068c3d68cef0a0e247406a86571e1a240cba18cf107f21b1a132c0170456099404e40f381c610cc0ae80f3138d0a36115801716a2068c04e826519c60a34001916519f50a361158017013a099467182a302be2d4461e8b150a9e4f9c45f886328b233cc2aa91a884cb0a8c11581a316a2057c1598cc70a0e0962115c0091965033e0679652834733d41468bc5055e33ec2f288c5258e2d4411581a326ea33ba0d1c15f16a227ec4fb828d178a0a6c67182b1037614241578cfb0a9a179446088ed0bb2067c45f826502be0abc67d87a70536338c1dd8b51051a2f1411585a108664f0c0b08cf10a2246520cfc1f9033e068c014851f01e10ac614d8ce3055e33ec1468bc513ee27ec5a8815f187a419c67a81df83361e9c2a881de855f11ac2d0429b8b420a6c1578cfb0f721ac400b8958855f0a6c14682af19ea1cdc5e28b5102be5b6467784370a120f12157c15f16a233d43d3829b0a3630f47cf8551117e231444d92c711e633bc1be98591caa3b14acb83290c6622443e395fe85370abc14d8cfa855f005c55c85a085370a345e2815f16a233d43d98615117e22dc44d8cf30a82142411589f719de0df4cd196851caa3b1421d85a700f257fc1f088d8851b168428b810c84cb03546774259989e615212bc9070b8e0a82024c46b085a108400480f5002e1ce421784f90c16095c0fa8267009209cc0f4803f231a1abc61280b52cda18a43099154809303d49ae81210091095e00e84f904ab3f4c5749855118e2ba4699801d08862684100877a809334cc02441858cb20efc3d387190cb654e2065d64b0c5262f2050d6fd03090166ccc805900ba5382025c04b0142032a11cc24b047107f621e86ab0f7d031606281fc84374d8cad4821a8497092c025936322760952125d36304960024234846d09d21d7c9154255956a56bc1cf424b8e5a1eec39042238d7e13f458b42139662092c1098b2904462c741c0846b166d092e59a82131652092c5978223163a095459b80171662269c28388c3117e4f5445688631642095c12c8265164e2cb41f586391649095e5948257250a2482132cb3104462c7428393d51642269c4658879117e218c00b824b165e096459396d112722c9212cc3a528b20a8c447425584462c7459483b304962cbc59a975f04ae1a8c26a421380122c84598824b165e5c0459b8b3304462aa412a8b27292e16645918b25077e1964c868b350a0e084a12ad701166e092c597871704462c7455483ad2f2a095212bc24b165e088c58e85451661092e1258b3104ae2cdc12c826484e33e7c46088ed100622fc43185510e320eb47d993cd0c324d3a132c223163a0e045944259b21a095c59b8223163a3e7c46088ed002e2cd424f8b1f164e096c4478737317e4e8c17e880f066244a410e42579662005c395855509ce20bc5948b3504462c74283992522962e2c4b38b2684ab643459a422380062cdc9b1822284970024590422384462ca44b88b3084472ca41dc8b330f4e0ec41d38b21164e005c59883930a9a088c59585711242195c40988bf2cbe1cfc99682030be21b9459a822705460acca5e8b22844f06ac2a382fa84472ca41d880c91641087e06a86570f6a08c41dc887710de21d43f8889f11e64dd4240985900ee1754319862f2a2a17ec38988d904061f0c361840284271b044ab420f8f66196406981e708b600a43f886ef11ee25d2003c2330f664f9c76b81531fae248445f88c5118e076c1d28373265a23cc003410b8a7e042a0efc1df02320d5a100c659108a23dc3ea867104ce17c40fac29b008e0a7a0f9c3bf30aa63fc46188bf0a5223fc96a41e581921a720efd3e71182200c11982af023e4f320edc659117e2314465932d258e23cc43c87d51176135c337852d07a90756151809c83a72d1c1ac97ca800f1ecc32c84d71fda17d437280010c1e18f447192df25a6074c158800701ae277461141d386120c1c06c827082e70acc04e41538be61954b3041498c1e1c5c38d930881330234a2540958faa016c04a802f013104ee89895f724c9037602f9006816f5f8497d851d079e125a04ec25505f1026e32c85512cad0246ca3809a811f10bc100405f80ea14f42179195094612d42ee8047002e017c0308085011e3f7c883408f80ea14f41f7808f15063f7cbee90fe811f01d429e85b114c657dc02280750a7a43fc82280ef1bf20244174405f80ea14f41f78047002e04bc04e93e0808f10bc05b8047067e04ea023c05f016e172c00b814904b6037402386e327760534a3281750c3a114c1e84047808e4e4c04740dd80be096c21780b7067e037436f800b00ea018496282131942609cc0586df09be5a5c4ad80d51e7d))) (q (ReplayFast.packedGroup 6 0x315c7d9874d0d42430202ec0fd0aa208cc3d48739002e01740ee82d104b60554ca38f81038e02c41388eff09422fac0b381d283bb07740e38fd917aa28ac5138d1f03ef0eb40ef41c7951a2a445fb8d890a1a137202ec0fd0b32071c02e81dd9b5e3f64693405d801201745ea41c7802e096c1ec86ed0f0a0f5c103839d2e1a0cc41d181b98d2a0a820b5c0091a4505566d78b8118e2362c6d9823304e10426119822f042503f6666810902d6022407e85a102aa334c0018c370372539c49083a506e6331431c8cc28373055466980030a9e30da0aac16b011203f42d08a2d177e04241c08c37031a0554665892082d705acad48bbe82d72d2c9b18c370a9e057c3d9812109421c9c07182330ae2142445f816b1986166466283bb033610cc0b081a3a32a060e006909682d72d2c9b18c370a9e057c3d98121046615c446187fd0a12136421440fd81fa02240b58c370006334c2a6818329ce2efc1d38d7f1989060e084801702be000c66980c916961424ab9858d074e0dc404e8cc519860aec92982b905fa2b3cb86828482d70e042358cd281fb1ef423593ed01fa334a084c009195903f661b8381321a022207dc65725ad02de2188017016e02743048c58816f02dc14484231d6902de21680fb067e108c94580170c1210b430180fb067e007cc86846b01fa04242298a9f067253fc4c18089084602dc1f981a3049a11c423b88f88213108c90040b7885a260c04484230aae077405b8477244903f6304842d003e03ecc86833f153e11ac00b835f0672180c0fb83fd01fa0fcc0868df881fb17f4301801708464e6c23c84170aba104442e902d0c9103ee304842d003e0ff400b89cf321a03ec08697c281f70d0c304842d003e005c80286ff013902b67d3887710da201c1d985530e2e135481a84b32a2d02ae0b782de814f19fc0c7407b9a6a2f9c6b682f31ae501761798d1c809f1d0435283711a5500ee7198325211637ea01ccbd9075a2f9a01ad42319f9003600680fb006a005c19f84da806b03ec2168039006a042422780fb067e005c20a81b9009e011c006842d160a00ec0c185130a2e19049b980ab0892112c2ca85910b12185c3b595a90b5a2b8433387bf064d00ee00b80fb037200345828437006a0ce401d8047082a00fc73e80fd0212113c19f804f09f237e40019363255a4ccc1b580a71da60f14056403581f6011c00680352026402c254900e806b003420a8035238e46c425491c2806b005c01f803b01f6011c0dc8415001a39f407e8669006a465c8c684a9232500d602e803b0baa005c73e80fb007e002403d8f65006a585c74e975910fa221443f8f4d0c221ba43e188490fc21f1c44e8339067e08fa03dc03b00ba175400b8e7d01f606e401f80091e0241648da802f038e236446f88dd0f861f7c47396372b8e01f403d863d25d2035409f816b0afe17320e3c03b01f6071c41440fd801218ec47488e511061f1c1589635236103ee217803b001203f42108415078657dc2ea900b1f8652dc62d80fb102903f62168ff70076108420a852121c2438c7b285d500ba21f474e874901f71f0c36f815b2b8e134428c403b885a002401d90ed08420396afb91ba807710b421091bb085a00348f2833f098247b201cc33f05e1003601c84650372011c00b803f085a002400691bb20c216c4158803b08a6473a006c465082a114c00b8e7d007206e4023803f0912003407282b110fa0abc3e1900d2c6e4702072d1b3201641648d88611012e194a006c489002e39f401c83390372011c01f800905963c048d9900b20b246c48be8611005e025c2ea805d08f611f412282d50fc6238cb1e95ed260e18f407281bb0cd61ce42ae851b065222643e8800d102203f407d86810cfa143a16ac24500ba17543e188cd07ca572433a91b509a24dca165c0390372011c00b803f056221fc15787c723820b2c19f91d28597071c8c842b1afe223ec7f342af802e00fc30883390372011c004887d0f8600ec7f3905320b609142ea95c9119a134433a86790d060cfc9b99076807722143f5803b088900e600b803f001210bc210846d007218ac87090432fe222143f58453088a439214dcd6b04662dc212bd70304ad0a1e0af80892b3630ec7628cfc81470024051818d0012017c2f08982831b0024141980f0192063414382830012603c4838a73067e0ce4131831703650636141818d0a310a1e141818d0a320a0c4838009301e0544b7d8003031a03243838c2b14e6125c14382630d6d0a0e141842f099106360c68009301e24dc483928525f60a6c27c842f2126615446282b1055e13ba158d2c7120e4bec1968009301e4a1449b8017011210ac17e86d7070a4c82157d7e106721c1a14dd2fb065a586c00b92f51e8663b420386d705fa0ce4130817503d6446cc9b8c0883cb14dcaf641558aae07920a8c15102aa1b5c16a428d89f60faa132d643013a0b6415a82b70ef2514c42a826518ba0fdc2474283801244cc326981084cb0a0c9d7422b8a0e59cc4d341f780164cc20d1c6031fe6009ca39408999ea02240d1854d19f5068e044822b0a9e284461e408984ca30f4001815f16a2022421b837d19dd022667d8265187a057c5a893e7117e22dc46188ad0456068c14d8cf3051a0324aa281f70112010c1118cf0851b099461e812f03ef068c5e2850d051a) (q (ReplayFast.packedGroup 6 0x174637811b17ee1ce4054800901fa36a403580810a12096c0a28d7d06e22d1c8ca405d82362fdc02e8d7d06e2085c6d4405d9b5206ec39c80a916fe002407e806b0796017208dc7390246046c6be86d101fa1ce40048da900d602a476c83e2823703f41a6808d02361ce4091c0cd1b51046e304851700a257f40fa406b819a1b7c07f80bb01fa046c0918b831b62366c0b38c7300d62fec28483030b19059e5c183a51251048e08d80bb0246059c5468a912f2e31ba0b3c0ff1c6202ec38c80fd02ce05c463283ad0aa23e7c45f88c104b6218c40188ed033f119c34c934e82e315340b0416781fe38c405d80fd167a096c5c24161874e3f5a091c167023703fc3468d2912e208fa066c0cd033d03fe05d80ff2b52048c5fd816102362fd20b0cbf72b1e616c5fa822104e22eaa091d49d17ea11ac08d40ff81fe048cb808dac8247056cc86811b821605540cf40ffa6c6046c07f8c6c823702ec38c819b075a643404085671b5503fec868080817702ec6c580ff019a361a07fc0bb1b16361c067c06702a902ee6c3846b1b1a02ec5f581c71b122ddc07e95a900d6360ca128c6281772ddc6c380bb18c65094c868d828177056c6c48d870f662ddc1198a7114da06ecc2d8d830772153428485e51eba248446188c511961ff445392c701260a446c24093819e046c076807700f2058420780930176594c3f580ff110a132c26685b511f5046e0ff80e302e1033e0b2811b024603b407485d1019d071e0048d1e833f02046d9418388d60262008c01100320ae4470409982aa026400b80fd1b5e1ecc0c18d99033e000c638854f1fae0e946c581d7022e071a0ebc72d27460c6412d834b0e2a0d049ca86b505320cc4384827d2235071e3d884a0830752740aac15503ae071c0aa810b047e2fb42868a11232a31940908182838f05540e381d7ae0236620e3c9930006055404c87af0216365c11f8c6517da075c2a781210c721c9c2508d8302c2038c1dd959882ab0f240aa8bf9033e000c63881c703ae18e49eb8d8a838f264ca594155800628b45d58099132628b40ee8bf72f7a16341d28eef0c722faa033c10b038e08fc28397bd00ce05520e3c50700cd055607e80cd0006042c00b823f0012025c07a8d1d074a347c396974b2d6a265c106824122d60a82033c067019a005c3b5846d08de03f2033c0fd011a03f404c810b019a019c12d871e80cf03f412d833d02aa573c18c80670cfe0a6413e857882ab1ebc0aa854f022e0cf435a80fd002e071c6c18097094235d405886dd0ac60be415e867e838f1ebc07e819b09c64a620aac6b501fa096c0018233002e319404b8c61029a191436e808d18c60a6413c81550cfe0b3419e82bd08a61a120aac0fd011a000c0c793950682144c1e08c691c8e4bac63540cd8216026404080fd1b3636c45168bfb0a0e1634bde83731b020554639812f019a088a0aac0fd075e0e94694843f1b19042e0409701021656a45fd410b81fa042c0409701002e4edc6c0815501f9042eb808081001234a204ccb8101022e0c283970116f2000c59e822916fe1eb400b80fd00122d7cab3825b016202645bb86db16ea1b041b989a70456230c2f885932f0a084a04cc3a50336655a04bc235002e1b041b98f8502163b1a040c081012e00245af409781022e0404b8b790132084c1bb850d2d76059c59e4099810203f404c8b3d02ff0324043409981022e0404b838116f1025e04b95a90425025e3d48167167a03f404b801700461434461825b07b211bc2c999470f0e031c2d18b74812f08a411a8b3d26c62de2040c05d26c6025c6d7805d01fa02640cf806b825e0204066864d02fe01aa0cfc0091a4d02664c980971b3236bc02e80fd0b1a5ef40eb83a70762362c693832b2eda2adc2b18696812f025c04c819f17ee28b46cb419f812e054c11f80970132054c5f69669117e218c46188a70a1a29d402e82330f521ce407e82d104b6164c6bb96df0a9a614424c85f50be618bc33480c9033e045c96784cd2bee07946c19727038e0cac87941e587de0eec22385390dca0f7c600419f81fa096c00b80c905f60a8c1688a7514f206ec1a08ab70e0e0c7c6c18941033e0e4204cc09700ba08cc07e812f013207940669855119621e4111822f1eea1a941e983731a3a35d415f806a845f08bc326823f80123482117c08d01f9088e0978237029a21aca2540999b2e04bc11b80fd044602646be422384661b041b98f2e83cb03f427c8988819b03346448a2f09f201d407841dd80122f520b3c017322e03f204bd36300bb017404b8c7082ab096c23780c70121025e0aa8c6f137e08cc0ee88bf118a226c45b92c711e6059c351854d093218dc63393752b2e3b14a11802f012e07920eecc6f01fa59a42af8bab08aa31a20b3c7a91a1219c20aacc6518de054e1dc82330f52141c351884b0a9a52ccbde849930a222fc372873f0cd2080a02ec05d02a60e046cb415380ba059ca128d9914f215440a993e7117e218c46088ed02aa360c07e825b118a23cc96388b7113629d416882330f52363cc2c93751caa0df4aae8ec50c6600bc04b83e1102a094c86f81c7a7ce22fc45b88c3115a366446382330f521ce4b6f85070932614439f8669029635dcb6889671b22088c6c9416780125094690405dab5201720aac5510f521c641d6845f2f32) (ReplayFast.packedGroup 6 0x2407a89551ada35ac69e8d5b0d461e9c54b406f88aa01bc0048d3c80df01ac03780711a5e373c6e6818480e3034c38c87a70cb20efc0048d6b1496293c6ad8dcd029614c4458886d113e210c61193471abe09ac13482ad0d46124ca33899b055663542fa8487295e1002037c00916d901ae0048d6c801756a4005406782be017618993e680a3034c32c93e72cae0d9c45f85a70be64cb443183bd268d002e16880050426034c005815f179a25fc4c086590212014423585a113220b9cc2a80f100520964be085a70be6107445f40518016057c5e68109000a2f4c109898112fe0b440288ba71f3e09c43f78bc280a3057c5e68109000a19645e98213130225fc06982d1077e06ecc2d87cd0b4226445e5920f05ce03c42b582592f82255c2d385f3005e575c3728011822a1f8a005c011001500b69a3952329250046109800501a6005c237809d01620f5c151822128f1002eb808017185230c4084990d26c611bc12d809d185e2edc06385510122301436085e7043a1a8c98e8f39010a17c414781f4800b00440168081321a0144002823f01920014008802d0e72017411f808101fa01441e58d77001602c463285511f3e2304401806717da08f409e94df066a06540374067805a004400280fd0102254411f405d801201aa028c011005a0204c8680fd002e0014ab3823e805b0044002802d019e366a016d90d0022042c04c401182d603f40028d9501fe643404c8017013a0aecad48bf50b320f5c12d8d7b040e0dd402f970d0371001602880990186019c02e807102020f240048d23024600142ce86451af62df41b983cd10ee201c43780fd0632401c0088c6d04622a1454480cd0772075c08b867f00ae00b46d398bf0aaa0cf4c17402d833a15240e580b3016a038cccc8141086500161e4800900a2026406180671a46048c63680fd16fa08c400b86bb10ee201c0028da7033a15243d881ce800b014404c80c300ce01740918c6d0012348c038810101fa096c00b80ad017615540da8005305e531c1b986b51af605342d186dd059a00b4063860d038a1fcc8234005a1f2482c4b585b31032239c00287930c7902b61e480510132030c0338b7d04621aec43988570012348c038810101fa096c00b80cd0c8a0c64c5f8d7b20120c7c1b9835b21f205e4905407180a202640618067024631b45be82311f4e0ecc43888ed00e202b42a9849f1b4e02ec4b38d7b06e6481a038c00900a2026406180671a4601745be812318da3e9c43b8807046221bc431887111da0ecc07e825b0a7e01c405d887310ae1ce4066855d12ce62fc6bd831f06e60d6c06e82d321f1048e00480510132030c0338d2302fe03f2061c0cd00a2030c5fa411d8f6a3e9c1d986a310e621c447f88ed0de21ddc13740cd80a2056c0618b7d00ba026452c886f10c621cc47f88570ffa0f240048d23019a040407e825b06ee005c285899d06f236946bd96d114224bec06e80bb0b3a31b418f8079241643e41c585b304910336028815b01860264066972d18d90336028815b01862df402e809914b221cc47f88570ffa03f40048d2304b60ddc00b80c905f6142c4ce83791b4a35ec06696d1232a369cb05855716090336b6892fb01760c7c1d381ed0d4902666d58099019904060668dac8187055406640718e32067a037c0750e390146080846b01fa1824004806f00a201ac061811d284a1c2c9a88835024607745d5846104b653fcabb80c9067a0cc495f81eb0e2a16dc038829c82471424091411d818611ac004805100d6040402e80fd1a522fec284813e818711ac004805100d601bc07e86090f1a64ac3999351318d0146037805d020208c423580fd0c121ed4061808d32560fa4028811707f236b463683b31f4e154c88a91ab0cba21dc0fc8669113e12046cf40c397ea03f4037846b002e00246d68d2304b6051408b81210aca31b41b881651af61b441808ed902a2030c05d811d18a20e9c804414581fa0024691825b08d636b4304806f0e161a6402e810104621b7c3da83b9028a369427f919506e235ec18080bb0e320e9c3528ed52356442c437866915e2174c101414581fa0024691825b08d636b4304806f0e1605141b88d7b06024bec05d833d0a95051636786090e161aac9a8805f212e0a7419e89ff086a3774b5c821103dd01be28b84f9020211ac02e800901fa01bc6948dad17f601ac09fc58d0796118a037c0fd085e144428b805d020208c43048017001205146918bf51b4a096c09f829d04ce01bc6bd86d106023b6405d83a70d4a402443b886d31aa369c0a38165213207241238c6d0186155c0998a4d05f5051e21084ec80df0dc403795b50799051628b84f9020211ac02e800901fa01aca12858d028e03d40ee81452bf5051e080805d09f261544618857115a11ac004806b01fa10bc28885170c12096c1e5829d04ce048c5f48bf1028e1b2414683610ab22fca091c54d284a01742c6837114d22994c2a88c5258e230c45387fd119608c43da83c900120ee404982911af10406235800901fa2d7c5c18b7d00d60dfc09184f90a2e14441098b7b0bca230c456885707962dd41b88100824711ac0048b7d00d603f409183e9042600245af80fd0a120f2c8ca837116e9048e5be846b17060e0459e411b843e03ea02ec05d1b6236a4067c01701fa1814067818280bb)))) (q (q (ReplayFast.packedGroup 6 0x310c235812100b65c04849405b88d626440d1404382be2ce44d989af09d501065e6815f0082010c5d38009177a002ca4b8bc3021209c4b808bd280874d8c020c009177a02240af8213179a005c4c0897f0082010c2358bd3134650945d39641035653cc7f980c90a9a1bcc00282b3044d010e02085a100122ef40448bcd0426057c4c8858d02a606344838bd3174e18e41d28bc2808302245e697bd008211ac4c84041979a0224a73854d17a500eebde808904e601440024037800e055c005800502be022401b8283007601040ea9562808352cc5ab403b850613e402f81e2806f00ec01b800b0b420224002804300822d741c08b38808301040af80890f6a083c0ed80668087002c020803b006e001c0ab803f0b4202240af8009000a2d5c68a8a071416310c1d98042807700dc0038157001600fc0af80890f6a001432c85a1077e00ec5ab80d300b6419c04e82a30612558c423837311163d4435c83490e7e345202dc00b0112001c0ab8037000a00ec5ab815f0f6a60fc437932d03aa4d1a01dc0892f7a057c580809d0546096201bc00b000e002400280030076055c2d080370a0e000c020803f0112057c5038a0b1886010cbf4809d0c8a0a8cca595628087034c3da8bef307e1bbc2d385f32ac6202cace805b064100de001809d054600da01dc5a101122d5c59c99250a0e452c26f8645169d00de0af80890f6a0964ab1934730164cb4322886f2fd260fa003c00b0012001405480370e72000c00b80f5007602244f189e7169232ec09c8cb90e56139c2d0854f000d00ee01b84f7011a00dc004803b09f2357c0a7939931c61ccc02184170542101c14f833905160e52021cd5f2732005c3fd952d0f0e19044ac847f089215e201dc00b01520024221808d006e000c07a80050cb200ec0a6804300a22d945b889a7229622fc5b1932d0daa26f413381a08087001400480a9000603d40218017007e010432c8b6d1a9635ac069807100fa020435c87772e9641d464281871a7902060048d6b1a962db45278a4b0152110c00b803f000601040028659077e1bc42f885f50be607d413387d5265a210c437840902921aec6b18c850aaa4c7a03ec04111fa241499688790faa1aec1338e75190901c6b21808d0e721a64374807108461a54306807d001a4044b0b820a80fb108c04692a1267e144c24d817d094901c68ef82f1001a385a021c443232a144c006804316da352c6b58d5b0d7e5e2c36686990be201be17890d4808701444fe8b64807700e4069844300a2352c6b591011a5e202c36094fb0d9900e65b28b6d150227f201bc00b015200240028039011a00dc0dd812f07d208dc021944b1abe00ec5b28b6d16e62a0421c403b807601442c3910100d50146028985480d70b1c2c68d6d1ad634bc3518dba806f002c00480390152001401b8d5116e61ed44aa8d6d27ce01464638200806f00140058009015203d43cd8051147e2d9451d80371a950146005800901ea001405480390aa61e6c0468fa7076621dc4378807265a005c02898e3022e07340fc8c2304ce0fb414f40519f4e21bc99683b3011a196427c851727a62db46b587d529f6047201cc00901122d24660804d007203d2026c297014500e6a128cba80170014005803902be002465d8bbd13c6279c5a482331d421684a4e8cc1006e013407a853f0cca04bc0d69974807300a4a4e802900160014004803908d62f9201cc21301522f844c38985009a000c2a780f48053002c0028029042602a401c800917c22f9c4c2898717ca1534026c6590f46014476b40378aa200dc1d68058807300a401c40378f66034c1df85511f3e01641b3803715b100e63de800b0152001410980d3077e0f6c9f68221001203d45f08be7130a261c3d985510de64d0c02c836715b200e401bc8bf033602d405980f306ad00a6750800b0152002c01b802900d60024037804d01e901be0978238809b35ac22a8d5b0d7e1e9c002865908aa356c00283bf0196242c6b14029801600dc1bf8455000a0134004802909f2262407a855100b22dc42808b6880b3196406987a306ce3b5c9f3862f005e22fc9968c230612016c9ac931500f900a61bf800500160164069823330aa00a412c80f11fda22fc3099359005e4cb44198fb518450166125845516d2021c06580f510022daa026c45500120dfc6b08d7316e61404069823331fe00a412c8fed0b4e184c3cf9358806f001432c845500160efc03787b3006e01340048d6114be35cc5308b730d7e140406982330abe00a412c80f1117e0aac017820300b20e240a18432809b37bc6a18b9105de379a01bc005001601bc3d9865908aa0efc01b8009146634ec51b8b631a8214042af80d3046600a435f88bf1fda080c39e8050806f00140048071011a115401b80f5025e5ddc9ca80810a7e359c02640819abe1c643d98659010208cc14d8b610296231c5244081aeee04dc3d9865901b622fc465932d088e0204069802904b20d9c38280b104860ab404a81a50322155c52340818ea22dc201bc7b3011a15441d6819b006e638c08b8356806f066c1d6855104520efc27c9139285622fc46088cb10c6200c7d99493039a045c07b80371fd604dc219870501b2253c5284071811a08ec0a6944b262e5ddc08b84f9001203d44aa913904520562037c659011a1154037814d2eee) (q (ReplayFast.packedGroup 6 0x17ac01f8bb120ae27cc8cf40438c4a0eaa005d90d0be2001418f824f0016589402182a3321a17c400e80f90cb24d1c99688ef25ae01ea021d2b52c96007407a80f90ebe1964b2b8d2f1ad62f846b1819d05d5002ec8685f1000a0c7c12787d90b22165c2c480430592002c95a801d01ea03e403d809b1a5e35ac83a82ea80871eec66f4041851e1c2400d9834806b0d8c13d8013049e485c2ef802b01820bec11e80a4805f093c5a3402b86ca168a009c425005e004c0c0812902f604bc0ad824f00562ec40038017002a0bfc01f80a50bde3f7c4809158805700bc0098181025205ec127801708e60052009c4251fbe00240098001005e011412798df052a106401586f903a500ae00680090002640c3f281b726a246dc20286cb12d9004e0008157322e0214017800d05a201141278011084a106409a801324e900460ab9917001a02dc092990d14fa06dccaf935103ea04d4ba397c303fa00ac082809d073a0042017c425085e01d406e8431049e3f7c00497cb0832093c1ff91b1068e46ea015c8c904f60c742ff4011861e0b3a000c01126c600bc0208011000264342d0850d0056010c002402b802200ac01a801700c202741ec8ac305b20ad4188878702ea21540d48714806b0044c8680410b420004008936300bd00be008800126c6310a015c001002200249b180f48003016c0dd831300b6000468a8b5d02be4f9c465802b19da066c3d98009143e288c02096c9002e00440179299016200d4275870502c60d9a01accc1000a643404e82fd0b422b0c179817519c100be09080408057016c0008b5d001233040af8d150f66287c51181bb00825b240089497000a0c4c263400183760104b64801100b6057c0008b5702da00ac1388b4f292e00141df86592cbe503c017815f0c6618bc7cf88bf128e250c3d3873f040616642e98b4d05e61b14a8a402f82be0104000802b0022048402d81bb02da5b245ab85090f4e4ed44608803279a2d3ca4b80050cb222fc99682a72f9e07e40968b54805700245a44001802201040af8009000232ec4f189e703ee32c4214852b0b3232ba000c15f0f4e0104b6480170022016c0158a0b005e001432c80d3006a01740338d0b0e2e0004673859919b60e1c214400181a60002033c0d314165b240af806719ce3924000c3ad00020484a014001875a034c32c83bf0f4e01dc038884510ce2454000830b266e0d42038c807040a05749e6406781a6057c32c96c92c960a8c19b813d0b32336a02ec0d3140e282c02096c902be06740cb81990336342c67398bf2c96019c422932d0fe223bc07580ed2b7202d40de81bf00ee1f0484c881506724bf486f403583760c4a017c0410022005cb64802b02be06ec02d94971c9233f432b80d50626525c67383ad03362af40588429292e339c0cd815f0f4e5b2400b838719b600d4539402b82be3e7c2a88271117e231444d88b7258e00ac0029497007e27c43198ce52aba39541be8ec526ea02c401780b307c2175446c85fb0a5629cc66a8035813a05d4561402b9f3e231447992c7117e4cb42a887a70cb2026c1b381e701a64d1cadc830b0b4e175cb16882d112e1f1cb0885fb06ea1b0428681f280230104044805b002200ac68a8c43006a5cb42d0403580b60104008802b1a2a02246218fa710de4cb443b88070766002465d8a0716ae08b40af803519b604f402e80672c961d2c685859f091a40d41ae948d016a046406880d501cd017668a8fa710ee2d5c67384e101aa33f201ac02b1a2a02246218fa710de4cb40048cbb16ae057c01a83e719cd00d6033805c80570224116815f006a0ddc1b885a100e22c04015931b287101c6044822d02be1ed418985711fae22fc8338731265a019c02e8ce1284a30e202ec32b32ee08441cc4035811208b40af97cd10ee231c02e802b8112057c11687b502da15c2008c0170112002402d815f002200d45ab8cbb241200ac1e6886f265a01c2015c1ab29e6590400b802b1ead00d600881bb002e0104044822d02be1ed41dc800900b600d45a489e313ce330401f87470ae2248428488c3118a232c65a87fd114e4b1c0498290806b010401a850900b600447588089008228b42d08017045a057c3da94b30ae611dc45f932d013a0a8c9a384b1000900d60448041145a16840648011002e057c3da81ab29e601e45a996411fe6142430a94b3117e00d4996822729da001203cc0c9011208b43da80790ae622fc05b932d00ce089a03cc089045a05cc04e80050546019c0699563108a05bccd3403580b63ac44048c1e80575db45678285139d004602081bb00b600ac03e8f1f1876057c04487b502ee01e4bde8a07141608b4a1c887511e621dc44f83b900120a1c67e80350ea656cc07d86572bda18cc10f85d5002100d60af803516ad01f602d804113221b7c0af8089045a50e443a88f300fa34545ab8a0b140e046c67e407d82be08b4a1c8877118e1ed430a402b8082063402d807d02d205bc0c59099201204ac09990c9005501f6044818d06ee057c11694392f7a3c7c5ab8a0b140e02dc8d5821f19f901c604e806785460acc9a3800480b7000c02d405f98860bcc61c405b8082057c02d846b0b4214340338b3930aa232c43c8a5900bd019e02d846b00ce5c04020846b0b4214344fe808880cf01042d0837700bf5c04044405b8082) (ReplayFast.packedGroup 6 0x12f403440d783ea0002069c05904b6034c00040d584b60002069c059008e5d6c069851300b2098c006909708424634261858521aa465c0e895e281a70164068c047031e0cfc0d9402f85fe00ba002c17300090286050800480530bfc014403785fe00da003c2ff000d033e12b800481070994002405380a60012005c00b01050336187800481970bfc28a40c989ea0012063c6f70009030e17f81e8818315ec00240bd95d6001205dc2ff059d02e60ba8004816b0bfc3a140b38016435a058c00b094d02b657080048153289400240a595860012051c95d0009026e17f89fe8133268400240978016148a04ad7a70009024ea948004810351fc002407f917a001203ec2c3000901ee160800480f3002c8764077801643ea038c275000901b613b800480d70ad4002406980164382033c00b21d1017e005910680bb002c83e405b80163fda02cc00b21b901560059042809f002c89640438016438a020c00b21c900ee3b68004806b002c873402f847a0382015cd330055004e86f800b802e00bc009800b001a007c01f85b3007600d4060802f00020024009824f2bee5f2c9f0900b13be00f602b80a6806b00bc0098035001500ee0058469005e004c01ac00d003e093c17e400b807e002401a803b08ae11b4afb824f002600f4017800b001225ac40e87f70002056c8be909b236646e47a585532bf100ee0178041085a0024021803b01c9010e009803f02223f9a01dc02f008200fc004896b103a220c000815b1eca1e641714035805e1084020402f849e004c1508423005e3f7c805403392da0fd417686f8805f005c017803b0066004c1278009001a0a841288423103a1f7c7ef813b242a64cc20b9250805f00ccbef881d0fbe00d4017824f0026010c20b82a08087093c00480331d224f84c9983c28077002c12783408017002c234803b0012004c1278043067a0004857801705fa11d41e340438016108c17840418026063c000403b801600d6211804080570e4c37c80f9004f0074013806b1a59009e00e806b0a06354200cc0d301ae02e2005c027000200640058013049e10b400f818f067a005c05b87252f4e1fd416c87d8804f0064004800b0026093c14c827704e610b4015833d0d1616f410a818f05ae009ccb298351bfe040c01a990d1156549c1204035849e10b40048013036234ca015c0170032093c0058013053209dc0158607004d00ae1278019069600ac216800b00260a641398dff007656a44c18035016e09fc02e93768077002c1278013053209cc6ff8019069600ac21680090076643410d88ab2a4e48ca01dc00b049e004c14c8273001200641a5802b085a02dc69980348057093c0058013053209d400b87248033006402080010026063c19e870b0055006600684f900820004004800b0026093c1a595a90d16010c00b80190076145c1e098110b0900ee0048b4902be02243da84f900020cac0938cb1197603d41d2803a8033002c02084f9001a093c1a5868b0086000402780192b52004c00497a70a2e57dc20f801b233d013e127834b0502005c17e809d056e15e40394043800256a40098ae10012093c5e4857b062a170c2e797d70f2e01cca2982fd215e122a020c013049e0a82013c33305ae009c1609227295500d66ff88f880370224c0b9067012e5fa2007c39309f21a6400e8e1b1a6638f423586b30a221494c2a8f190e22176c34388cb0a9a4fec43c804f0bd9002e0058013049e003c9b18019003e028c006834b000235fc11b9133145e01fa00cc24f1071003e005800f03b204bc006824f00260a8414c85e30012005c00c95fd051e01a40368a0d08b248ca00cc00b26c6003c0ec80a9025e0cf4006824f0026000c0048005282a006437c91a7232a16ec1368fd28033003464a400f849e004c14c82670542002c9b18003001200141a5842d042a063c00780a9007e1964012821317b62f9c2d787d5265a21bca1c86a50e8e01645f0400f849e004c150834b042a16f414c85e3001601540078041021e0272007c36506c6168c32f80bd2109002e005800f001a0cf400c815b003600da015c013049e0bd200dc00f001a0cf405b870a8033004c00f824f101d003e00580130002056c0c78517006d002e009824f0542002c345800f321a5c04c5c400f8026002c19e824f054210b40c782990bc61a2c2de82d7042a002400c828f1056003c00d88410dda5914a3e80b71a650066004824f0026002c19e803d04a2206447382a10532178c34585bd05ae1834216818f042a0c7c195801901ea00fc01285b317b62f64432863c8033093c009800b067a0a84216818f05321a2c01a400b8016056c003800b049e0d2c00982a10532178c0158017051e006402d402b849e0d2c098815b00260a640158017328e001a005c24f0696004c15082990bc60024021801700be0a3c00c80670436002a033c01700b7041c02d405f8012093c1a58043002e064c129881b10be0f24009829905420d3413c87250436236c1bd800d00bb0024afb820a8087093c1a5801305420a642f1804324260a3a02dc09d0c0e043c3848f988087093c1a5801305320a840048005282a0cbc13c83630086005c0c982531032239c39280a9007e002407a85f1047a2ec434a947d0c1a2ba47e9809b0c79010e006824f00260a842358a9f1c1617dc00b823d0086))) (q (ReplayFast.packedGroup 6 0x2427c806f000e000c0048089009e006ca1297bd2966012c1d280652d6a00e2003c517000b0004001c0070846000c005815b002e00dc023825f0526063c81689830eb20cfc3008005014602f402e876500ea13ca01bc009000e000c005815b00ce01ec3ac8299016e018c3038005029e01c43e280a70f2e193c03e803a800f0024001800b00f601cc0c7902d13060cfc19c806f0e16483401880370022001c2a7937100b6539a03dc08d0015001e01b9425007900160028006809b00140264079800a03e203bc0050e190076002801c80eb00141624073800a2092037c00501e901ae0028bde80d30014a364065800a604200fc005003d018e0028d5e80c3001437c405f800a549a02ec0050101016e002937680af00144a74055800a252a027c0051691012e0028cc0809300145b94045800a34aa021c00516d901060028d6c807f001469a403d800a35ca01cc005196100de0028d4e806b00145f24033800a3502018c00516e100be0028a5c8057001452d4027800a2f62012c00516c500860028be68037001465d4015800a34ba009c0051a7900460028d6a801f00145f04003885a1084002800b0a2e002427c815b000e0264007800301ea1ce4bce806d011a00349ca96950542005c0568513014600440259365304e1abc23f80130bd9004601d8011018d003e002800b02b6001cbce807101320234b4a85130a2e003c043846d1219003e3df8421005e188c3ce800e8027001400480f509f24404bde914b2ede4dda008c6ad0ec9003e0028009003a110c27c879b01ea00e40139101276a230c46088cb115a23b443c800f1a5a353c6a38d5107d6127c6a4964b1a6d003e002800901ea13e4bde8fa71d9e1cea005c0130016108c007919500b246340238293200e44f400b803f0b6200448ce833f004a2b4a008c423282d003e0078013001600140048d330be23f4c0088e692a4d004e216800a802300140048ae9003a63f432b861e801f02dc005c00f00160044002919500121be2008c009001e002c02c919501ba1c2c19f80ab212e12e400d400b800a07d41338009003a002c2218ae91a66026432c87d5108a4cb43f888ef00223f4c0028009003a196402886ef0ce10046002800917ca2ba42d7801d08863f4c028816f2579002e002800f26a2640c38581f50012002c04c807100da386c78c8e3d0bfe153400985090021004e0028bdb02c23f5c7c48bd900f655da008c00500ce011c12e833f08ba00943a091a680170014007870b0012002c008896d08ca1144234840d0066032c1db40118e160024033846508d207ea005c005001e002438586df03ea1c3c009896d0d9e0054150801101160cf46df809b0d2e02fc0054015808e0cec04d84348027003c0fa870f32061c2c01a806704f664d4009400f802a10bc15080370676003c010825f001a13e4210803101320014004802a8063001400b909701ba00c400480c3007e462c8bc87750382517c00181af22a900de007800d00dd008606e86df084210548cc83fb2319003e00284f90012007412a800503ea002401b8021013201b4050800e804300dc21782a108d613e40fa80350842008201ac005001200d400e4021800a1c0437e833b001a09e413d80af31d617fc010821104120864112862103e2070c2ae80c5016a29aa01bc511084200ba01ace1b1e3238f43d38050805f0034020401b800a069c5f04015800a000c0244005802a10c40024015802a03540ab8015000a108c216801b07fa273c6fc806900ce128c01a401b800a10b4211801a802b056c00280b7002a096c19197bb006e030200ac0051cb600542118157328e00fc006805b00d2019c053805705ed00560ad80050846055c06e805f00ee10b4ca3803d095d00160029363002a64340024015805e0054022842f008e00140ab8485270e0f64b80846f010a651c3c3878501de36fc6158063009e1a6c205402f800a055c00a8047085e023cad483412e02643404e89b90df6018464780650122172490d80b0802b055c04e8015000a56a40004015854a11ba009c04726ad004602e806900020a8421784bd00cd00160098005002a00bc00683fd01ae1c2c387833f00220002017c01301aa00ba020d16f068900be00980d702ae027400a8005328e0d2c1a085cf00021aacc2e83a3010a4afc066832d0175006e02e80d900cd005600980d50a09004e002851700261c2c19f80050026121428b82a10219004e002851732560432002c0130002096c00a8005002600041508157322e00ba00ac0d3000a004c000825b054201d421780d704ce01e402e80670dde05a460a8c2f07ba2cd2009c15b000a5e1401b400581a6005406b8005001a055c168803f002601e404a89cf00ce00043778099019e2e2c2bb82a900ea109420c806900860e3cae1805501d2236446e84570fda4b7c473804110c64abc47a9492802b001400680d302ae5e14054812901a201e403386ef083e078404f8014800b034c00280d702ae004c02e8001054210bc0478067012e032425e839700d1004e2e380b90139001606981572f0a063405984f9085e0274002806b002609842c78189003602e403f401b81123284c05914b20d9004e0ab80d32f0a063405984f9085e001404e841f05fa004c1a5801b010601ca059d78502ae063c06899470682005408980b281b3) (q (ReplayFast.packedGroup 4 0x24c32c83bf0426010c018850d02121ecc02a805726c65c042cc806f0092009403480230aa21c640cd835513ea22fc4608203285618cc40186b90d7a1b849e68441022a047c3f180188003000cad480010012001c001801f2e0200140208021007a1ecc00e400580060024007800d003e0f5c10380110126014c05282a300da028c030800300124d8c037801f00164654035979900090046004801f00c2000c0038009001a0f643c487850f0e0f5c10487a7001e007c8ca8051002601aa007c0070006002400f970109f2003c0208021007a1ecc00d400f8006002400f800d26c601bc1eb82070022024c02980a5054601b4051800f00160014bcc80148017002400583ad006500460018007001200341ec87890f0a1e1c1eb82090f4e13e400f936300de5c04014805100220054009c0030012001c9b1806f04be005c2cc865f015e004c22690ab00590056004973d0029007ec868002801f00240079799004d00360018009001a01dc1ec878707ae0824c8680670f8a017a00ec50d00374edc0288093007d003621685750001002e0048007005600bc019801103be00d2003c00900390016009802705e60112001c0050006007c0018009008e00140338059000e019420c8f4300c5001e002800301bd00160018005009a00342178005272a) (ReplayFast.packedGroup 0 0x195a9001200040278003000e0024000801f00f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38932 : (runProg 6 (evenMask 217) (s38932,get4 s38932 0) p38932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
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
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h88 h90 h92 h94 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z6761,(R u1 Z3 1)⟩,⟨(R u15 Z736 15),(R Z4232 u20 20),Z7629,(R u15 Z736 15)⟩,⟨(R Z1788 u36 36),(R Z4983 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2683 100),(R Z5751 u120 120),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z175,Z3635,Z7043,Z175⟩,⟨Z961,Z4350,Z7817,Z961⟩,⟨(R Z2002 u40 40),(R Z5130 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R Z7233 u92 92),(R u1 Z426 1)⟩,⟨Z1141,(R Z4700 u120 120),Z1141,Z1141⟩,⟨Z2248,(R (R Z5290 u20 20) u103 103),Z2248,Z2248⟩,⟨Z3109,(R (R Z6361 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z602,(R Z4055 u20 20),(R (R Z7496 u24 24) u88 88),Z602⟩,⟨Z1452,(R Z4811 u72 72),Z1452,Z1452⟩,⟨(R u49 Z2522 49),Z5442,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3245 63),Z6558,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R Z6834 u94 94),(R u65 Z28 65)⟩,⟨Z758,(R Z4250 u20 20),(R Z7679 u92 92),Z758⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5044 u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2738 113),(R Z5865 u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R (R Z7090 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4440 u103 103),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u42 Z2137 42),Z5186,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2976,Z6172,Z2976,Z2976⟩⟩,⟨⟨(R u42 Z472 42),Z3884,Z7264,(R u42 Z472 42)⟩,⟨Z1254,(R Z4735 u72 72),Z1254,Z1254⟩,⟨Z2313,Z5316,Z2313,Z2313⟩,⟨(R u63 Z3139 63),(R (R Z6386 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4106 u112 112),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u15 Z631 15)⟩,⟨Z1499,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2539 113),(R Z5486 u103 103),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3263 127),Z6607,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3539,Z6902,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4272,(R Z7726 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5068 u20 20),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),Z5995,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3759,Z7131,(R u102 Z283 102)⟩,⟨Z1064,(R Z4502 u120 120),Z1064,Z1064⟩,⟨(R u42 Z2153 42),(R Z5207 u20 20),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3025 63),Z6216,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3980 u72 72),(R (R Z7310 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),(R Z4757 u72 72),(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u42 Z2349 42),Z5361,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3194,Z6444,Z3194,Z3194⟩⟩,⟨⟨Z688,Z4130,(R (R Z7531 u24 24) u88 88),Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4924 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2571 113),(R Z5604 u112 112),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,Z6667,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3587,(R (R Z6956 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u90 Z907 90),Z4311,Z7759,(R u90 Z907 90)⟩,⟨(R u102 Z1959 102),Z5089,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2826 63),(R (R Z6047 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3800,(R (R Z7205 u24 24) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1094,Z4552,Z1094,Z1094⟩,⟨Z2217,(R Z5246 u20 20),Z2217,Z2217⟩,⟨Z3075,(R (R Z6294 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z573,(R Z4008 u72 72),(R (R Z7407 u24 24) u88 88),Z573⟩,⟨Z1367,(R Z4786 u72 72),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5407,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,(R Z6527 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z715,Z4188,(R (R Z7559 u24 24) u88 88),Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4948 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z5661,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,Z6712,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R (R (R Z6795 u24 24) u88 88) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R (R Z4238 u20 20) u112 112),(R (R Z7640 u92 92) u94 94),(R u79 Z743 79)⟩,⟨(R u100 Z1801 100),Z4991,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2693 100),(R (R Z5828 u103 103) u112 112),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3644,(R (R Z7054 u24 24) u88 88),(R u100 Z182 100)⟩,⟨Z965,(R Z4355 u112 112),Z7837,Z965⟩,⟨(R u42 Z2087 42),Z5136,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2946 113),Z6132,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7238 u94 94),(R u65 Z441 65)⟩,⟨(R Z1153 u24 24),(R (R Z4710 u112 112) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2255 42),(R Z5301 u20 20),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3120 u92 92),(R (R Z6366 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z612 u92 92),Z4060,(R (R Z7500 u24 24) u88 88),(R Z612 u92 92)⟩,⟨Z1467,(R Z4832 u72 72),Z1467,Z1467⟩,⟨(R u113 Z2527 113),(R Z5451 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),Z6564,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z6847,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4254,(R Z7691 u94 94),(R u15 Z762 15)⟩,⟨(R u100 Z1859 100),(R (R Z5051 u112 112) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2745 113),(R Z5871 u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R (R Z7094 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1027,(R Z4460 u120 120),Z1027,Z1027⟩,⟨(R u42 Z2141 42),(R Z5191 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2992,(R Z6191 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u90 Z488 90),Z3914,Z7281,(R u90 Z488 90)⟩,⟨Z1261,(R Z4740 u72 72),Z1261,Z1261⟩,⟨Z2319,Z5326,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z6391 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4114,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u79 Z646 79)⟩,⟨Z1508,Z4905,Z1508,Z1508⟩,⟨(R u49 Z2543 49),(R (R Z5503 u112 112) u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z6615,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z6907,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4296,Z7733,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5072 u20 20),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2797,Z6008,Z2797,Z2797⟩⟩,⟨⟨(R u102 Z293 102),Z3763,Z7158,(R u102 Z293 102)⟩,⟨Z1071,Z4512,Z1071,Z1071⟩,⟨(R u42 Z2157 42),(R (R Z5214 u20 20) u103 103),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u63 Z3037 63),Z6227,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3984 u20 20) u72 72),(R (R Z7319 u24 24) u88 88),(R u79 Z539 79)⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z4768 u20 20) u72 72),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u42 Z2355 42),Z5368,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3198,(R Z6460 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z692,Z4144,(R (R Z7537 u24 24) u88 88),Z692⟩,⟨Z1606,(R Z4931 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z5630 u103 103),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z6672,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R (R Z6971 u92 92) u94 94),(R u65 Z126 65)⟩,⟨Z934,Z4319,Z7763,Z934⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5096,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2860,Z6064,Z2860,Z2860⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3816,(R (R Z7210 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1100 u24 24),(R (R Z4636 u103 103) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2229,(R (R Z5255 u20 20) u120 120),Z2229,Z2229⟩,⟨Z3086,Z6326,Z3086,Z3086⟩⟩,⟨⟨Z581,(R Z4030 u72 72),(R (R Z7423 u92 92) u94 94),Z581⟩,⟨(R Z1389 u92 92),(R Z4793 u72 72),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5412 u112 112) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u94 94),Z6536,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4192 u20 20),(R (R Z7563 u24 24) u88 88),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4953,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z5703 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R Z6719 u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R Z6801 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R (R Z4242 u20 20) u120 120),(R Z7647 u92 92),(R u79 Z747 79)⟩,⟨(R u100 Z1847 100),(R Z5008 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2706 49),(R (R Z5834 u103 103) u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3663,Z7077,Z194⟩,⟨Z999,(R Z4359 u120 120),Z7844,Z999⟩,⟨Z2102,(R Z5144 u112 112),Z2102,Z2102⟩,⟨(R u113 Z2955 113),Z6148,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R Z7247 u94 94),(R u65 Z450 65)⟩,⟨Z1168,(R Z4718 u112 112),Z1168,Z1168⟩,⟨(R u100 Z2276 100),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3124,(R (R Z6371 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z616 u92 92),Z4072,(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z616 u92 92)⟩,⟨Z1473,(R Z4848 u72 72),Z1473,Z1473⟩,⟨(R u113 Z2531 113),Z5458,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z6580,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,Z6873,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4264,(R Z7696 u94 94),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5055 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2757,Z5962,Z2757,Z2757⟩⟩,⟨⟨Z247,Z3722,(R Z7112 u92 92),Z247⟩,⟨Z1048,Z4468,Z1048,Z1048⟩,⟨(R u42 Z2145 42),(R Z5196 u20 20),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u90 Z3004 90),Z6198,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z499 90),Z3950,Z7285,(R u90 Z499 90)⟩,⟨(R u90 Z1267 90),(R (R Z4747 u72 72) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2328,(R Z5349 u120 120),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4122 u20 20),(R (R Z7522 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1515,Z4910,Z1515,Z1515⟩,⟨(R u49 Z2547 49),(R Z5507 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z6624,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R Z6935 u94 94),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4300 u112 112),Z7739,(R (R Z885 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5077,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2806,Z6019,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3769,Z7166,(R u15 Z305 15)⟩,⟨Z1076,(R Z4538 u112 112),Z1076,Z1076⟩,⟨Z2189,(R Z5220 u20 20),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z6240 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3988 u72 72),Z7389,(R u79 Z550 79)⟩,⟨Z1344,(R (R Z4773 u20 20) u72 72),Z1344,Z1344⟩,⟨Z2364,Z5372,Z2364,Z2364⟩,⟨Z3202,(R Z6496 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z696,Z4168,(R (R Z7544 u24 24) u88 88),Z696⟩,⟨Z1629,(R Z4935 u20 20),Z1629,Z1629⟩,⟨Z2594,(R Z5649 u112 112),Z2594,Z2594⟩,⟨Z3326,Z6684,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R Z6990 u94 94),(R u65 Z130 65)⟩,⟨(R Z941 u20 20),Z4323,Z7783,(R Z941 u20 20)⟩,⟨(R u102 Z1967 102),Z5100,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6084,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3828,(R (R Z7214 u24 24) u88 88),Z406⟩,⟨Z1121,Z4676,Z1121,Z1121⟩,⟨Z2237,(R Z5262 u20 20),Z2237,Z2237⟩,⟨Z3092,Z6344,Z3092,Z3092⟩⟩,⟨⟨Z587,(R (R Z4038 u72 72) u120 120),Z7475,Z587⟩,⟨Z1400,(R Z4797 u72 72),Z1400,Z1400⟩,⟨(R Z2478 u40 40),(R Z5416 u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),Z6547,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4205 u20 20),(R Z7572 u92 92),(R u15 Z727 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4960,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,(R Z5730 u103 103),Z2647,Z2647⟩,⟨Z3397,(R (R Z6734 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z6812,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z4246 u20 20),(R Z7655 u92 92),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5032 u103 103) u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2727 113),(R Z5858 u112 112),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3670,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u1 Z211 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4366,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2131 u106 106),(R (R Z5168 u103 103) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,Z6158,Z2965,Z2965⟩⟩,⟨⟨Z460,Z3880,Z7254,Z460⟩,⟨(R Z1179 u88 88),(R Z4728 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z5311 u20 20) u120 120),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R (R Z6381 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4092 u103 103),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u15 Z620 15)⟩,⟨(R Z1494 u94 94),(R Z4857 u72 72),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),Z5462,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z6590,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R (R Z6887 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4268,(R Z7720 u94 94),(R u79 Z787 79)⟩,⟨Z1885,(R Z5060 u20 20),Z1885,Z1885⟩,⟨(R Z2776 u38 38),Z5980,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3735,(R Z7122 u94 94),(R Z270 u38 38)⟩,⟨Z1057,Z4492,Z1057,Z1057⟩,⟨(R u42 Z2149 42),(R Z5203 u20 20),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3018,Z6204,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),Z3966,Z7292,(R u15 Z513 15)⟩,⟨(R u90 Z1322 90),(R (R Z4751 u20 20) u72 72),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2344,(R Z5355 u103 103),Z2344,Z2344⟩,⟨Z3177,Z6412,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4126,(R (R Z7527 u24 24) u88 88),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4919,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z5595 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),Z6658,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R (R Z6949 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z889 u26 26),(R Z4304 u120 120),Z7754,(R Z889 u26 26)⟩,⟨(R u102 Z1955 102),(R Z5084 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2815 63),Z6036,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3793,Z7183,(R u15 Z317 15)⟩,⟨Z1084,Z4548,Z1084,Z1084⟩,⟨Z2210,(R (R Z5239 u20 20) u103 103),Z2210,Z2210⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4000 u72 72),(R (R Z7401 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1357,(R (R (R Z4781 u20 20) u72 72) u120 120),Z1357,Z1357⟩,⟨Z2384,(R Z5395 u103 103),Z2384,Z2384⟩,⟨Z3211,(R Z6515 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z706,(R Z4178 u120 120),(R (R Z7555 u24 24) u88 88),Z706⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z4940,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2609 49),(R Z5655 u103 103),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,Z6700,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3619,Z7027,Z152⟩,⟨Z951,Z4327,Z7796,Z951⟩,⟨(R u102 Z1975 102),(R Z5119 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2921 49),Z6103,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R (R Z7227 u92 92) u94 94),(R u1 Z415 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4686,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2242,(R Z5266 u20 20),Z2242,Z2242⟩,⟨Z3097,(R (R (R Z6356 u24 24) u88 88) u92 92),Z3097,Z3097⟩⟩,⟨⟨Z591,(R Z4046 u72 72),(R (R (R Z7489 u24 24) u88 88) u92 92),Z591⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4802 u72 72),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),(R Z5435 u103 103),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z6552,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4210 u20 20),Z7596,(R u15 Z732 15)⟩,⟨Z1765,Z4964,Z1765,Z1765⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5747 u112 112) u120 120),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3420,Z6754,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R (R Z6779 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z739 15),(R Z4234 u20 20),(R (R Z7633 u92 92) u94 94),(R u15 Z739 15)⟩,⟨(R Z1789 u36 36),(R Z4987 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2687 100),Z5752,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3639,Z7047,(R u100 Z176 100)⟩,⟨Z962,Z4352,Z7833,Z962⟩,⟨Z2083,Z5133,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R Z7234 u92 92),(R u65 Z434 65)⟩,⟨Z1142,Z4704,Z1142,Z1142⟩,⟨Z2249,(R (R Z5291 u20 20) u103 103),Z2249,Z2249⟩,⟨Z3111,(R (R Z6362 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨Z604,(R Z4056 u20 20),(R (R Z7497 u24 24) u88 88),Z604⟩,⟨Z1456,(R Z4812 u72 72),Z1456,Z1456⟩,⟨(R u49 Z2524 49),Z5443,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),Z6559,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z6835 u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z4251 u20 20),(R Z7681 u92 92),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5045,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2739 113),Z5868,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3701,(R (R Z7091 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1023,Z4448,Z1023,Z1023⟩,⟨(R u42 Z2138 42),(R (R Z5187 u112 112) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u42 Z2977 42),(R (R Z6178 u24 24) u88 88),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u42 Z474 42),Z3885,Z7267,(R u42 Z474 42)⟩,⟨(R Z1256 u26 26),(R Z4736 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2315,(R Z5323 u112 112),Z2315,Z2315⟩,⟨(R u63 Z3140 63),(R (R Z6387 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4108 u112 112),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u15 Z632 15)⟩,⟨Z1502,(R (R Z4900 u72 72) u112 112),Z1502,Z1502⟩,⟨(R u113 Z2540 113),(R Z5487 u103 103),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,Z6608,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R (R Z6903 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4284 u103 103),(R Z7727 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5069 u20 20) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2788,Z5996,Z2788,Z2788⟩⟩,⟨⟨Z290,Z3760,Z7132,Z290⟩,⟨Z1065,(R Z4504 u120 120),Z1065,Z1065⟩,⟨(R u42 Z2154 42),(R Z5209 u20 20),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3030 63),Z6219,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z3981 u20 20) u72 72),(R (R Z7311 u24 24) u88 88),(R u15 Z525 15)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R Z4760 u72 72) u103 103),(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨Z2351,Z5362,Z2351,Z2351⟩,⟨Z3195,Z6448,Z3195,Z3195⟩⟩,⟨⟨Z689,Z4132,(R (R Z7533 u24 24) u88 88),Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4925 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5605 u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z6957 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u90 Z908 90),Z4312,Z7760,(R u90 Z908 90)⟩,⟨(R u102 Z1960 102),Z5090,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2847 127),(R (R Z6048 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3810,(R (R Z7206 u24 24) u88 88),Z354⟩,⟨Z1095,(R Z4628 u103 103),Z1095,Z1095⟩,⟨Z2218,(R Z5247 u20 20),Z2218,Z2218⟩,⟨Z3079,(R (R Z6296 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z574,(R (R Z4018 u72 72) u103 103),(R (R Z7408 u24 24) u88 88),Z574⟩,⟨Z1381,(R Z4787 u72 72),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5408 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,(R Z6528 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R Z718 u94 94),(R Z4189 u20 20),(R (R Z7560 u24 24) u88 88),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4949 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z5662,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,Z6713,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R (R Z6796 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R (R Z4239 u20 20) u112 112),(R (R Z7641 u92 92) u94 94),(R u79 Z744 79)⟩,⟨(R Z1817 u103 103),Z5000,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2695 u120 120),(R Z5831 u103 103),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u100 Z183 100),Z3645,Z7058,(R u100 Z183 100)⟩,⟨Z966,(R Z4356 u112 112),Z7839,Z966⟩,⟨(R u42 Z2089 42),Z5137,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2947 113),Z6135,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3869,(R Z7243 u94 94),(R u65 Z446 65)⟩,⟨(R Z1154 u24 24),(R (R Z4712 u112 112) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2258 42),(R (R Z5303 u20 20) u112 112),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3121 u92 92),(R (R Z6367 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z613,Z4062,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),Z613⟩,⟨Z1468,(R Z4836 u72 72),Z1468,Z1468⟩,⟨(R u113 Z2528 113),Z5452,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),Z6566,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z6855,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4255,(R Z7692 u94 94),(R u15 Z763 15)⟩,⟨(R u100 Z1860 100),(R Z5052 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2750,(R Z5872 u120 120),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3718,Z7101,(R u65 Z238 65)⟩,⟨Z1037,Z4462,Z1037,Z1037⟩,⟨(R u42 Z2142 42),Z5192,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u90 Z2995 90),Z6194,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z491 90),Z3922,Z7282,(R u90 Z491 90)⟩,⟨(R u90 Z1262 90),(R (R Z4743 u72 72) u103 103),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2321,Z5340,Z2321,Z2321⟩,⟨(R u127 Z3153 127),(R (R Z6392 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4116,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u79 Z647 79)⟩,⟨Z1509,Z4906,Z1509,Z1509⟩,⟨(R u49 Z2544 49),(R Z5504 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z6616,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,Z6912,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4297 u112 112),Z7735,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),Z5073,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2798 102),Z6011,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z294 u72 72),Z3764,Z7159,(R Z294 u72 72)⟩,⟨Z1072,(R Z4524 u103 103),Z1072,Z1072⟩,⟨(R u42 Z2158 42),(R Z5217 u20 20),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3045 127),Z6228,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3985 u72 72),Z7356,(R u79 Z543 79)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R Z4769 u20 20) u72 72),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨Z2358,(R Z5369 u112 112),Z2358,Z2358⟩,⟨Z3199,(R Z6472 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z693,Z4146,(R (R Z7538 u24 24) u88 88),Z693⟩,⟨Z1618,(R Z4932 u20 20),Z1618,Z1618⟩,⟨(R u113 Z2576 113),(R Z5631 u103 103),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3323,Z6675,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R Z6972 u92 92),(R u65 Z127 65)⟩,⟨Z935,Z4320,Z7765,Z935⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5097,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2870,Z6068,Z2870,Z2870⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3817,(R (R Z7211 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1108,(R (R Z4640 u103 103) u120 120),Z1108,Z1108⟩,⟨Z2230,(R Z5256 u20 20),Z2230,Z2230⟩,⟨Z3087,Z6328,Z3087,Z3087⟩⟩,⟨⟨Z582,(R Z4032 u72 72),(R Z7429 u92 92),Z582⟩,⟨(R Z1390 u92 92),(R Z4794 u72 72),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2475 u40 40),(R Z5413 u112 112),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3228 u94 94),Z6539,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4196 u20 20),(R (R Z7564 u24 24) u88 88),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5704 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,Z6721,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R Z6802 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R Z4243 u20 20) u120 120),(R Z7648 u92 92),(R u79 Z748 79)⟩,⟨(R u100 Z1848 100),(R Z5009 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),(R Z5837 u103 103),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3665,Z7081,(R u1 Z199 1)⟩,⟨Z1000,(R Z4360 u120 120),Z7845,Z1000⟩,⟨Z2109,(R Z5145 u120 120),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6151,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,Z7251,(R u65 Z452 65)⟩,⟨Z1171,(R Z4720 u112 112),Z1171,Z1171⟩,⟨(R u100 Z2277 100),(R (R Z5308 u20 20) u112 112),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3125 63),(R (R Z6372 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4076,(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z617 u92 92)⟩,⟨Z1490,(R (R Z4851 u72 72) u103 103),Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z5459,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),Z6584,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,Z6877,(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4265,(R Z7701 u94 94),(R u15 Z767 15)⟩,⟨(R u100 Z1864 100),Z5056,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2764,Z5964,Z2764,Z2764⟩⟩,⟨⟨Z249,Z3729,(R Z7114 u92 92),Z249⟩,⟨Z1051,Z4470,Z1051,Z1051⟩,⟨(R u42 Z2146 42),(R Z5197 u20 20),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u90 Z3006 90),Z6199,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z502 90),Z3954,Z7286,(R u90 Z502 90)⟩,⟨(R u90 Z1268 90),(R (R Z4748 u72 72) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2339,Z5350,Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R (R Z6399 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4123 u20 20),(R (R Z7523 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1516,(R Z4913 u103 103),Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z5508,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),Z6628,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R (R Z6946 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4301 u120 120),Z7740,(R (R Z886 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5080 u103 103),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2808 63),Z6024,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,Z7168,(R u15 Z308 15)⟩,⟨Z1081,(R Z4540 u112 112),Z1081,Z1081⟩,⟨Z2191,(R Z5221 u20 20),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6248 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3990 u72 72),(R (R Z7398 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1349,(R (R (R Z4776 u20 20) u72 72) u103 103),Z1349,Z1349⟩,⟨(R u42 Z2367 42),(R Z5392 u103 103),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3203,(R Z6503 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z697,Z4172,(R (R Z7545 u24 24) u88 88),Z697⟩,⟨(R Z1630 u24 24),(R Z4936 u20 20),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),(R Z5650 u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,Z6688,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z6992,Z139⟩,⟨Z948,Z4324,Z7786,Z948⟩,⟨(R u102 Z1968 102),Z5101,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6087,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3829,(R Z7216 u94 94),(R u1 Z408 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4678 u112 112),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2238,(R Z5263 u20 20),Z2238,Z2238⟩,⟨Z3094,(R (R Z6350 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z588,(R (R Z4040 u72 72) u120 120),Z7478,Z588⟩,⟨Z1401,(R Z4798 u72 72),Z1401,Z1401⟩,⟨(R Z2479 u40 40),Z5417,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),Z6548,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4206 u20 20),(R Z7578 u94 94),(R u15 Z728 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z4961,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2652,(R Z5731 u103 103),Z2652,Z2652⟩,⟨Z3399,(R Z6737 u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z6813,(R u65 Z25 65)⟩,⟨(R u79 Z752 79),(R Z4247 u20 20),(R Z7673 u92 92),(R u79 Z752 79)⟩,⟨(R u100 Z1852 100),(R Z5034 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2731 113),(R Z5859 u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R (R Z7085 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4368,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2133 u106 106),(R Z5170 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,Z6163,Z2966,Z2966⟩⟩,⟨⟨(R u42 Z463 42),Z3881,Z7255,(R u42 Z463 42)⟩,⟨(R Z1180 u88 88),Z4732,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z5312 u20 20),Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R (R Z6382 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4098,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u15 Z621 15)⟩,⟨(R Z1495 u94 94),(R Z4858 u72 72),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),Z5463,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z6591,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R Z6889 u92 92),(R u1 Z42 1)⟩,⟨(R u79 Z790 79),Z4269,(R Z7722 u94 94),(R u79 Z790 79)⟩,⟨Z1886,(R Z5061 u20 20),Z1886,Z1886⟩,⟨(R Z2777 u38 38),Z5991,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3739,(R Z7123 u94 94),(R Z272 u38 38)⟩,⟨Z1058,Z4496,Z1058,Z1058⟩,⟨(R u42 Z2150 42),(R (R Z5204 u20 20) u112 112),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3019 63),Z6212,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3974 u72 72),(R (R Z7293 u24 24) u88 88),(R u15 Z517 15)⟩,⟨(R u90 Z1323 90),(R Z4752 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2345,Z5357,Z2345,Z2345⟩,⟨Z3182,Z6428,Z3182,Z3182⟩⟩,⟨⟨Z671,Z4127,(R (R Z7528 u24 24) u88 88),Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4920,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z5596,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),Z6659,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R (R Z6950 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u90 Z901 90),Z4305,Z7755,(R u90 Z901 90)⟩,⟨(R u102 Z1956 102),(R Z5085 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2820 63),Z6040,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R (R Z7188 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1085,Z4549,Z1085,Z1085⟩,⟨Z2211,(R (R Z5243 u20 20) u112 112),Z2211,Z2211⟩,⟨(R u127 Z3063 127),Z6276,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,(R Z4002 u72 72),(R (R Z7402 u24 24) u88 88),Z565⟩,⟨Z1363,(R (R Z4782 u20 20) u72 72),Z1363,Z1363⟩,⟨(R u102 Z2394 102),(R Z5404 u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R Z6519 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z708,(R Z4180 u120 120),(R (R Z7556 u24 24) u88 88),Z708⟩,⟨(R (R Z1656 u88 88) u94 94),Z4941,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2610 49),Z5658,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3353,Z6702,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3620,Z7032,(R (R Z164 u20 20) u36 36)⟩,⟨Z952,Z4328,Z7804,Z952⟩,⟨Z1989,(R Z5123 u112 112),Z1989,Z1989⟩,⟨(R u49 Z2926 49),Z6104,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3854,(R Z7228 u92 92),(R u1 Z420 1)⟩,⟨(R Z1127 u94 94),Z4688,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u42 Z2243 42),(R Z5267 u20 20),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3099,(R (R (R Z6358 u24 24) u88 88) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z593,(R Z4048 u72 72),(R (R (R Z7490 u24 24) u88 88) u94 94),Z593⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4807 u72 72),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),(R Z5439 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z6554,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4211 u20 20),Z7599,(R u15 Z733 15)⟩,⟨Z1782,Z4965,Z1782,Z1782⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5748 u112 112),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3432,Z6755,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,Z6788,(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R Z4236 u20 20),(R (R Z7638 u92 92) u94 94),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),(R Z4988 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2688,(R Z5823 u103 103),Z2688,Z2688⟩⟩,⟨⟨(R u100 Z177 100),Z3641,Z7048,(R u100 Z177 100)⟩,⟨Z963,(R Z4353 u112 112),Z7834,Z963⟩,⟨(R u42 Z2084 42),(R Z5134 u112 112),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2940 113),Z6130,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R Z7235 u92 92),(R u65 Z437 65)⟩,⟨(R Z1150 u24 24),Z4706,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2252,(R (R Z5299 u20 20) u112 112),Z2252,Z2252⟩,⟨Z3118,(R (R Z6363 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z606,Z4057,(R (R Z7498 u24 24) u88 88),Z606⟩,⟨Z1464,(R Z4826 u72 72),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z5446 u103 103),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z6562,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z6842,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z4252 u20 20),(R Z7684 u92 92),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5046,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2743 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R (R Z7092 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1025,Z4452,Z1025,Z1025⟩,⟨(R u42 Z2139 42),(R Z5188 u112 112),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u42 Z2979 42),Z6184,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R Z480 u26 26),Z3886,Z7278,(R Z480 u26 26)⟩,⟨(R Z1259 u26 26),(R Z4738 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2317,(R Z5324 u120 120),Z2317,Z2317⟩,⟨Z3149,(R (R Z6388 u24 24) u88 88),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z634 15),(R Z4110 u120 120),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u15 Z634 15)⟩,⟨Z1503,(R Z4903 u72 72),Z1503,Z1503⟩,⟨Z2541,(R Z5495 u112 112),Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z6611,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R Z6905 u92 92),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4292,(R Z7728 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5070 u20 20) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2789 102),Z5999,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3761,Z7133,(R u102 Z291 102)⟩,⟨Z1069,Z4508,Z1069,Z1069⟩,⟨(R u42 Z2155 42),(R Z5210 u20 20),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3031 63),Z6220,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z3982 u20 20) u72 72),(R (R Z7315 u24 24) u88 88),(R u15 Z530 15)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z4764 u72 72) u112 112),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨Z2352,(R Z5365 u103 103),Z2352,Z2352⟩,⟨Z3196,(R Z6455 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z690,Z4140,(R (R Z7534 u24 24) u88 88),Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4926 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z5607,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3319,Z6669,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R (R Z6958 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z913,Z4317,Z7761,Z913⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5091,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2850 127),Z6062,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z364,Z3811,(R (R Z7207 u24 24) u88 88),Z364⟩,⟨Z1096,(R Z4632 u103 103),Z1096,Z1096⟩,⟨Z2219,(R (R Z5250 u20 20) u103 103),Z2219,Z2219⟩,⟨Z3080,Z6311,Z3080,Z3080⟩⟩,⟨⟨Z579,(R (R Z4020 u72 72) u103 103),(R (R Z7409 u24 24) u88 88),Z579⟩,⟨Z1382,(R Z4788 u72 72),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5409 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u94 94),(R Z6532 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z719,(R Z4190 u20 20),(R (R Z7561 u24 24) u88 88),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4950,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z5683 u103 103) u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,Z6714,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R (R Z6798 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R (R Z4240 u20 20) u112 112),(R (R Z7642 u92 92) u94 94),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5001,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2700,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2700,Z2700⟩⟩,⟨⟨(R u100 Z187 100),Z3649,Z7062,(R u100 Z187 100)⟩,⟨Z967,(R Z4357 u120 120),Z7840,Z967⟩,⟨(R u42 Z2090 42),(R Z5140 u103 103),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2952 113),Z6136,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R Z7244 u94 94),(R u65 Z447 65)⟩,⟨Z1155,(R Z4714 u112 112),Z1155,Z1155⟩,⟨Z2261,(R (R Z5304 u20 20) u120 120),Z2261,Z2261⟩,⟨(R Z3122 u92 92),(R (R Z6368 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z614 u92 92),Z4064,(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z614 u92 92)⟩,⟨Z1470,(R Z4837 u72 72),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z5453,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),Z6568,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z6870,Z35⟩,⟨(R u15 Z764 15),Z4256,(R Z7693 u94 94),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5053 u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2753,Z5956,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z7106,(R u65 Z239 65)⟩,⟨Z1038,Z4464,Z1038,Z1038⟩,⟨(R u42 Z2143 42),(R Z5193 u20 20),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u90 Z2998 90),Z6195,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z496,Z3926,Z7283,Z496⟩,⟨(R u90 Z1264 90),(R Z4745 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,Z5341,Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R (R Z6394 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4120,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u79 Z648 79)⟩,⟨Z1510,Z4908,Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R Z5505 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z6619,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R Z6921 u94 94),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4298 u112 112),Z7736,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1907 102),Z5075,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2799 102),Z6015,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z300,Z3765,Z7162,Z300⟩,⟨Z1074,Z4532,Z1074,Z1074⟩,⟨(R u42 Z2159 42),(R (R Z5218 u20 20) u112 112),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3049 127),Z6232,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z3986 u72 72),Z7357,(R u79 Z544 79)⟩,⟨Z1341,(R (R Z4771 u20 20) u72 72),Z1341,Z1341⟩,⟨(R u42 Z2360 42),(R Z5370 u120 120),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3200,(R Z6482 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z694,Z4148,(R (R Z7541 u24 24) u88 88),Z694⟩,⟨(R Z1627 u24 24),(R (R Z4933 u20 20) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2577 113),(R Z5639 u112 112),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3324,Z6676,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R Z6977 u92 92),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),Z4321,Z7767,(R Z939 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5098 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6080,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3823,(R (R Z7212 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1109,(R Z4644 u103 103),Z1109,Z1109⟩,⟨Z2231,(R Z5257 u20 20),Z2231,Z2231⟩,⟨Z3089,Z6336,Z3089,Z3089⟩⟩,⟨⟨Z584,(R (R Z4034 u72 72) u112 112),Z7452,Z584⟩,⟨(R Z1392 u92 92),(R (R Z4795 u72 72) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2476 u40 40),(R Z5414 u112 112),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3229 u94 94),Z6540,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4202 u20 20),(R (R Z7565 u24 24) u88 88),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4955,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5706 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,Z6726,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z6804 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),(R (R Z4244 u20 20) u120 120),(R Z7650 u92 92),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5010,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2717 49),Z5856,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3666,(R (R Z7082 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1006,Z4362,Z7847,Z1006⟩,⟨Z2121,Z5146,Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6152,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z3878,Z7252,Z455⟩,⟨(R Z1176 u88 88),(R Z4722 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2278,(R (R Z5309 u20 20) u112 112),Z2278,Z2278⟩,⟨(R u63 Z3126 63),(R (R Z6378 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,Z4078,(R (R (R Z7507 u24 24) u88 88) u92 92),Z618⟩,⟨Z1491,(R (R Z4855 u72 72) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z5460 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z6587,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,Z6880,(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4266,(R Z7718 u94 94),(R u15 Z768 15)⟩,⟨(R u100 Z1868 100),(R Z5057 u20 20),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2766,(R (R Z5974 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z258,Z3732,(R Z7117 u92 92),Z258⟩,⟨Z1052,Z4472,Z1052,Z1052⟩,⟨(R u42 Z2147 42),(R (R Z5200 u20 20) u103 103),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u90 Z3009 90),Z6200,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z507 u106 106),(R Z3958 u112 112),Z7289,(R Z507 u106 106)⟩,⟨Z1277,(R Z4749 u72 72),Z1277,Z1277⟩,⟨Z2342,Z5351,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R (R Z6400 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4124 u20 20),(R (R Z7525 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1520,(R Z4917 u112 112),Z1520,Z1520⟩,⟨(R u49 Z2549 49),Z5587,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z6654,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z87,Z3572,(R (R (R Z6947 u24 24) u88 88) u92 92),Z87⟩,⟨(R Z887 u20 20),(R Z4302 u120 120),Z7742,(R Z887 u20 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5082,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2811 63),Z6028,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,Z7169,(R u15 Z309 15)⟩,⟨Z1082,(R Z4542 u120 120),Z1082,Z1082⟩,⟨Z2197,(R Z5235 u20 20),Z2197,Z2197⟩,⟨(R u127 Z3057 127),Z6256,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3992 u72 72),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u79 Z555 79)⟩,⟨Z1355,(R (R Z4779 u20 20) u72 72),Z1355,Z1355⟩,⟨(R u102 Z2382 102),(R (R Z5393 u103 103) u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3208,(R Z6510 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z702,(R Z4174 u112 112),(R (R Z7552 u24 24) u88 88),Z702⟩,⟨(R Z1631 u24 24),Z4937,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z5651 u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,Z6695,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7024,Z141⟩,⟨Z949,Z4325,Z7788,Z949⟩,⟨(R u102 Z1969 102),Z5115,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2912,Z6088,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),Z3830,Z7218,(R u1 Z411 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4680 u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2240,(R (R Z5264 u20 20) u112 112),Z2240,Z2240⟩,⟨Z3095,(R (R Z6352 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z589,(R Z4042 u72 72),Z7479,Z589⟩,⟨Z1404,(R Z4800 u72 72),Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z5431,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z6550,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4208 u20 20),(R Z7582 u94 94),(R u15 Z730 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z4962 u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2658,(R Z5743 u112 112),Z2658,Z2658⟩,⟨Z3417,Z6738,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z6814,(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R Z4248 u20 20),(R Z7674 u92 92),(R u79 Z753 79)⟩,⟨(R u100 Z1853 100),(R Z5035 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2732 113),Z5862,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R (R Z7086 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1020 u92 92),Z4424,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2134 u106 106),(R Z5183 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2968 42),Z6164,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u42 Z466 42),Z3882,Z7256,(R u42 Z466 42)⟩,⟨Z1181,(R Z4733 u72 72),Z1181,Z1181⟩,⟨Z2300,Z5314,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R (R Z6383 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4100,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u15 Z622 15)⟩,⟨(R Z1496 u94 94),(R (R (R Z4879 u72 72) u103 103) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z5483 u103 103),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z6595,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z6896,(R u1 Z43 1)⟩,⟨(R (R Z810 u72 72) u112 112),Z4270,(R Z7723 u94 94),(R (R Z810 u72 72) u112 112)⟩,⟨Z1887,(R Z5062 u20 20),Z1887,Z1887⟩,⟨(R Z2778 u38 38),Z5992,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z281,Z3756,(R Z7126 u94 94),Z281⟩,⟨Z1059,(R Z4498 u112 112),Z1059,Z1059⟩,⟨(R u42 Z2151 42),(R (R Z5205 u20 20) u120 120),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3023 63),Z6214,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3976 u72 72),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u15 Z518 15)⟩,⟨(R u90 Z1324 90),(R Z4753 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R Z5359 u112 112),Z2347,Z2347⟩,⟨Z3185,Z6432,Z3185,Z3185⟩⟩,⟨⟨Z676,Z4128,(R (R Z7529 u24 24) u88 88),Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4921 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z5597,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),Z6660,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R (R Z6954 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u90 Z904 90),Z4307,Z7756,(R u90 Z904 90)⟩,⟨(R u102 Z1957 102),Z5086,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2823 63),Z6042,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3795,(R (R (R Z7203 u24 24) u88 88) u92 92),(R u79 Z340 79)⟩,⟨Z1086,Z4550,Z1086,Z1086⟩,⟨Z2212,(R (R Z5244 u20 20) u120 120),Z2212,Z2212⟩,⟨Z3068,Z6280,Z3068,Z3068⟩⟩,⟨⟨Z567,(R Z4004 u72 72),(R (R Z7405 u24 24) u88 88),Z567⟩,⟨Z1364,(R (R Z4783 u20 20) u72 72),Z1364,Z1364⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5405 u120 120),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3215,(R Z6520 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z710,Z4184,(R (R Z7557 u24 24) u88 88),Z710⟩,⟨Z1659,(R Z4944 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z5659 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3355,Z6703,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3632,(R (R Z7039 u24 24) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z953,(R Z4340 u103 103),Z7807,Z953⟩,⟨Z1990,Z5125,Z1990,Z1990⟩,⟨(R u49 Z2927 49),Z6108,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3858,(R Z7229 u92 92),(R u1 Z423 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4692,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u42 Z2245 42),(R (R (R Z5288 u20 20) u103 103) u112 112),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3100,(R (R (R Z6359 u24 24) u88 88) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z595,Z4052,(R (R Z7491 u24 24) u88 88),Z595⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4809 u72 72) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z5440 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z6555,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4212 u20 20),Z7619,(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),Z4979,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2681 100),(R Z5749 u112 112),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3434,Z6758,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R (R (R Z6794 u24 24) u88 88) u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R (R Z4237 u20 20) u112 112),(R (R Z7639 u92 92) u94 94),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),Z4989,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2689 100),(R (R Z5824 u103 103) u112 112),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z181,Z3642,Z7049,Z181⟩,⟨Z964,(R Z4354 u112 112),Z7836,Z964⟩,⟨(R u42 Z2086 42),(R Z5135 u120 120),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u113 Z2943 113),Z6131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R Z7236 u92 92),(R u65 Z440 65)⟩,⟨(R Z1151 u24 24),Z4708,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2254 42),(R (R Z5300 u20 20) u120 120),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3119 u92 92),(R (R Z6364 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z609,Z4059,(R (R Z7499 u24 24) u88 88),Z609⟩,⟨Z1465,(R Z4827 u72 72),Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R Z5450 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),Z6563,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z6844,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),Z4253,(R Z7688 u94 94),(R u15 Z761 15)⟩,⟨(R u100 Z1858 100),(R Z5047 u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2744 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R (R Z7093 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1026,(R Z4456 u112 112),Z1026,Z1026⟩,⟨(R u42 Z2140 42),(R Z5189 u112 112),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u42 Z2982 42),(R Z6186 u92 92),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z486,(R Z3906 u20 20),Z7279,Z486⟩,⟨(R Z1260 u26 26),(R Z4739 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,Z5325,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z6390 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4112 u120 120),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u79 Z645 79)⟩,⟨Z1504,(R Z4904 u20 20),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R Z5499 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z6612,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,(R Z6906 u94 94),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4295,(R Z7731 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,(R Z5071 u20 20),Z1897,Z1897⟩,⟨(R u102 Z2796 102),Z6000,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3762,Z7136,(R u102 Z292 102)⟩,⟨Z1070,Z4510,Z1070,Z1070⟩,⟨(R u42 Z2156 42),(R Z5211 u20 20),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3036 63),Z6222,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3983 u20 20) u72 72),(R (R Z7318 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z4767 u72 72),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u42 Z2354 42),Z5367,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3197,(R Z6456 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z691,Z4142,(R (R Z7535 u24 24) u88 88),Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4929 u20 20) u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z5628 u103 103) u112 112),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3320,Z6670,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R Z6960 u94 94),(R u65 Z118 65)⟩,⟨Z917,Z4318,Z7762,Z917⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5094 u103 103),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6063,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z374 u24 24),Z3813,(R (R Z7209 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R Z1098 u24 24),(R (R Z4634 u103 103) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2223,(R (R Z5254 u20 20) u112 112),Z2223,Z2223⟩,⟨Z3085,Z6312,Z3085,Z3085⟩⟩,⟨⟨Z580,(R Z4028 u72 72),(R (R Z7410 u24 24) u88 88),Z580⟩,⟨(R Z1388 u92 92),(R (R Z4791 u72 72) u103 103),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5411,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u94 94),Z6535,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4191 u20 20),(R (R Z7562 u24 24) u88 88),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4951,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z5697,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R (R Z6717 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R (R Z6800 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),(R (R Z4241 u20 20) u120 120),(R Z7646 u92 92),(R u79 Z746 79)⟩,⟨(R u100 Z1846 100),(R Z5004 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2705 49),(R (R Z5833 u103 103) u112 112),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3661,(R (R Z7068 u24 24) u88 88),(R Z188 u72 72)⟩,⟨Z969,(R Z4358 u120 120),Z7841,Z969⟩,⟨Z2099,Z5143,Z2099,Z2099⟩,⟨(R u113 Z2953 113),Z6139,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3874,(R Z7245 u94 94),(R u65 Z449 65)⟩,⟨Z1167,(R Z4716 u112 112),Z1167,Z1167⟩,⟨(R Z2267 u36 36),(R Z5305 u20 20),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z3123 u92 92),(R (R Z6370 u24 24) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z615 u92 92),Z4070,(R (R (R Z7503 u24 24) u88 88) u92 92),(R Z615 u92 92)⟩,⟨Z1471,(R Z4838 u72 72),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z5456 u103 103),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z6571,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,Z6871,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4262,(R Z7694 u94 94),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5054 u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2755,Z5959,Z2755,Z2755⟩⟩,⟨⟨Z244,Z3721,(R Z7108 u92 92),Z244⟩,⟨Z1046,Z4466,Z1046,Z1046⟩,⟨(R u42 Z2144 42),(R Z5195 u20 20),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3002,Z6196,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z497 90),Z3930,Z7284,(R u90 Z497 90)⟩,⟨(R u90 Z1265 90),(R Z4746 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2327,(R Z5348 u112 112),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R (R Z6396 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4121 u20 20),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u79 Z656 79)⟩,⟨Z1514,Z4909,Z1514,Z1514⟩,⟨(R u49 Z2546 49),(R Z5506 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z6623,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R (R Z6932 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z864,(R Z4299 u112 112),Z7737,Z864⟩,⟨(R Z1923 u103 103),Z5076,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2801 u120 120),Z6018,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u15 Z302 15),Z3767,Z7163,(R u15 Z302 15)⟩,⟨Z1075,Z4536,Z1075,Z1075⟩,⟨(R u42 Z2162 42),(R (R Z5219 u20 20) u120 120),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u127 Z3050 127),(R (R Z6238 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3987 u72 72),Z7387,(R u79 Z545 79)⟩,⟨Z1343,(R (R Z4772 u20 20) u72 72),Z1343,Z1343⟩,⟨(R u42 Z2361 42),Z5371,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3201,(R Z6495 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z695,(R Z4160 u103 103),(R (R Z7543 u24 24) u88 88),Z695⟩,⟨(R Z1628 u24 24),(R (R Z4934 u20 20) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2593,(R Z5648 u112 112),Z2593,Z2593⟩,⟨Z3325,Z6683,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R Z6987 u94 94),(R u65 Z129 65)⟩,⟨(R Z940 u20 20),Z4322,Z7768,(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5099 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6083,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3826,(R (R Z7213 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1112,(R Z4648 u103 103),Z1112,Z1112⟩,⟨Z2236,(R (R Z5260 u20 20) u103 103),Z2236,Z2236⟩,⟨Z3091,Z6338,Z3091,Z3091⟩⟩,⟨⟨Z585,(R (R Z4036 u72 72) u112 112),Z7456,Z585⟩,⟨Z1393,(R (R Z4796 u72 72) u120 120),Z1393,Z1393⟩,⟨Z2477,(R Z5415 u120 120),Z2477,Z2477⟩,⟨(R u63 Z3232 63),Z6546,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4204 u20 20),(R (R Z7566 u24 24) u88 88),(R u15 Z726 15)⟩,⟨Z1712,(R Z4958 u103 103),Z1712,Z1712⟩,⟨Z2645,Z5707,Z2645,Z2645⟩,⟨Z3395,Z6731,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R Z6805 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R Z4245 u20 20),(R Z7651 u92 92),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5011,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2719 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3668,(R (R (R Z7083 u24 24) u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z1012,Z4364,Z7850,Z1012⟩,⟨(R Z2130 u106 106),Z5147,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,Z6155,Z2961,Z2961⟩⟩,⟨⟨Z459,Z3879,Z7253,Z459⟩,⟨(R Z1177 u88 88),(R Z4724 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2288 100),(R (R Z5310 u20 20) u120 120),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3127 63),(R (R Z6380 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4080,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u15 Z619 15)⟩,⟨Z1493,(R (R Z4856 u72 72) u120 120),Z1493,Z1493⟩,⟨(R u113 Z2534 113),(R Z5461 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6588,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,Z6882,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z4267,(R Z7719 u94 94),(R u79 Z785 79)⟩,⟨Z1871,(R Z5058 u20 20),Z1871,Z1871⟩,⟨Z2768,(R (R Z5976 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z261,Z3733,(R Z7118 u94 94),Z261⟩,⟨Z1053,(R Z4484 u103 103),Z1053,Z1053⟩,⟨(R u42 Z2148 42),(R Z5202 u20 20),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R Z3012 u106 106),Z6203,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z512,(R Z3962 u120 120),Z7291,Z512⟩,⟨Z1287,(R Z4750 u72 72),Z1287,Z1287⟩,⟨Z2343,Z5352,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6411,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4125,(R (R Z7526 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),(R Z4918 u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2550 49),(R Z5594 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z6656,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R (R Z6948 u24 24) u88 88) u94 94),Z88⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4303 u120 120),Z7744,(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5083,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2814 63),Z6034,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,(R (R Z7174 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1083,(R Z4544 u120 120),Z1083,Z1083⟩,⟨Z2198,(R Z5236 u20 20),Z2198,Z2198⟩,⟨(R u127 Z3061 127),Z6260,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3998 u72 72),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u79 Z556 79)⟩,⟨Z1356,(R (R (R Z4780 u20 20) u72 72) u112 112),Z1356,Z1356⟩,⟨(R u102 Z2383 102),(R (R Z5394 u103 103) u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3209,(R Z6512 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z704,(R Z4176 u112 112),(R (R Z7553 u24 24) u88 88),Z704⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z4939,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2598 49),Z5652,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z6696,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3618,Z7026,Z146⟩,⟨Z950,Z4326,Z7793,Z950⟩,⟨(R u102 Z1970 102),Z5116,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2920 49),Z6094,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,Z7224,(R u1 Z414 1)⟩,⟨(R Z1125 u88 88),(R Z4684 u120 120),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2241,(R (R Z5265 u20 20) u120 120),Z2241,Z2241⟩,⟨Z3096,(R (R (R Z6354 u24 24) u88 88) u92 92),Z3096,Z3096⟩⟩,⟨⟨Z590,(R Z4044 u72 72),Z7485,Z590⟩,⟨Z1413,(R Z4801 u72 72),Z1413,Z1413⟩,⟨(R u49 Z2510 49),Z5432,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),Z6551,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4209 u20 20),Z7592,(R u15 Z731 15)⟩,⟨(R u100 Z1754 100),(R Z4963 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2668 u36 36),Z5746,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3418,(R (R Z6750 u24 24) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z6824 u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R Z4249 u20 20),(R Z7677 u92 92),(R u79 Z757 79)⟩,⟨(R u100 Z1854 100),(R Z5043 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2733 113),(R Z5864 u112 112),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R (R Z7089 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4428,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2135,(R Z5184 u120 120),Z2135,Z2135⟩,⟨(R u42 Z2971 42),Z6168,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z470,Z3883,Z7260,Z470⟩,⟨Z1235,(R (R Z4734 u20 20) u72 72),Z1235,Z1235⟩,⟨Z2312,Z5315,Z2312,Z2312⟩,⟨(R u63 Z3138 63),(R (R Z6384 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4104,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u15 Z630 15)⟩,⟨(R Z1497 u94 94),(R Z4897 u72 72),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z5484 u103 103) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),Z6600,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,Z6899,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4271,(R Z7724 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5065 u20 20) u103 103),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),Z5994,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3758,(R Z7127 u94 94),(R u102 Z282 102)⟩,⟨Z1063,(R Z4500 u112 112),Z1063,Z1063⟩,⟨(R u42 Z2152 42),(R Z5206 u20 20),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3024 63),Z6215,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3978 u72 72),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u15 Z519 15)⟩,⟨(R u90 Z1334 90),(R Z4756 u72 72),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2348,(R Z5360 u120 120),Z2348,Z2348⟩,⟨Z3186,Z6438,Z3186,Z3186⟩⟩,⟨⟨Z679,Z4129,(R (R Z7530 u24 24) u88 88),Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4922 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R Z5600 u103 103),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6666,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R (R Z6955 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u90 Z905 90),Z4309,Z7758,(R u90 Z905 90)⟩,⟨(R u102 Z1958 102),Z5087,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2824 63),(R (R Z6046 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u79 Z343 79)⟩,⟨Z1093,Z4551,Z1093,Z1093⟩,⟨Z2214,(R Z5245 u20 20),Z2214,Z2214⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨Z568,(R Z4006 u72 72),(R (R Z7406 u24 24) u88 88),Z568⟩,⟨Z1366,(R Z4784 u72 72),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3217,(R Z6522 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z712,Z4186,(R (R Z7558 u24 24) u88 88),Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4946,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z5660 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,Z6706,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3633,(R Z7042 u94 94),(R (R Z167 u20 20) u36 36)⟩,⟨Z960,Z4348,Z7814,Z960⟩,⟨(R Z2001 u40 40),Z5127,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R Z7232 u92 92),(R u1 Z424 1)⟩,⟨Z1129,(R Z4696 u112 112),Z1129,Z1129⟩,⟨(R u42 Z2246 42),(R (R (R Z5289 u20 20) u103 103) u120 120),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3108,(R (R (R Z6360 u24 24) u88 88) u94 94),Z3108,Z3108⟩⟩,⟨⟨Z600,(R Z4053 u20 20),(R (R Z7495 u24 24) u88 88),Z600⟩,⟨Z1447,(R (R Z4810 u72 72) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2520 49),Z5441,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3244 63),Z6556,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4224 u20 20) u103 103),Z7622,(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z4980,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,(R Z5750 u120 120),Z2682,Z2682⟩,⟨Z3437,Z6759,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38932 ok38932)
