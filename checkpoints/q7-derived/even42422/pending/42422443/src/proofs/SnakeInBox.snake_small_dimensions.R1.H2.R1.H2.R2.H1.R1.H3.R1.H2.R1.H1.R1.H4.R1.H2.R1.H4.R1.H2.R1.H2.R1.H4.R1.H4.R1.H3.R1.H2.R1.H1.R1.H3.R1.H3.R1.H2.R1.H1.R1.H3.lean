import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 9003056040948131495986) (lf 57349)) (node (lf 778273) (lf 9298113862040845713436) (lf 778273) (lf 778273)) (node (lf 125358554259588) (lf 1098983321835044876) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638257863) (lf 7674512142180183867400) (lf 15638257863) (lf 15638257863))) (node (node (lf 684626317392527492) (lf 3277117) (lf 8560226109981379395658) (lf 684626317392527492)) (node (lf 12416508041) (lf 136353669906516) (lf 12416508041) (lf 12416508041)) (node (lf 131405532717255) (lf 1062954526426628132) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 7231862344203410636812) (lf 16040714415) (lf 16040714415))) (node (node (lf 114909770817673) (lf 3309933) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416606373) (lf 9298167925027583557696) (lf 12416606373) (lf 12416606373)) (node (lf 16443416787) (lf 1062954527366152242) (lf 16443416787) (lf 16443416787)) (node (lf 16712114405) (lf 7231925398996240449556) (lf 16712114405) (lf 16712114405))) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 860278797419986952) (lf 16711688377) (lf 16711688377)) (node (lf 8389402653) (lf 1004417079401119814) (lf 8389402653) (lf 8389402653)) (node (lf 8389615733) (lf 7674728330355460833316) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 9002902921859335503928) (lf 1409359877)) (node (lf 1826959) (lf 136351119769646) (lf 1826959) (lf 1826959)) (node (lf 117661570228358) (lf 828743701672427540) (lf 117661570228358) (lf 117661570228358)) (node (lf 16712016103) (lf 8707628889501600137224) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624369291) (lf 3260743) (lf 13624369291) (lf 13624369291)) (node (lf 1342130966160039946) (lf 9150404811357684154414) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7584096337) (lf 1004411579695415334) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347177) (lf 7748461250260765179916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 16443220133) (lf 131955757547606) (lf 16443220133) (lf 16443220133)) (node (lf 14430036119) (lf 945860937456959544) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 7674692292762348781588) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393365) (lf 7822239225953552613400) (lf 12416393365) (lf 12416393365)) (node (lf 7010609527555859234970) (lf 1004413776705437704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450596896) (lf 1044946171204460618) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609606910140) (lf 9003074047650059616292) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 7748515319844572790844) (lf 11074183301)) (node (lf 15100813469) (lf 119859250413626) (lf 15100813469) (lf 15100813469)) (node (lf 128656686538890) (lf 945837291984273428) (lf 128656686538890) (lf 128656686538890)) (node (lf 15906726059) (lf 9002857859474782650376) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3277139) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 8265006136212335362102) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63227757764691) (lf 860285396771553322) (lf 63227757764691) (lf 63227757764691)) (node (lf 7718199347) (lf 8560181039900245147660) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 85771570872336) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 8265123246295321624660) (lf 135802102669491) (lf 135802102669491)) (node (lf 136353804877976) (lf 1044940129527726140) (lf 136353804877976) (lf 136353804877976)) (node (lf 136905775554793) (lf 8707800032884510294036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698127515) (lf 100066027552796) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 747674510333100044) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1044950569250971730) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 8707664936990316838954) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 8560199085085080240196) (lf 11208417415)) (node (lf 56628540203047) (lf 1753174) (lf 56628540203047) (lf 56628540203047)) (node (lf 893009) (lf 882810541331480612) (lf 893009) (lf 893009)) (node (lf 131957302051044) (lf 8707800026287440527368) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892968591) (lf 3490145) (lf 13892968591) (lf 13892968591)) (node (lf 167133284139024) (lf 119859250413626) (lf 167133284139024) (lf 167133284139024)) (node (lf 981902380739747986) (lf 1044928579018416170) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 112434676557187077582389332) (lf 6936714443421567451156) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910023) (lf 7822239221555506102288) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023577) (lf 122606687084582) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126021967331803290) (lf 945863686705791044) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389615723) (lf 9002812838871671652388) (lf 8389615723) (lf 8389615723))) (node (node (lf 4093878293) (lf 7822239228152575868956) (lf 4093878293) (lf 4093878293)) (node (lf 1564847) (lf 1004411577950584844) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 6272523563778688778248) (lf 15638241445) (lf 15638241445)) (node (lf 17249050873) (lf 7231970451485188653106) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 7453331383668640809016) (lf 155655)) (node (lf 1319063) (lf 9150593952646429409308) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 738671709124853780) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 6125057697579801018376) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3440961) (lf 8707908152260916215888) (lf 2885787659)) (node (lf 15637880997) (lf 136353804124246) (lf 15637880997) (lf 15637880997)) (node (lf 8781650092566125297862) (lf 1098968476817285156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211049) (lf 8707601870102859120652) (lf 7584211049) (lf 7584211049))) (node (node (lf 936836693155233932) (lf 3482023) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12685041813) (lf 117661569302606) (lf 12685041813) (lf 12685041813)) (node (lf 16443416773) (lf 860290895269298232) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 6936804515414115024916) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428900450345598996) (lf 1245208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232307) (lf 765686709819359240) (lf 67624059232307) (lf 67624059232307)) (node (lf 1024029) (lf 1044943978019749958) (lf 1024029) (lf 1024029)) (node (lf 8389566573) (lf 9002893903664964468772) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 9002920936257845018680) (lf 2483134469)) (node (lf 2214830097) (lf 1490998) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 882810540257738772) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 8560090965708674318344) (lf 16712081641) (lf 16712081641))) (node (node (lf 1140957195) (lf 3195211) (lf 1140957195) (lf 1140957195)) (node (lf 129204361715851) (lf 9150449847353957941294) (lf 129204361715851) (lf 129204361715851)) (node (lf 12396716473473078771728) (lf 936853736994242598) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731837160) (lf 7231970430594467725324) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 3383707) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675520901284) (lf 131956025983066) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16711868629) (lf 1062950674377728056) (lf 16711868629) (lf 16711868629)) (node (lf 16577650871) (lf 7305793440084505690132) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 7822284261949826400280) (lf 12416393353) (lf 12416393353)) (node (lf 9224227823600260169882) (lf 1044909887320743944) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1062972121162809418) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 7231970444888118886438) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3227943) (lf 7674737350748855124028) (lf 1105927)) (node (lf 12953329809) (lf 138550948364346) (lf 12953329809) (lf 12953329809)) (node (lf 663627) (lf 1062954525352886292) (lf 663627) (lf 663627)) (node (lf 16846250155) (lf 7748515291257270468616) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3424599) (lf 5301723147) (lf 5301723147)) (node (lf 131403384938639) (lf 123157516910646) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668838203410) (lf 882798991828877354) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662515) (lf 8560199054298754662412) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537345173) (lf 100065222246416) (lf 10537345173) (lf 10537345173)) (node (lf 100617327796375) (lf 8265123247394833252438) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586635) (lf 1062972120223285308) (lf 6107586635) (lf 6107586635)) (node (lf 16712130745) (lf 8707908119275567382548) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111115) (lf 113260167282716) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 860285394758287372) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 8707691958588081111082) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3227955) (lf 8560226106682844512324) (lf 1122313)) (node (lf 1324114369164140550) (lf 2031736) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 565261) (lf 891802892548751396) (lf 565261) (lf 565261)) (node (lf 1957999) (lf 9003074032256896827400) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 3195235) (lf 1140957193) (lf 1140957193)) (node (lf 1378164162030886930) (lf 9298276008120105762874) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1744981) (lf 1098971775352168490) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 8707601874500905631764) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838921751) (lf 116557896908816) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 107764958093380) (lf 12953526455) (lf 12953526455)) (node (lf 8389402715) (lf 1044957722250641476) (lf 8389402715) (lf 8389402715)) (node (lf 16980599027) (lf 7674674287159932289060) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 105563585773596) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118368) (lf 936853735249412108) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 7748263089678137262088) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 7748515314347014651954) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 7305793459875714990136) (lf 1138821)) (node (lf 1269911) (lf 105564793733166) (lf 1269911) (lf 1269911)) (node (lf 1468229558850871302) (lf 1004393986301149204) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1908841) (lf 8707601867903835865096) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3178821) (lf 5033517067) (lf 5033517067)) (node (lf 127555698213028) (lf 131956428636256) (lf 127555698213028) (lf 127555698213028)) (node (lf 8781650092016033906830) (lf 860288695038050342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194641) (lf 9002776796880513089548) (lf 7584194641) (lf 7584194641))) (node (node (lf 3422724115) (lf 3309941) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 117661971955796) (lf 16443138197) (lf 16443138197)) (node (lf 1098995421161226388) (lf 891817741928415288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 7674674278363839266836) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 119856968712216) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648939) (lf 882810539452432392) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 1062972120894373958) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 8707773020082839044132) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 8707809059874974351416) (lf 4630814725)) (node (lf 4362346521) (lf 119858981978166) (lf 4362346521) (lf 4362346521)) (node (lf 6107521035) (lf 891794096455729172) (lf 6107521035) (lf 6107521035)) (node (lf 7315742795) (lf 7453313342881852227592) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3457359) (lf 86321394720907) (lf 86321394720907)) (node (lf 128654538793098) (lf 138550143057966) (lf 128654538793098) (lf 128654538793098)) (node (lf 132506252353681) (lf 1044940128051331110) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011597586640) (lf 8707709956493916209164) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098981675520786580) (lf 136354475212896) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16711868569) (lf 882808887433527356) (lf 16711868569) (lf 16711868569)) (node (lf 70926621122665) (lf 8560172037099036901396) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 117657945423896) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 1098983321566609416) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 945870283775557712) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 9002893904764476096550) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617434119) (lf 3162411) (lf 8707800054874742849596) (lf 2617434119)) (node (lf 19596091396) (lf 117660629778496) (lf 19596091396) (lf 19596091396)) (node (lf 7315480645) (lf 1099000914557960212) (lf 7315480645) (lf 7315480645)) (node (lf 7584194667) (lf 7453376393276635529224) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731956875) (lf 3178845) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 9298113876334496874550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211795902611) (lf 1004411579963850794) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 8707800028486463782924) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295441557) (lf 113259361976336) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 9298167939321234718810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 891820484734795844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712114409) (lf 8560036937906308562980) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1004403881369075724) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1062977070374420584) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 9002893906963499352106) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188963496839159812) (lf 3359031) (lf 8707908145663846449220) (lf 1188963496839159812)) (node (lf 12282290311) (lf 119860592590926) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465414) (lf 936853736860024868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 6936642381429482881036) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 3178857) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 123158187999296) (lf 12550824083) (lf 12550824083)) (node (lf 64327135158341) (lf 1004410480989077554) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114419) (lf 7231871355800711905300) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429659287) (lf 131951059927056) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 860264503768612872) (lf 136901614297241) (lf 136901614297241)) (node (lf 1024091) (lf 1098986074036666436) (lf 1024091) (lf 1024091)) (node (lf 16846315739) (lf 7231970443788607258660) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119008) (lf 945832893937762316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 6051198663690790535176) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 9002902918560800620594) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 8560172056890246201400) (lf 1204363)) (node (lf 1237135) (lf 117659421818926) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 860285395295158292) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621357445551800420) (lf 9002758780282980319240) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 127555698196616) (lf 138554572243056) (lf 127555698196616) (lf 127555698196616)) (node (lf 5436465169) (lf 882796792805621798) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 7231952416195958210572) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 136353669906516) (lf 12416491669) (lf 12416491669)) (node (lf 14430134471) (lf 909828286174543928) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 9002839851673342902292) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520954912905) (lf 138548666662936) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 891787499385962504) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 936859779543466058) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 9002947946860493013028) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 9003074058645175894072) (lf 13221568645)) (node (lf 6510092321) (lf 138550679928886) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 1004413777510744084) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 7231970428395444469768) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174300680324) (lf 3342673) (lf 79174300680324) (lf 79174300680324)) (node (lf 3154468903) (lf 9297996782744185028662) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 1062972118746890278) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679219) (lf 7674728317161321299980) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 83572547584016) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 8043744299713359953998) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950489) (lf 1004411581171810364) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515448) (lf 9002902902068126203924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957988797898440714) (lf 9298113859841822457880) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1423205656064114716) (lf 1004384090159480844) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925349) (lf 1062972121565462608) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 8560226090190170095654) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 8707755023276515573828) (lf 11208302727)) (node (lf 160535408844804) (lf 136352327729216) (lf 160535408844804) (lf 160535408844804)) (node (lf 7315480589) (lf 860285396368900132) (lf 7315480589) (lf 7315480589)) (node (lf 139104396091627) (lf 8560199052099731406856) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3318163) (lf 11745222795) (lf 11745222795)) (node (lf 7583834129) (lf 7822284280641524072506) (lf 7583834129) (lf 7583834129)) (node (lf 133605361377491) (lf 936842187357421610) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 9003074034455920082956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408773) (lf 123154966773776) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 9298240000213807661152) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 1004413780731969604) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018041) (lf 8707628904894762926116) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537319477269) (lf 6862972507520915324956) (lf 33537319477269) (lf 33537319477269)) (node (lf 516143) (lf 882782499154460684) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1099008059235991647) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 8560226092389193351210) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 84122371432581) (lf 3359035) (lf 8707773038774536716358) (lf 84122371432581)) (node (lf 1035927981531652230) (lf 117661971955796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405666967755) (lf 1044925280483270692) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 8707529812508821061644) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 9150539929242110165056) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704818709) (lf 909824987639660594) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028069) (lf 6936741465019331723284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 85772107743256) (lf 14429642887) (lf 14429642887)) (node (lf 1515673) (lf 666607518017028104) (lf 1515673) (lf 1515673)) (node (lf 8389402709) (lf 909835982755938374) (lf 8389402709) (lf 8389402709)) (node (lf 16846119099) (lf 8707709969688055742500) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701413228684) (lf 131951865233436) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125908377182341) (lf 1044957718492545036) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 6936642379230459625480) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 9002947954557074407474) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 9003074055346641010738) (lf 90117)) (node (lf 778263) (lf 8043744272225569259548) (lf 778263) (lf 778263)) (node (lf 125358554259588) (lf 1098955282677751820) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3326269) (lf 8707800062571324244042) (lf 1138699)) (node (lf 15637880999) (lf 138552693194836) (lf 15637880999) (lf 15637880999)) (node (lf 113813078204559) (lf 1062939679261450276) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 7453223273088327909388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720655664502898824) (lf 3285391) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416606357) (lf 9298239982621621616704) (lf 12416606357) (lf 12416606357)) (node (lf 14295916693) (lf 1062947375842844722) (lf 14295916693) (lf 14295916693)) (node (lf 16712114389) (lf 7748434233061047418900) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143619751945) (lf 100065759117336) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 747672311309844488) (lf 16711622809) (lf 16711622809)) (node (lf 1024085) (lf 945864786217418822) (lf 1024085) (lf 1024085)) (node (lf 68727732084797) (lf 7748515306650433257508) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 7674755362948341383224) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 138550143057966) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126457663250566) (lf 1004403881905946644) (lf 126457663250566) (lf 126457663250566)) (node (lf 136905372803301) (lf 9002776794681489833992) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3293511) (lf 13624500363) (lf 13624500363)) (node (lf 1342130966965346314) (lf 7084387489496965791790) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6510223377) (lf 909832139229970470) (lf 6510223377) (lf 6510223377)) (node (lf 132507057856721) (lf 8560117989505461846028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 16443220117) (lf 136353804124246) (lf 16443220117) (lf 16443220117)) (node (lf 16577650839) (lf 1044940129259290680) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 8560136008302017871892) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349897) (lf 8043600154838469885976) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227824150620029098) (lf 936823495659749384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821457) (lf 1044957722653294666) (lf 17248821457) (lf 17248821457)) (node (lf 1139548161054703804) (lf 8707628905994274553894) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 8560172059089269456956) (lf 13221666949)) (node (lf 10805780625) (lf 123157785346106) (lf 10805780625) (lf 10805780625)) (node (lf 128657491845258) (lf 1004418175557320724) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943819) (lf 7305793433487435923464) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3293523) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 9298023804341949300790) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972429395) (lf 860288695306485802) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577896691) (lf 9002902897670079692812) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 8264843985735028801552) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 9298140914424935563348) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475983000) (lf 1044938474623066172) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130805) (lf 9002947938064399990804) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627475) (lf 102265050841116) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1004393985764278284) (lf 16980091067) (lf 16980091067)) (node (lf 133056612319460) (lf 1062964973599031378) (lf 133056612319460) (lf 133056612319460)) (node (lf 2023647) (lf 9002812842170206535722) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 8707773037675025088580) (lf 13355901063)) (node (lf 1324087980348203014) (lf 1785946) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 663565) (lf 882795693293994020) (lf 663565) (lf 663565)) (node (lf 138554573168874) (lf 8707809033486695284744) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 8043744288718243676218) (lf 1466419) (lf 1466419)) (node (lf 1089988771796639890) (lf 1062954526829281322) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13724936103172250681444) (lf 7231862348601457147924) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691192343) (lf 105562780467216) (lf 3691192343) (lf 3691192343)) (node (lf 1515703) (lf 105014501302310) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 945863680263340100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 6936804524210208047140) (lf 8389615707) (lf 8389615707))) (node (node (lf 4093878285) (lf 102265050841116) (lf 4093878285) (lf 4093878285)) (node (lf 1581121) (lf 909832137485139980) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 6789032397843495747592) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 8707709977384637136946) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 7748479288848530505784) (lf 155659)) (node (lf 1319055) (lf 9298167905236374257692) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 1004392886789505044) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 6567779555349635563528) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3506497) (lf 9003056057440805912656) (lf 5033271307)) (node (lf 15637717129) (lf 138552827412566) (lf 15637717129) (lf 15637717129)) (node (lf 8191291231262545068174) (lf 860280998456541222) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 9002749775282748817420) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233928) (lf 3539313) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443220147) (lf 119860592590926) (lf 16443220147) (lf 16443220147)) (node (lf 14295802005) (lf 882810542673657912) (lf 14295802005) (lf 14295802005)) (node (lf 16443547861) (lf 7231952420594004721684) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428900450345598984) (lf 113259898847256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67624059232299) (lf 860285394489851912) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438240485404) (lf 1044943972181205062) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 68727329366077) (lf 8560181053094384680996) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 8560226100085774745656) (lf 4630618117)) (node (lf 4362346525) (lf 113261912113206) (lf 4362346525) (lf 4362346525)) (node (lf 6107553867) (lf 882786897200971796) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465828) (lf 8707664918298619166728) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1946263563) (lf 3244363) (lf 1946263563) (lf 1946263563)) (node (lf 129205167022219) (lf 9298023799943902789678) (lf 129205167022219) (lf 129205167022219)) (node (lf 132506252353743) (lf 936839988334166054) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 7453331359479384997900) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675520901268) (lf 136354072559706) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14430150809) (lf 1062972119954849848) (lf 14430150809) (lf 14430150809)) (node (lf 9150697582724241866934) (lf 7453367392674450538516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6789122479188201341064) (lf 8043645190834743672856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 1062954524547579912) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1098989372571549770) (lf 876645) (lf 876645)) (node (lf 974943) (lf 7674692302657953431590) (lf 974943) (lf 974943)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 8707755018878469062716) (lf 1006706695)) (node (lf 15100813457) (lf 1572928) (lf 15100813457) (lf 15100813457)) (node (lf 7315529803) (lf 1062930883168428052) (lf 7315529803) (lf 7315529803)) (node (lf 15772246187) (lf 8560172030501967134728) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3490135) (lf 3154239495) (lf 3154239495)) (node (lf 855780147877691534) (lf 8855364996966898057270) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668972421138) (lf 1004410480452206634) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880275) (lf 8707773006888699510796) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 102264245534736) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418983) (lf 9150566962934502342742) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694859) (lf 1098983325056270396) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283625) (lf 9003056024455457079316) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 116558702215196) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 801717705861644300) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 1098993765584724050) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 7231970447087142141994) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9739988966106397196292) (lf 3277107) (lf 8707800059272789360708) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 2064508) (lf 12282355879) (lf 12282355879)) (node (lf 7315431437) (lf 1004411579561197604) (lf 7315431437) (lf 7315431437)) (node (lf 7584211023) (lf 6051198665889813790732) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3260771) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550856883) (lf 116561118134336) (lf 12550856883) (lf 12550856883)) (node (lf 5704933445) (lf 860288695843356722) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250566740) (lf 9002749779680795328532) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268893331) (lf 117657408552976) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184567) (lf 122608834625599) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510305309) (lf 1062957277017636932) (lf 6510305309) (lf 6510305309)) (node (lf 16980599019) (lf 8560118002699601379364) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 7822284264148849655836) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151800) (lf 936825694683004940) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813)) (node (lf 17249018081) (lf 8560172053591711318066) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 7453367412465659838520) (lf 1204357)) (node (lf 1269903) (lf 1425454) (lf 1269903) (lf 1269903)) (node (lf 1468229559387742214) (lf 860280997248581652) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 66528037642343) (lf 9002749773083725561864) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 127554490237064) (lf 136354475212896) (lf 127554490237064) (lf 127554490237064)) (node (lf 1712209) (lf 1004403883113906214) (lf 1712209) (lf 1712209)) (node (lf 8657969257) (lf 7231925394598193938444) (lf 8657969257) (lf 8657969257))) (node (node (lf 5570207763) (lf 3342709) (lf 5570207763) (lf 5570207763)) (node (lf 12685090981) (lf 119860995244116) (lf 12685090981) (lf 12685090981)) (node (lf 1761367) (lf 891813887665029176) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7748461254658811691028) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462601) (lf 123155503644696) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648923) (lf 882780300131205128) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 1098987173548294214) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 9002920925262728740900) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 9002956965054864048184) (lf 9463472261)) (node (lf 6509830169) (lf 123157516910646) (lf 6509830169) (lf 6509830169)) (node (lf 58829174300683) (lf 1004411578487455764) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742763) (lf 7674674271766769500168) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3539279) (lf 86321394720901) (lf 86321394720901)) (node (lf 128655344099466) (lf 7084387493895012302902) (lf 128655344099466) (lf 128655344099466)) (node (lf 131956429430990) (lf 1044926379995160614) (lf 131956429430990) (lf 131956429430990)) (node (lf 1990771) (lf 9002857861673805905932) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187346) (lf 83572547584016) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 1004410481660166204) (lf 16711950549) (lf 16711950549)) (node (lf 66528306077753) (lf 8707745989688981749780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 119856968712216) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 1098953083654496264) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 945870277333106768) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 7674737338654227218470) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 8707908141265799938108) (lf 4765048839)) (node (lf 19596607525) (lf 119859653066816) (lf 19596607525) (lf 19596607525)) (node (lf 5033730061) (lf 860278799299035172) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 8707754990291166740488) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956871) (lf 3244381) (lf 9731956871) (lf 9731956871)) (node (lf 4362461201) (lf 8043744286519220420662) (lf 4362461201) (lf 4362461201)) (node (lf 133605361361107) (lf 909832139498405930) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 8707809035685718540300) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 116557896908816) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 9298239996915272777818) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 1004411581708681284) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 8707610890496253411364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 131951865233436) (lf 33537051025429) (lf 33537051025429)) (node (lf 532543) (lf 860290892316508172) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1099005865245966440) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 8560181056392919564330) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 9003056050843736145988) (lf 84122371432583)) (node (lf 15503646887) (lf 123159127523406) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929465358) (lf 936838888822538276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 7231790286609372577804) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907356971112272592904) (lf 3211625) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16308986035) (lf 131954281152576) (lf 16308986035) (lf 16308986035)) (node (lf 46734814781461) (lf 891817741525762098) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 9002758786880050085908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 8265123208911926280208) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 630578720997998600) (lf 1581241) (lf 1581241)) (node (lf 745501) (lf 1098986069003329604) (lf 745501) (lf 745501)) (node (lf 16846315707) (lf 7453331372673524531236) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 117658213859356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 1004418175020449804) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 6272559592575707807752) (lf 7449944167) (lf 7449944167)) (node (lf 17248821441) (lf 8707773027779420438578) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 80273610948740) (lf 3490065) (lf 8707746009480191049784) (lf 80273610948740)) (node (lf 1564823) (lf 119858445107246) (lf 1564823) (lf 1564823)) (node (lf 127007486173319) (lf 801722103908155412) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621361843598311524) (lf 7231889363602151653384) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1004410480183771174) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 7305739392490930634764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 16443187365) (lf 138552693194836) (lf 16443187365) (lf 16443187365)) (node (lf 16577650899) (lf 1004413779926663224) (lf 16577650899) (lf 16577650899)) (node (lf 16712130791) (lf 7231970434992514236436) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 6715398552731947221016) (lf 10805780629) (lf 10805780629)) (node (lf 138001260109995) (lf 1004411577682149384) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1004417079669555274) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 8707809048879858073636) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 7305793462074738245692) (lf 10000375941)) (node (lf 10805813401) (lf 105565599039546) (lf 10805813401) (lf 10805813401)) (node (lf 129206509461643) (lf 936830092729516052) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040960235) (lf 7453331357280361742344) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571798154) (lf 3162451) (lf 85771571798154) (lf 85771571798154)) (node (lf 7449468971) (lf 105565330604086) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 1098983323579875366) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986896947) (lf 8560172032700990390284) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657363) (lf 8264825971336519286800) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 8265105228598277226574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983060) (lf 909830485197799484) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872496543863466164280) (lf 8707773011286746021908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361555) (lf 8043744270026546003992) (lf 10537361555) (lf 10537361555)) (node (lf 1423205656265465884) (lf 860277698176778252) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990885) (lf 1098992671106433104) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 8707800042780114944038) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 9002902928456405270596) (lf 13355786375)) (node (lf 1351813) (lf 138551351017536) (lf 1351813) (lf 1351813)) (node (lf 663621) (lf 860288694903832612) (lf 663621) (lf 663621)) (node (lf 139104396091621) (lf 8707773004689676255240) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706443) (lf 3375457) (lf 13892706443) (lf 13892706443)) (node (lf 167130062766096) (lf 8265006138411358617658) (lf 167130062766096) (lf 167130062766096)) (node (lf 120410953375891) (lf 945860936517435434) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159701) (lf 6125057704176870785044) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7822122132367603810436) (lf 131951059927056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 9298276029010826690656) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967331868874) (lf 936856487451033668) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712016057) (lf 7231925407792333471780) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214830101) (lf 7084333436405832597532) (lf 2214830101) (lf 2214830101)) (node (lf 1581247) (lf 1004410478438940684) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1099008066416705644) (lf 15906709733) (lf 15906709733)) (node (lf 8657969249) (lf 8707800044979138199594) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9731907717) (lf 3391803) (lf 9002920943954426413126) (lf 9731907717)) (node (lf 12416508069) (lf 119860995244116) (lf 12416508069) (lf 12416508069)) (node (lf 114912858300559) (lf 1044940127917113380) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 3195245) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 9298113881832055013440) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433429) (lf 936853737799548978) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028053) (lf 7231889370199221420052) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 7084252369413516525592) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 738665109907603464) (lf 2039993) (lf 2039993)) (node (lf 6510256157) (lf 1004413780866187334) (lf 6510256157) (lf 6510256157)) (node (lf 9298289549712696230074) (lf 9002857874867945439268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 846763051944411276) (lf 138548935098396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15302557893) (lf 1062954524816015372) (lf 15302557893) (lf 15302557893)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 8560235103986494619698) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 7231970454783723536440) (lf 155653)) (node (lf 86441664369572614215221262) (lf 8265123215508996046876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 1099000914021089292) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 8707529810309797806088) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3350935) (lf 9003056054142271029322) (lf 1006739467)) (node (lf 15637733513) (lf 123159664394326) (lf 15637733513) (lf 15637733513)) (node (lf 131405532717199) (lf 1062972118612672548) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 7748371178268217606156) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 3441009) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443187379) (lf 9298276011418640646208) (lf 16443187379) (lf 16443187379)) (node (lf 117112149942421) (lf 1062972119552196658) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 8560090972305744085012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759285257) (lf 102264782405656) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1004393985495842824) (lf 1531963) (lf 1531963)) (node (lf 696349) (lf 945864779774967878) (lf 696349) (lf 696349)) (node (lf 68727732019261) (lf 8560172045895129923620) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 8560199078488010473528) (lf 4630585349)) (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (node (lf 126458200121478) (lf 860290892853379092) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175145189) (lf 6936777487219280986120) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 7822257252446690033710) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 909818390569893926) (lf 7583965201) (lf 7583965201)) (node (lf 141303419347153) (lf 8707691942095406694412) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 16443023509) (lf 138552827412566) (lf 16443023509) (lf 16443023509)) (node (lf 9076798001593970114710) (lf 1044936275599810616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8707709960891962720276) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780617) (lf 8264961083723387158552) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150620029082) (lf 945830694914506760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101206689) (lf 1062960575552520266) (lf 15101206689) (lf 15101206689)) (node (lf 1153060609204256956) (lf 9002812839971183280166) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 8707746011679214305340) (lf 13221798021)) (node (lf 12953329817) (lf 131953878499386) (lf 12953329817) (lf 12953329817)) (node (lf 1053962173398212746) (lf 1044940126843371540) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943787) (lf 7453367386077380771848) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3342675) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971431) (lf 116560447045686) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470404365078758055954) (lf 860290894329774122) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16846332147) (lf 7674755338759085572108) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408787) (lf 9297861653864642740240) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 9150593983432754987092) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475966616) (lf 1062954528037240892) (lf 136354475966616) (lf 136354475966616)) (node (lf 136905775554745) (lf 8707809040083765051412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 105563585773596) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 860280996711710732) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1062964968028889170) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 7674674290458467172394) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 9002920942854914785348) (lf 13356032135)) (node (lf 1324114369164197927) (lf 1835104) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7315529741) (lf 1004410480049553444) (lf 7315529741) (lf 7315529741)) (node (lf 138554371817700) (lf 8707908112678497615880) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 1378133375436873746) (lf 9298140900131284402234) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1089990970819895442) (lf 1062942977796333610) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13724936103172250681428) (lf 7748371182666264117268) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5838675991) (lf 8265006115321614434320) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 105015306608690) (lf 12416639129) (lf 12416639129)) (node (lf 6510305365) (lf 1044942878508122180) (lf 6510305365) (lf 6510305365)) (node (lf 8389615675) (lf 7231952429390097743908) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 8264979100320919928860) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575929) (lf 909804096918732812) (lf 4362575929) (lf 4362575929)) (node (lf 15906676933) (lf 6936606350433440595976) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 9002857882564526833714) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1161938600137375748) (lf 3260681) (lf 8560136028093227171896) (lf 1161938600137375748)) (node (lf 1564833) (lf 100067235512366) (lf 1564833) (lf 1564833)) (node (lf 1468229559387799623) (lf 860278798225293332) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885902347) (lf 3522881) (lf 9003074072938827055186) (lf 2885902347)) (node (lf 15637880969) (lf 123159932829786) (lf 15637880969) (lf 15637880969)) (node (lf 8781650092566125297806) (lf 860285396503117862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194665) (lf 8560036924712169029644) (lf 7584194665) (lf 7584194665))) (node (node (lf 936836693155217544) (lf 3178869) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12013838485) (lf 123159127523406) (lf 12013838485) (lf 12013838485)) (node (lf 16443416725) (lf 882806688410271800) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040563618513108) (lf 7305739396888977145876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330428900450345582600) (lf 116558433779736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67623924949019) (lf 860288693024784392) (lf 67623924949019) (lf 67623924949019)) (node (lf 1826911) (lf 1062958376529264710) (lf 1826911) (lf 1826911)) (node (lf 8389566525) (lf 8707755005684329529380) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 8707800052675719594040) (lf 2483200005)) (node (lf 6509830173) (lf 116560447045686) (lf 6509830173) (lf 6509830173)) (node (lf 7181295691) (lf 1004410478975811604) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 9002812823478508863496) (lf 1925227) (lf 1925227))) (node (node (lf 1946296333) (lf 3342667) (lf 1946296333) (lf 1946296333)) (node (lf 102266259726474) (lf 116559910174766) (lf 102266259726474) (lf 102266259726474)) (node (lf 123709085573265) (lf 945860936248999974) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011731837136) (lf 7674692288364302270476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 1098979476094877844) (lf 138553095848026) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 16711950551) (lf 1098983324787834936) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8265006119719660945432) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 1062924286098661384) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1098989367538212938) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 9002857875967457067046) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 8707773033276978577468) (lf 2617319431)) (node (lf 15101075617) (lf 113262583201856) (lf 15101075617) (lf 15101075617)) (node (lf 5436432397) (lf 1062972117538930708) (lf 5436432397) (lf 5436432397)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723143) (lf 3539287) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260774) (lf 7896161326730020814902) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953392339) (lf 891817740988891178) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 9002920912068589207564) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 105562780467216) (lf 10268876933) (lf 10268876933)) (node (lf 135801968320663) (lf 9298140915524447191126) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 1099000917242314812) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018101) (lf 9003074038853966594068) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618171440365453450) (lf 117658213859356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 860288693293219852) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 1062977068226936936) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 9002857878166480322602) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188959098322862084) (lf 3309875) (lf 8707809066472044118084) (lf 1188959098322862084)) (node (lf 11745419399) (lf 116562057658446) (lf 11745419399) (lf 11745419399)) (node (lf 892941) (lf 909832139095752740) (lf 892941) (lf 892941)) (node (lf 7449927727) (lf 6567707499954620760076) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 3309923) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 117660629778496) (lf 12282388627) (lf 12282388627)) (node (lf 7852433491) (lf 882810542271004722) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 6567788569145960087572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893319) (lf 119856431841296) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 115461539487826) (lf 12416639129) (lf 12416639129)) (node (lf 745557) (lf 1062957271447494724) (lf 745557) (lf 745557)) (node (lf 16980599003) (lf 8707691955289546227748) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638229) (lf 8265006121918684200988) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545760) (lf 1004417075508805644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369543845) (lf 8707493781512778776584) (lf 15369543845) (lf 15369543845)) (node (lf 17249018049) (lf 8707746006181656166450) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138823) (lf 3260685) (lf 7674728341350577111096) (lf 1138823)) (node (lf 1564827) (lf 113261375242286) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511622) (lf 765693306889125908) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66528037642341) (lf 7231871349203642138632) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279761125512) (lf 138553498501216) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6510223439) (lf 860290894061338662) (lf 6510223439) (lf 6510223439)) (node (lf 7584161873) (lf 8707664920497642422284) (lf 7584161873) (lf 7584161873))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 12685090965) (lf 123159530176596) (lf 12685090965) (lf 12685090965)) (node (lf 12618104422856248672278) (lf 1004411580903374904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 8560117993903508357140) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 131951596797976) (lf 10268893321) (lf 10268893321)) (node (lf 103916399583387) (lf 1004410478170505224) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 1098987168514957382) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 8560226089090658467876) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8707908139066776682552) (lf 10000343173)) (node (lf 4362346513) (lf 131953610063926) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694858) (lf 909832138022010900) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8255266891) (lf 8707691939896383438856) (lf 8255266891) (lf 8255266891))) (node (node (lf 702640716170477700) (lf 3244369) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053944579064422538) (lf 7822257256844736544822) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123159329751184) (lf 1062954526560845862) (lf 123159329751184) (lf 123159329751184)) (node (lf 8255348851) (lf 7305793435686459179020) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981044251920580612) (lf 6715299469142098378768) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 138554572243056) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101239449) (lf 891817742196850748) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515496) (lf 9002893894868871446548) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959644179) (lf 123155503644696) (lf 3959644179) (lf 3959644179)) (node (lf 1423172670715281436) (lf 860268902083624972) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1594336947366314084) (lf 1044949469739343952) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2105567) (lf 8560199068592405823526) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 9003056046445689634876) (lf 9597689991)) (node (lf 160535408844804) (lf 123158187999296) (lf 160535408844804) (lf 160535408844804)) (node (lf 893003) (lf 1004393987374891044) (lf 893003) (lf 893003)) (node (lf 8389501029) (lf 9002902895471056437256) (lf 8389501029) (lf 8389501029))) (node (node (lf 11745239183) (lf 3293533) (lf 11745239183) (lf 11745239183)) (node (lf 7583834159) (lf 9150593966940080570422) (lf 7583834159) (lf 7583834159)) (node (lf 120410819158163) (lf 909820589593149482) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 9002956940865608237068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 117657408552976) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 9298276025712291807322) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 909834889686761540) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712114361) (lf 7231889378995314442276) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946378261) (lf 136349911810076) (lf 1946378261) (lf 1946378261)) (node (lf 516155) (lf 1004406080392364044) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1099005860212703327) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 8707755008982864412714) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9731907719) (lf 3506487) (lf 9003074065242245660740) (lf 9731907719)) (node (lf 15503515783) (lf 136353267253326) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644900102929432590) (lf 945860936114782244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 3309929) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 136352327729216) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158293) (lf 1004411580500721714) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 6567806583544469602324) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 9298140877041540218896) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 666607515869544456) (lf 12953526425) (lf 12953526425)) (node (lf 8389353501) (lf 1099000917779185732) (lf 8389353501) (lf 8389353501)) (node (lf 16846250203) (lf 7674692301558441803812) (lf 16846250203) (lf 16846250203))) (node (node (lf 720662262378037388) (lf 119857237147676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704818693) (lf 1044940126306500620) (lf 5704818693) (lf 5704818693)) (node (lf 7986815079) (lf 6567707497755597504520) (lf 7986815079) (lf 7986815079)) (node (lf 9482761497348356702400) (lf 9002920932959310135346) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 9002893914660080746552) (lf 1089541)) (node (lf 1826967) (lf 123156980039726) (lf 1826967) (lf 1826967)) (node (lf 127008023044231) (lf 1004400583371014164) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 7453250292487068925960) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 1342104577880973322) (lf 7084369475098456277038) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 53331750412305) (lf 891817740720455718) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107217) (lf 7453313345080875483148) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 16443187349) (lf 119861129461846) (lf 16443187349) (lf 16443187349)) (node (lf 14430134423) (lf 936853738202202168) (lf 14430134423) (lf 14430134423)) (node (lf 16712130775) (lf 7305757411287486660628) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094446217) (lf 7084333434206809341976) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260109979) (lf 909832137216704520) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 945866978798223434) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 8707908128071660404772) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 7453367414664683094076) (lf 11074117765)) (node (lf 10805813393) (lf 1523770) (lf 10805813393) (lf 10805813393)) (node (lf 128657491869899) (lf 1004417076045676564) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846266603) (lf 7674692286165279014920) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771370446980) (lf 3195219) (lf 85771370446980) (lf 85771370446980)) (node (lf 25841409253391) (lf 7822284278442500816950) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429430928) (lf 1098969576328912934) (lf 131956429430928) (lf 131956429430928)) (node (lf 8255332435) (lf 8707745985290935238668) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268876947) (lf 85771570872336) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 8265123242996786741326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159665344664) (lf 1004413780195098684) (lf 123159665344664) (lf 123159665344664)) (node (lf 13872528070710259417144) (lf 9002920916466635718676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361547) (lf 9150593950447406153752) (lf 10537361547) (lf 10537361547)) (node (lf 12953559227) (lf 738667311078342668) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 1098992666073096272) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 9003074048749571244070) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 7674755369545411149892) (lf 11208351879)) (node (lf 1876133) (lf 1687630) (lf 1876133) (lf 1876133)) (node (lf 7315529797) (lf 828752497765449764) (lf 7315529797) (lf 7315529797)) (node (lf 1135039063399416036) (lf 9002920909869565952008) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 167133284139054) (lf 9150449853951027707962) (lf 167133284139054) (lf 167133284139054)) (node (lf 133605092909203) (lf 945849386612178986) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867109) (lf 6567779561946705330196) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 105012756471820) (lf 66524816023607) (lf 66524816023607)) (node (lf 999919527894007962) (lf 936856481008582724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445854497302812360888) (lf 8560090981101837107236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 7822203199355556839452) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 891817738975625228) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 5460866824533992112136) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 9003074050948594499626) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10268778629) (lf 3506491) (lf 8560226107782356140102) (lf 10268778629)) (node (lf 11208532105) (lf 123159530176596) (lf 11208532105) (lf 11208532105)) (node (lf 131405666967751) (lf 1044925280483532836) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 6789140486433576091660) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697043081) (lf 3244397) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376620322962) (lf 8043744292016778559552) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327135043605) (lf 945860937054306354) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 9002776801278559600660) (lf 16980582645) (lf 16980582645))) (node (node (lf 7896026202252887867526) (lf 8264843990133075312664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 860277697908342792) (lf 16711622809) (lf 16711622809)) (node (lf 1024097) (lf 936857586962661446) (lf 1024097) (lf 1024097)) (node (lf 2072701) (lf 7305793448880598712356) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413179532) (lf 8043735265026314502172) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14228693124) (lf 1062926485121916940) (lf 14228693124) (lf 14228693124)) (node (lf 16040927463) (lf 7305577260705321746440) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 9002956961756329164850) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7305757431078695960632) (lf 90119)) (node (lf 1319067) (lf 9298140883638609985564) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 860277698713649172) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812045835) (lf 3375425) (lf 9003074068540780544074) (lf 1812045835)) (node (lf 12416491657) (lf 131955757547606) (lf 12416491657) (lf 12416491657)) (node (lf 131405532684431) (lf 1098983323445657636) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 8560027917512914272268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936828446616682632) (lf 3457393) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685041829) (lf 116562057658446) (lf 12685041829) (lf 12685041829)) (node (lf 134704470319253) (lf 1098983324385181746) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549861) (lf 9002812830075578630164) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330320810210796666888) (lf 105563317338136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 860280996443275272) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389304349) (lf 1004418178912763974) (lf 8389304349) (lf 8389304349)) (node (lf 8389615677) (lf 8707745998485074772004) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 1409392645) (lf 3326229) (lf 8707773031077955321912) (lf 1409392645)) (node (lf 2214830105) (lf 105565330604086) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442438) (lf 1004406080929234964) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712016101) (lf 7231925392399170682888) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 7822284274044454305838) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 1004413778718703654) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314385) (lf 9002839847275296391180) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 846777896962130068) (lf 123159932829786) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 15101255893) (lf 1062954527768805432) (lf 15101255893) (lf 15101255893)) (node (lf 16577781943) (lf 9002857866071852417044) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 105563317338136) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 1044940126038065160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564843680) (lf 1062960569982378058) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056887) (lf 7674674288259443916838) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 9002893916859104002108) (lf 7231862348606289805445)) (node (lf 15100813465) (lf 136351925076026) (lf 15100813465) (lf 15100813465)) (node (lf 5436432453) (lf 1044916484390510612) (lf 5436432453) (lf 5436432453)) (node (lf 16846250187) (lf 7674728314962298044424) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239499) (lf 3359063) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971407) (lf 119858981978166) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469814947858) (lf 882810541734133802) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662547) (lf 7748542315054057996300) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 95667175669776) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 9298167936022699835476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1062952873400983612) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 9002956945263654748180) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627467) (lf 1277980) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 765688908842614796) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1062972121699680338) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 8560118005998136262698) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 7748569367438147846212) (lf 7305658333200028598407)) (node (lf 1324114368627269638) (lf 1966192) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 892997) (lf 891817740586237988) (lf 892997) (lf 892997)) (node (lf 138554573168868) (lf 9003056017858387312648) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1140973577) (lf 3162467) (lf 1140973577) (lf 1140973577)) (node (lf 1378164161762451474) (lf 9298167921729048674362) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1089990970954113170) (lf 1098983323848310826) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13724918087124272316500) (lf 8560027921910960783380) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838659591) (lf 113259361976336) (lf 5838659591) (lf 5838659591)) (node (lf 16711622839) (lf 105015709261880) (lf 16711622839) (lf 16711622839)) (node (lf 794715) (lf 1044942872669577284) (lf 794715) (lf 794715)) (node (lf 8255135803) (lf 7453313358275015016484) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 9297996768450533867548) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 1004413776973873164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676901) (lf 7231754255613330292744) (lf 15906676901) (lf 15906676901)) (node (lf 17249050817) (lf 7453367409167124955186) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 9002857885863061717048) (lf 1106053)) (node (lf 1826977) (lf 102266258800686) (lf 1826977) (lf 1826977)) (node (lf 1468220762757849094) (lf 747678908379611156) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9076870068535266164902) (lf 7453223270889304653832) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3547567) (lf 9003074085033454960744) (lf 5033385995)) (node (lf 101166211170440) (lf 136354072559706) (lf 101166211170440) (lf 101166211170440)) (node (lf 8781650092566125265038) (lf 1004400584578973734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8657969261) (lf 9002758782482003574796) (lf 8657969261) (lf 8657969261))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 16443138213) (lf 131955220676686) (lf 16443138213) (lf 16443138213)) (node (lf 134704470204565) (lf 1004410481391730744) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7453313349478921994260) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 860290892048072712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1062958370959122502) (lf 794719) (lf 794719)) (node (lf 8389500989) (lf 8560199067492894195748) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 4630683653) (lf 3195163) (lf 9002947957855609290808) (lf 4630683653)) (node (lf 2214797329) (lf 117659958689846) (lf 2214797329) (lf 2214797329)) (node (lf 7181393995) (lf 891817739512496148) (lf 7181393995) (lf 7181393995)) (node (lf 8255283307) (lf 7231952413996934955016) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887580933094851559428) (lf 3359055) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128655344124075) (lf 117659421818926) (lf 128655344124075) (lf 128655344124075)) (node (lf 132505178595473) (lf 1004418176765280294) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731804368) (lf 8560136003903971360780) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675118133396) (lf 131956428636256) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 15101255833) (lf 882810542942093372) (lf 15101255833) (lf 15101255833)) (node (lf 66528440393833) (lf 7748515297854340235284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378259) (lf 9298023787849274884120) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311931) (lf 1098953083654234120) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1099000918181838922) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 8707745999584586399782) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 8560226102284798001212) (lf 4764803079)) (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 614469) (lf 1098983322371915796) (lf 614469) (lf 614469)) (node (lf 1941613) (lf 9002893888271801679880) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3490139) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 9150539923744552026166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092925651) (lf 891806191083634730) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 8560226075896518934540) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108257235077) (lf 1179664) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 9150593986731289870426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072629275) (lf 891820491177246788) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283577) (lf 7231871364596804927524) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 828739303625916428) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 1062977062656868447) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 8707746001783609655338) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188963496369373188) (lf 3326259) (lf 9002956971651933814852) (lf 1188963496369373188)) (node (lf 15503581351) (lf 117661569302606) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 909817291058266148) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 6789068428839538032652) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731785) (lf 3342691) (lf 2214731785) (lf 2214731785)) (node (lf 16308953267) (lf 119859653066816) (lf 16308953267) (lf 16308953267)) (node (lf 5704933397) (lf 882803389875388466) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320661) (lf 6936723450620822208532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282175639) (lf 123154966773776) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 134153237332063) (lf 16711622839) (lf 16711622839)) (node (lf 6107602973) (lf 1062972120760156228) (lf 6107602973) (lf 6107602973)) (node (lf 16980598971) (lf 9002839860469435924516) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 113260167282716) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 945860934504169484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9003074085041038983332) (lf 9002641686692668473352) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952545) (lf 9002893911361545863218) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 7748515317645549535288) (lf 1204359)) (node (lf 1826971) (lf 116559910174766) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 1004396185324437524) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 8707610875103090622472) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 127555698213000) (lf 136355548954736) (lf 127555698213000) (lf 127555698213000)) (node (lf 7583965263) (lf 882810541465698342) (lf 7583965263) (lf 7583965263)) (node (lf 8657969233) (lf 9002812825677532119052) (lf 8657969233) (lf 8657969233))) (node (node (lf 5570453523) (lf 3375481) (lf 5570453523) (lf 5570453523)) (node (lf 16443220153) (lf 131955623329876) (lf 16443220153) (lf 16443220153)) (node (lf 12618104422856248573974) (lf 909832140437930040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 8707691946493453205524) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 136349643374616) (lf 12416393367) (lf 12416393367)) (node (lf 138001394393259) (lf 891817738707189768) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1099000917913403462) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 8707800041680603316260) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 9003056044246666379320) (lf 11074084997)) (node (lf 6509830161) (lf 136351656640566) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 909808494965243924) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 9002839845076273135624) (lf 8255266859) (lf 8255266859))) (node (node (lf 702640716170477700) (lf 3293521) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 131955422773392) (lf 1062940778773078054) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679251) (lf 7453367388276404027404) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 7084234350616960499728) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 8265096221399022469198) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711852185) (lf 891816086688284732) (lf 16711852185) (lf 16711852185)) (node (lf 113643749955258445950943288) (lf 8707754996888236507156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 131951596797976) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656265465914) (lf 666609717040283660) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892581) (lf 1062963868517261392) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 8707773021182350671910) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10134560903) (lf 3260715) (lf 9003074060844199149628) (lf 10134560903)) (node (lf 160535408844804) (lf 131954281152576) (lf 160535408844804) (lf 160535408844804)) (node (lf 614413) (lf 860280998322323492) (lf 614413) (lf 614413)) (node (lf 13429788193594314408036) (lf 7674755336560062316552) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3342685) (lf 13892722831) (lf 13892722831)) (node (lf 7583686673) (lf 105565599039546) (lf 7583686673) (lf 7583686673)) (node (lf 133604958691475) (lf 936853737262678058) (lf 133604958691475) (lf 133604958691475)) (node (lf 2007157) (lf 8707908114877520871436) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 119856431841296) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 9150666047623862812768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 909834883244310596) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018089) (lf 8560054952304818077732) (lf 17249018089) (lf 17249018089))) (node (node (lf 18143888187405) (lf 138548935098396) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 882810539720867852) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1099008064269221996) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 8560199070791429079082) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10268778631) (lf 3522871) (lf 8560199086184591867974) (lf 10268778631)) (node (lf 100617059360903) (lf 138552290541646) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 945846088077295652) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 7674512144379207122956) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059469) (lf 3342697) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 138551351017536) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433477) (lf 909832140035276850) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 6789167512429386874900) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 9298167898639304491024) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 860268901815189512) (lf 16711688377) (lf 16711688377)) (node (lf 794709) (lf 909835989198389318) (lf 794709) (lf 794709)) (node (lf 16846250171) (lf 8560136017098110894116) (lf 16846250171) (lf 16846250171))) (node (node (lf 846764701413228692) (lf 123155772080156) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459221260487139332) (lf 1044912086343999500) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 8560226096787239862322) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 872488965) (lf 3195157) (lf 7674737348549831868472) (lf 872488965)) (node (lf 1564815) (lf 131953073193006) (lf 1564815) (lf 1564815)) (node (lf 126458200178887) (lf 860288693830090772) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175145191) (lf 8560054936911655288840) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476885643) (lf 3227975) (lf 11476885643) (lf 11476885643)) (node (lf 1342130966965370923) (lf 7822239238048180518958) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62127843434513) (lf 891803992060379174) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 7674674273965792755724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 12684927125) (lf 123159664394326) (lf 12684927125) (lf 12684927125)) (node (lf 16577650887) (lf 936849883938816056) (lf 16577650887) (lf 16577650887)) (node (lf 16712130743) (lf 7453331363877431509012) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876937) (lf 7084369463003828371480) (lf 10268876937) (lf 10268876937)) (node (lf 138001260044443) (lf 909801897895477256) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843297) (lf 1044946177043005514) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975676) (lf 9003056033251550101540) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 7674728343549600366652) (lf 13221601413)) (node (lf 12953329821) (lf 116560715481146) (lf 12953329821) (lf 12953329821)) (node (lf 119860593516682) (lf 945860935041040404) (lf 119860593516682) (lf 119860593516682)) (node (lf 15906726091) (lf 8707709954294892953608) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571798148) (lf 3227987) (lf 85771571798148) (lf 85771571798148)) (node (lf 61026049810471) (lf 8043645207327418089526) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 9002893890470824935436) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108257235091) (lf 7084252365015470014480) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 9150666037728258162766) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867253227672) (lf 945860937725395004) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710125199416) (lf 8560226080294565445652) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550643867) (lf 95667980976156) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472891) (lf 860278797688422412) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 1044950575089516626) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 7231925411090868355114) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 7748542345840383574084) (lf 13355835527)) (node (lf 1368103) (lf 1736788) (lf 1368103) (lf 1368103)) (node (lf 5436383245) (lf 860290893927120932) (lf 5436383245) (lf 5436383245)) (node (lf 1135039063399416036) (lf 8560226073697495678984) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706439) (lf 3473761) (lf 13892706439) (lf 13892706439)) (node (lf 167133283991568) (lf 9298023806540972556346) (lf 167133283991568) (lf 167133283991568)) (node (lf 1089990970954121427) (lf 1044940128319766570) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727597867093) (lf 6789140490831622602772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910035) (lf 138548129792016) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 105013293342740) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 1004417079266902084) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056315) (lf 8707664933691781955620) (lf 2056315) (lf 2056315))) (node (node (lf 1946329101) (lf 7084369465202851627036) (lf 1946329101) (lf 1946329101)) (node (lf 1564855) (lf 891789698409218060) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 6051162634893771505672) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 9002839868166017318962) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10268844169) (lf 3244349) (lf 8707800060372300988486) (lf 10268844169)) (node (lf 15637733541) (lf 131955623329876) (lf 15637733541) (lf 15637733541)) (node (lf 114912858267791) (lf 1062939679261188132) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 6936714439023520940044) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817677) (lf 3260781) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685090995) (lf 9150593972437638709312) (lf 12685090995) (lf 12685090995)) (node (lf 14295916741) (lf 1044940128856637490) (lf 14295916741) (lf 14295916741)) (node (lf 136905641205973) (lf 6936777493816350752788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1253401) (lf 9297861658262689251352) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 738665112055087112) (lf 12953526425) (lf 12953526425)) (node (lf 794653) (lf 936857580520210502) (lf 794653) (lf 794653)) (node (lf 68727732084845) (lf 7453367401470543560740) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270359) (lf 8265096193911231774748) (lf 270359) (lf 270359)) (node (lf 15302434948) (lf 1062972117002059788) (lf 15302434948) (lf 15302434948)) (node (lf 16577798375) (lf 7453151213295266594824) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 8707908135768241799218) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p39935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4e1ef835287d70f6c1f543ed87b60fb21f4c3db07d1158e2cc85628abf16642af455d8b3215722b0c5990ac1169e2cb85a6a2ef08fc8bb510187be4402909c03f217d42f602190bca42319dc357520f85ce45a409b520d8312482e46e882b923620aa904c02f07ed481e8e88136a40b21d4465c8e3119521ce48d8872a407017411152018cee1aa28ffc243021547f637391fb87ee47e644b8910a3ef08fc1f751f5904a24428f9c60b0c061d72201c5e5080547c632c865b0b8547be0e490da85931f2c1648222884f01943068426a3db1dbc3b482fca3d7037406c801aa3d31db43cf51e787c2035486f51e58392034411151e3848606aa8f0c76f074516862c785a0a3bf00e420051dd8b36165c29d51db8ce619c42e151d987be05bc1a751d791ba246648d89189bbb475c0f081e31bb9475e6fc81df1bc94756228846b1d99474e017813523a346241fb51cd8da647328e7d1c713a9473609484e2a39716142bb8a08a393192c2e151c794b20eb452343a587ba0e928e2c207042206aa42dc88510b5470e107821d035547060228402a37f46cc11d821103ed46f608f84e4a377166c2cb853ea3730bf400d82a5038e0e9a8dbc5990b36137a8dac60b0c0e1f2a8d9c23b035546c608f84e2a35f1dbc1d24ee589f213ac77251338fc644ca8d6c7e707d946ae47a880f91b2203a8d4c60108450e9e1ee83a6a34f0f743b783a6a34b06fc0fc51a38c96028c15942d187c20b428d0c3db047e0fa28cfc5cb0c354676166919b8cfe19ec2e1519581120a8a1f8c7f307e1464e8c99195089e3af28ccc5cb07ed465e13d835304f1465622a91939d96119c75b519181da03c46f1518f81220a8a44bc8d9112d4636089802d09ea43dc8c5d0ef0269209646c8824a3132264413c885104d461e23384691bd946162de85bf0ef5460e2dc85bb0ef546062ed860322a512362cb84ad01ae12328bfc3db0fe609341f6517d8fce1e828bdc7f3049a0fba8bcc0d5021145de1e591758fce0fba8b9c7d307cd45c62e7916f804609628b6c5d30c66022488582a122d7214441c5169821a20728b3d1530fc21f2a8b2c59d0b36109a8a7c24b229d219604882a0821b24844324107821a082c0835163a2c6175c2e99074a2c73e1c2e78f88a2c3170c376865ca2bf04a4273433b87ae0cea8aec80b1125456e04c843ea2b307040de843ea2af166c0ba9155803606ec111485d925221728a9c76b22a31da42e1514f81aa042a05fc6430d0502ee05d8011017d453604c8440a2970f6c3f6836b07e145168a5906b228a41728a5d14b08a61144768514ba10611ac7624e578c8e10f43b885c29c8f391c73084511cad45261ed83f0a28f1db43d0514588b2114475c50d38b3a038486951438132110a8a0c77109a6157a89fd13f20d611a4768513f88ce11b475c513d8bb644ee31f866091c3238c47051398076046400d51378ece06dc1c7513587ba1ddc899c6710f9544c62cc83dd0ef21f2a897c04307fd44b612683f083fb0354124810283f707ec10381fca25713f40888136a253173412b51278bf6014c20951258386006a891c255224301b488fc83b1017248c405511d8cee1ab288dc04f02fe01ba88cc83904ad445e3b787caa22b1f8c3cd5113918e24a441451118ff22242887c5b7084544363c484fb0dd1442e0148258a21302d40f281eb0445441e42288f891fb245447e510583de03ec05a51038f161ba2401c803121e1ba2880c72902f60d4a87fc01107fd066600a8011012603f4040818f8332063c11150fd8b76100a87dc6a10d361f2a87cc4f5022604da87bc5d704b143d635b90f382261322878c13721df20fc411c903104543b63a0874b0f9543ae0b2871321d3062c39e90e7905a238c48e50e58cea1ab2871c20b04120b443e08354a1c319042e150df8cee0b4286ec3d702c61c5419e873d10e224a448b50db8eda157a86cc62b0d631d1c3ab87ca8d571aac3d986b09e4f192c05184409e134364793831b1e11436619083131e31435e19083071e0d43463bb83a28237001486841198236046411150d58bbe17947ce50d38d021232167c3e1059d1e962ce868109211e8e3d187af0f49434635c82e6a19f05bc1b281aa909f16742464807900e213a453c84d11472364451489b9242229a3fcc7f91135431600290c4a19b226c49088f090a3248442850cb913a22a2864c1710445230640188c0a18f0004479c5f708211ff63fe88f2a18b0e1c35c82e890d7200c435489d8ffa2272861c50b07f9219e2f683fe908f211c4918866a183248c42350bd8bd242f285fc5df07fd42f6287840085970f8416550bb908e248c42948698a161002422c921108921564348819922a2152333c909103105d60ba81790035198e33385b90cc542e60bb8173003542de0b6816b00350fbe1ed83eea16b1db40e0855ea1671ab42ed86aea16301d403d801aa15f1a543489034a15b082410881f8a157115c2349012a15306f40e08442a14f429c813846b2025429e22c8453203542962e487330dc1428e105821303f140ce27b84eb2065428623384691d61427e3db87af037e0e9284ec6910d2a414a84dd099165e128c4b850998942125c586509780ba01841115095807e100a849d093212a007c0118e6aa12b424c6f880291bb9424e0108027005a377a848c23907cd) (ReplayFast.packedGroup 6 0x21dc47252efa172006c1768352a43b0ef49285139812e44e21f8c097017907f6124837322920fa41ed81fd0fe20f1c06a87b305a209bc1de83f10f6a1ebc04b82b30b7202f401e90d905310fc60fe809704920dcc1f483bd01aa45243d982d104da0f1c3da87af07b60fc48ba803321624b7c977897f940e29920fed17504920f6c90e81fd06e64a8c8a483f107d21fb41e3897ea5c30d7c970497f92fe2a4c97aca9b0b022752979c581133125fe06a924300d2124c4bf92e3952a16244e8497fa5c625fa978c35f02c61c5419e52e3a5c60d7c51452efa346158c04f92ed838a006a975c17b0a494ba6119818aa5cf1c4c39c52e582c6059451752e394d2262451492e182c64b4a96fc1270246088a96ec4cd0a85281e2be857f0ace281a4bfc57d0afe25fa96dc51d0a214b6624884b2a5af055c0f952d583f246940de82b2940315f42bf857714014b4e3eb925584664952968c2cf0f660dcc8a45175879245d2967c00f002a02f2966c0e501754b2e0df83c103e54b261ee81bf04454a260df83a696af0ac433c9288967f2cfc5ab52c78d02038424748b382d222ca962c097258719041585273878a49ca4b3c4950946259a59fc495167d053e0b48717040a21d419d413f827e053c00d52c1806602d2958c68125614afe32482b2a57b062c4168874941315f42c48a08a57700d404052b982e60d3a458c4731162237a95bc1bb028607d23d6c8770f594ad62738510a56747ac16852b181c20b42957c1bf03ed4ab626a812a91671c5c19d4831906222ca955c7f30b4d4aa63d787b3254f1584952c213109d4a8e1b491490f621ecc94d5109809a17e488452a187aa21e4402838f02ba0b8c1a9529f8426158294ec7fd11cd4a6613582cd05961f0494c529b84d60b4494cc21906a946660709198a52f01a412f8611052d4a563df87a0a4c70904931529381460ac2948c03f080549b61ee926ca51f00d4886801aa51b084c085528b80720ff2944c64b109d4a1e0e081f8a49b49341fb52858fca48c2941c8c711b6168217bc27705ee006a940c1bb037a42c293fc0b124fb02cc8ab527b80d2062a93cc1bb037a006a93bc163031545d61249174a4eb1b1c8d85273837e469a0c6c5a124160632938c7b10f721e82937c7210f9519be215866f08e549b63b983a50d9b1b343e5526b847e1fc41f752698c36499e3fe883aa4cb1ddc1d352638fde169a930c641055d496e33b80d50d5e496c085525f84721f7c2d050c98b36432292ec7f10d5d051e0a3813b0035496e14290dea4b323ac4648516a4af1fcc92352558b42482c0c55253807e0ff2928c2cb05a219ec159524f84ae49364218898a49701fc1219243249308640d551e587ce47940c55247848a0dfc8a45245825e0622921c07f0486040a920c16f06a548fe01d80b685f71dcc17d523d81a6042a17dc1c305f60ea291dc441228948e60678804a46f092c06b810aa46b05bc1aa52338bca0fea918c2410b4d48be0e08560a45b1834212410584260412915c1cb0ef21582914c88b11c21682913c0d5059d489606a919ca44700cc910c0990179487e3b685609217223448551e5905a222a8cec677059d466634082cea2e7177c1fd516191822252899c3db07e144b600984e290b7216c41a512b900a236a891c23f2291443602a8057044544260068832a20b09148a450f7840a23b2871c675091d437606c82caa1af19dc16642c987c20b22848c03b221124c62f19160925f0f848ce492d8046448a0ccc095033124ae2e7910c9253175c881492786be4372492c59923c9248e012919892431dac899491b87a645ca432c63910c9245610690e2921f1fbc8964909805a43da471c03322092366017912a919f0c7c86b433d87ae0cf2160c3d90581223e1e9909087cf0f4c1f344738b2a11ca418c88f10612236447888c90ef223c43b420591c60812442c8e3119d206e471881a905b238c4164883910a220a421c88510852046442881090df2214437400d91b2003246ac8d911a922de46c88b6902f236440b48c391b2230a483c909120d22c648488b09193246c464487b924a21ea474c92911d120164948804918f24a446348af925222ba43cc92910f121c649488709207240c487488192062202469c91511a522d648a88b491572454455487f922a21fa431c91510c521864918860906f248441b47f792421fda45dc92111751eb649887ac91df24ac3d648ed925e1eb2475c92d0f5923a649387ac8b6b23ac2da48e791d216d241bc8e70b6920d647785b4906723b42da4205906a0812418c837040920be4198204900b20c410241b9905e06e2006c80500192006400800c8fff1ffc00647fb8ff600323fbc7f700190e3e1ea838e8aa316442a845158b26145228bc5930a2d11c62ca847088eb165423a51ef8b3247ba8f0c3dd23c1436e2cc90daa35b0f6c8d643f1849a0fc28d7c3dd235d463e31c918ea43b09248bc515f8da6457a90dc5d32215486602d910ea26f0f5489b50fd807e43f28a0c5992281437e1f090dea42f00fc1ff48698bbe21a2868c3dd21a143562f690d4a42b010c86142cd87c20b32248c59d0921156e2cc855a8917167424544898b3a1222247c59d091d0d461ef835086ab0f7c1aa435787be0d5a1d4c3dd07510e8e1ee83a287430f741d045258b3614921a7c3df069d)) (q (ReplayFast.packedGroup 6 0x3252561c11b18a6174c65a85d719761e645614adf89d2046c6298ad90bb2325c2e283fa95b3046c62986e3005a0f6c12c8841107e22049b88cbb26f6031c9988585077632541e689c49587078464a40c7904a4de408d8c53005a2d8c1ee83d107be0f841ed8135026e089c5618afb15b22a9c55e86fd0362058c57c80c725e12b0e412811b18a600b49bc8137026a089c5b183dd07a20f7c1f083db0e061c245828adf15862aac97881b102c6031e43a82050196031c006537b8efa4dec998c6e326e24cc465d537d8d8e1c32998c4e90bba1d4438686c7195a13cc998537b8236314c371802d04b2210441293790b1204da9b8c11b18a61b8c0168259107e240c420882526f20f7c1ed886909f61ba49b88a2690d31ae44348c8ca6f3044c0888cad26d232329bbc4e909fa45cc64b53718236314c01686110dce4dc409a53758d7200b412c8839021a0444173883f120613d48c686e90dce4dc63e78926a6d30f741ef936382521b4c17e53398c7e1972993c5df265126be3be83ce9353177c84a486987ba0f7c35986b705fa04a465646e3981a1b8c65a9369181a1b8c4d783230f7e0f743db83db03e21e6c1e746e3a6ea26bc1848c8d064632ec35c811b18a6175c12c883f120626a437386e30efa26bc1918cbb07ba0f6c1e7815310d24ce24d4d375135e0c8c65d831519220f7c1ed89a909d2289c1af8987264e4ce627b8c9693530c8c65d83151922046c62985d704b220fc4818309191a1ae41ee83db0dd21df44d48157079d26a61ef83db157a0d7c99c89a8935f046c6298c9526c632341888cbb0bae26bc9ba8259107e240c3c69370a6eb046c629801d00624d4464b537187ba0f7c08e82fd0da632b4359811b18a60c4465d85d70dd213c464b934f808621a24d7d363191a0f741ef811d05fa1b4c65686b30236314c1888cbb0bae0c0c6488c950f7e1edc1ed8cb50f3a1e2c5619371107e240c37186e906be13a4278934f135d4dc608d8c531976175c129536b91fa195a9b1cc9510ee4d8c65a936988da2efa9b1d32b19294d5608d825118a54d462ed83fea6570f741ed8a3b26b64caa8e0c4af021521de1ee83db14764d94995411b87ba0f6c8e093651916046c145887726d63034186831f191a325456ec387147521de08d828b170221dc64883e5192a0c1c18f832126c632346068cbb00424da49aa411ba3824d94645887719220f743db83df0f8a0f6c658811b181a0c94186831f19761d746468c950e66473c1c38ab702922b741ad8996823721dc648937102360c841f28c9482374dc40968cb110ee324410d87b7041a1f1465d875d0b921ccc08d8b81035606144cb411b84ba470401e887719220f849a883e5192a0c1c64686b926aa1b9c486810d02364dce1ad8997144201fc169895ca6e30f6c525536f87b6261a9b5c12d10ee324410d820d07b62e040d59367830a261a9b2c3dd07c24d2a9b1c5e106424d928e0cbbf26c60c7c6068027064232ec1838c8d10ee32449b3936b238232c42e4935509d213f464b936d808a17b420051c1a6c64d9c9b58bbf063e3034013832119760c1c6468877192217849b491c126a94dae1908cbb063e21dc648821b041a0f7c1ed8a59144e0d7c399898719620a2c0d55367977e4d8c18f8c0d004e0c1c6468111064232ec35c887719221edc3e2872d0eba4d9c9b486e7122220941458135030a2e029b4c3211976175464b8045217d4d9e19088770f6e1f143ae85e126cb32ec18f8c0d238313a427e91c1192d4d8e5df887719220f74106821507be0f6c64a9363064a30340f981dd1382270c4e2835d075e473c37e89d6a6c72efc64a88771922083410a83db26c630340f981dd07ca27129b1ccbb10ee32443db87c526c632c43ae873326c14d8e5df88771922087c10683db05162e0408183e501d225329b0c3dd07b6473c9af8149132d4d7e1ef83db26bb2964472c35b146d21de1808c8d0626325418d83dd043e08341ef83e107b60de41bd828705124d649ad8c8b070e28945078985148e28ec16982d504624bc44a58a4510ee1f6408584b111ca124c2d08a42a6b70f741f09260a6b332c465d8c950f7e1f243db86a9196a1e7434693578f162a629aac6b902224d4c173886d021a2094486813506c21b9a9a9c35d06b604d48fa86e6a6a313a427e8401192d4d3e9938c96a69b192c15a534b812e0ab29a4c13521de44a29a3c5130a3232749a2c5f7009e104a9a1c5e923bd4d06016933f826a4cf68778256a64f177c10d820d264d4cee2fb919ea673067c14753378c02109299ac5e90a12477a999c4e909fa4cc61fd8c96a65f0964373932d920620fa995c38719154ca601c83fea40b481428b532788024c9c02181aaa64f177c8ef51bd8d8e46f2871c4af21c54c961ea876511d14c8e4388886a6431fc4923531f8fd218a435446cd8da21b3298ec2f502561b1c196531b805a094298cc5e9242d4c5e3f7824b0962169a98ac6f30e0a466a989c6410cb94c463d887c10d5122c611b80c511621682987c24507d14c36037911fa23e095a985c1cb0ef2157a984c0d101a6006a983c1b10eca0e3a955c24d25554c1638b816906794c0e12492f8a5a30ec452241fd849203540fe92d0a60305943898514a5ff210c41a52fd85c61b5c19752fb8bb20fda97cc3770fda452297bc5a125e2) (q (ReplayFast.packedGroup 6 0x342c346873304a6499c30b527596de322c9a892ff08ce3204018927517560a0469382570e664de641d87fd267549d6018927526b313dc1fb5355a6fe11026c1c4f113d52dbe64583dd07be2dbc9c2938b1b06005c02c82fd0d9235c46c98bb1190e375c01293789b074e2c1ef83e104f217c46c18c611ad64d641294dc3809e06140374d8387ba0f7c1f082790b7e0bf408e93691916370c9aa8c671b064e246174dc39902370c6249389806244a4279924ca6ab0f741ef83e104f216fc17e811d0be24da49c48c75180e13cc01783f726aa224a9c5cc8b19da33cc62c8d01271300c49bc538787ca295a9c2cd6518f6374c67f803126d20c446df8c4509e627aa5b7cb6f25fe35929c1c09705694e062de85f1229a4dfe2378410a5ff119c6e64b6f87be0f845b792ff249e4dfc6b88b911ad60a0402c8d0b04f21a342db85bd0b7e094c41c883d1076043447e87fd0c2e1cb49c084e90a0214346b08c290d82045c0168c9506be0b9a9c0cd6b0e1a1df49c186570c66331a9bfcc8b07be0f84018937f1756375c6c6805904f216dc2df9129108220ec44b87fd07ee4cec274872d27021c329c1c3dd07c20aba9c0c7bf0f6e1e842c283cd138d4dfe0189371249f322c1ef83e10be217dc13c8059172d2dbe6458b6f249e353c9a8c4671b19493e92792ff98c2119c640524f8bee013c64587c9043e0f44011924f16d235ac89492ff1072210441d8cc70ff2203c3fe937711e601b430c849101ca1a1424f84b71ab549d60119350a49f008c93a924f12454dee4218254a4eb008c93a9379a25217dc9ac527589d217dc02793790ff2104c28984f909d6312493a8dc2a6f3008c41c9128a6ef0f741f093758c96028c15a537184aa4d6641d93558ffa4d36346861896df0f741e883e11ae2364c5b78c871bae00c497f8ce708d611446008dab01324d329a8c899268f210c89452ff8bee013c31982551072210441d87f9106e203c3fe88f308261b0435f86bb00de186430d866b26021f5446588ec99fb138c6e44c91804644a25f1c0c719162f8c2e285ed0bbe17a42f283e107be16dc13c805907ba16e400a82b50b76005c17e93470092003c1fe92ff19fa3634648844308aa35da97fcc7b1ba633fc27f850b1b7e4dd46224cfd87ba0f8415a92ff18ae339c671850b004633f46099129265a24aa97fc5f725fe321c6408cfd0a1618cc41b9349180d4bfe2fb802326a2341c6eb84ff0c66372412a86c125fd4d462fb8cfd225220e43fc883711e618e4319846f088236929a4c90d125533f635c86b709fe33f29a3cbb117562e5c5d38b7d170e2e2c31985f70d724cce41b93319072094a995d2670c3149a631988369977003c1ff4cb580261002658c5bd08812f8e06383fb17c60ffa450c8c1114132b62e69269225132a663d827b1a45328e2ca80cf04093256088934897c7322c1ee83df07c2003c0088013003a010c01c8045007e09e42de85bf0c060bf464a8be2993b077c09b4c9587ba0f7c17e83e1056a32442218457192902ae41c88410fee2094055813697c70f741f082b517ea2f745b88bbb17c6013c220912908de20e43fc88f2992f230c4204c95986a35dc6698b9d18da33dc044804f0222325498d4be397ea2ed45ee8bc917c62dc45dd8bc50222013c0489129192b0034420496f92ce2c3424c896e99231efc10a8c8d89fe157a645c3df07c2314e306806504f13036016818526912efe2de8b81802a09e2371c63f2285031e0638c970dc648546064b638102046e00a80b6818f1b8c60680c70236314c3df83dd042a0f84018846708d2113c65a8bbf194618fc01d809922860ad42af8c8b26d232349aa883f11022d8c05b81cf03e232541f2838719220ee418e878d19752d8e08d8c53089e328c2348bbf08ce32d431f845b195200c49aa8841101e453423b8c9d01ca03f45c0804f00d92c160a48544958711dc79349eba49a0962206c5f708191b8e37184e9158632ec27e84f5192e32b44f588390ff24ddc6588b050b760ff4945801317024d1c2714b058dc62b0c9998cba95f7146457cc05b08492b0e37184e909f2325c43bc5e907f521a635982e88dc7046c62986e3197624243718cbb10d2046c62985d726f200b4420883f104a240c57d46e3a6f2046c629802d0dc62e044f58841104a04dc09a81e1030a21da4f5c11b2636314a43bcc95062e3242371c11b18a600b499a8c970bb21b8c42082588dc7046c6299379005a209409b81e108ce325465a879915f1031e08d8c530dc632c42e68ac3005a4de412c8841104a2c1465d8877026e16240634877958621dc64a8b0519760c5c4f584e909f24d0c64b4b058236314c3718cb10b9a2b0c0168259107e240c420882526f221a427d8afb826e1ba43be8af895bf1e641e749af839e26ba43bc3db158604b41068215075621dc0f98bbf03ba271243bcadf10ee323256fd369195a046c62986e319621734561802d04b22104412937915be13bc09b4adf83c22b0a56cc3b114752b0e3718c0d15860c5418e8303192a32349959358953b21d44168188933b0f7c1f083db153a0d7c4ce4ac38dc6046c14849eb8dc6046c14a46e38dc6046c629812d15b217642eb85d3192e32ec65a8adf158627ac106821503ea00fc9a849eb87b614244f54ac395b21b8c5618af9839e0f741ed81e1079e) (ReplayFast.packedGroup 6 0x23dc13e8413004a00bc9278b7706320c949a8919e8827204447b8899177e09f464583f704ba09ec20986db1a2236242fb86190d0a198431f844f1a2d1b6e13d881111ee09f410d820d0db64cec190832503562dbc27c8c2496df0f7c1ed83e5144e0d7c9b746db84f609f464584c1972e086c10683db06420c9469a8b6f185d104e408889907ee104c27b8d928827204444c83f70db613a447b88090ff217dc99d86190e664d443428ce7009e1a342098d8d0a26367c33086390122170441b87f70982043c67e46db91ee34b46888d890bee4cec30c86db0d0a20d431686609b3f17dc99d86190e661a1489d8daa9b1b375c9ca8d8c9b13349c68885f7269932a627b8dd697eb33fc6b293a726f237346458d8904fa2e9c0278025049e09ec654806d26ce03940748bf5017202642288d9ea6f309f45d38025274e09f42f3827b049e32a49b39379191636245d3804f0f7e1edc1ef83e100da01bc0728185017602e4622801503e20c9413c879f27094e9e13e8ba7004a204444c83f709ee13e46e9832518894de65d3821b043e08341ef83db17ea040c074894d12920f941ad8d4112660c7c0d55367974e086c10f820d008200f462281ab17ea040c691c18501d224ca5dfc3dd07be0f841578bbf055933fe9b38d650baa17446e98dcd063633fc9ad8cde99ff4d9c6b285d51ba6322c6c4827d174e00942d68d23174e0c3c190832519fe35046228387030a0444174886d101e4dc29b3c5cb0b92431e13e8b911ae2086c10683db04f6342c19083251a5e30a45b7c1ab07ca4d9a4d3cbe3134e2dbc2e685cb18c12dbe6b285d918f5269e5f180c719162dbc4d390c71aca3624018937905022e9c02782571082203c037806d07b60dec52583df07c20b4c5108a0d0fb2249a9bcc29907be0f8402c82790b6e16f42df86610f921edc3578d2307b619949bc87991a824e261f28a4aa6f34e9c1e6846917ea03f405d50c7818e2f8c4d38b6f0f6e1f14863872d06f61d742f186fd271200c412b937910761ff49d4806905314ea664583df07c2493c5cb861700b21a1413c93a38b7a19729acc37b0eb9431e0638be3134e431c9d189a70062095c420889726b14e8e12980c719162f8c6a785f710761ff430c883b0ffa031c6458be31a9e17dc9d1861aa74f0cc49cc8328a747210440780c71916353c1f083db0e66342c1408b910046013c03682d705b22842863c0c717c6269c5b790c709d24e8c9d2c03113d54e8e5f18d710bc61c249c4c0c719162f8c6a785f7271220ec3fe86190d0a198a9c4c3df07c2095c01193891721431e0638be3134e431c9d0c8f71086094a863c0c717c6322c8638d4f0bee18640638be3134e2dbc6b885e30d0a4e7c37a86610f7e0f7410a83df07c216f431f864104f235542b08cc70092005c02c809109ca0bf45c882531ac233b40118839022e1fda9cfc5e30e1a170432e50c7818e2f8c4d38b6f191600c412b8841107e225c44083f7218e364c9ad8ccd09f230bc188832319e634d41c385850b060ee2863c0c717c6269c01882571082225c1fb85f70c3213e434280c717c62dbc4d393790bee00c412b8841112e0fdc40788390ff2083410a83df07c20f6c863939f16ee313c02c82810bc609e460f85bd0cba1e6461281f707ca16144f4539fa73e0a0418e8bb0a73f1a141ef83e10532016413c939d8b6e4e6e2de8660a7330f741ef9391823a0bf29c7c0fd270300d40cf8080a18f1f54027937100da104c0bf822f05ae431c1b0899ca18f059497389dda1ce06224d3cb6f19160f7c1ed8c6118f6319c86389dd114a1fe44088891271e301c9c08c87063a0c8c62d8c5f134e2df4012933b26e24e361af938b86c22aea9c0cc8b18ce4cec3998c5b05022df427b892293bb2dbc6308c7b2716431c6458c670bee0f841ed9381180e00bc9c78899104e204427c861913ba321c9ca8c5b05022df4027806d05b20b5c55349dd8d0a301c1ee83df07c2178c4ee82790b7a16fc32e879918be07849c6813693bb301c6458c67041a08541f0804900b22df49b8806d030a316c18b8c5f03ee078416b89dca7032dbc6308c7b218e322c63393912702321c27b83f7112a240c9ca8c5b06060c5462c8c5f0d724e5e3c686e8a72b1ccc99d5381a722322c63385f7063a0c8c9c08c5b18be226440889a716fa013c99d861926e201b40bf836105ae26724d3cc8b18ce0f7c1ed933b07ca067c4d3835f1575431e6458c6718f623c447a87f9112e4e3c6039381190e13dc1fb802b218e113c5dd846f18da4e4e31f914ca703322c63385e327220fdc275844f08d231d46368bbb0d8e047c31f80990076170c00d804927014e466458c6707be0f84000802b004a2eec5be8059272209e29c7c02f26fd4e2e6458c6707be0f84274938b16fa0164140827918b616dc2de938f11e223d43fc889707ee00040158bbb27234e042278c6ca71f17dc99d86190e661a1464387090cb94e36087811105fa31629c5c5f7009e13a449188910ff2104423788930ffa2264408802500da1864072849f0d0a12dc638538980b209e49c2c5bd0cc94dfe27c83f6a6f300c49bc8256a6e3013c037535197621ccc5c6530d805a061498652ff81d201b293ac6c7023e141c2714b6f96de322c93a8d4f1aca31846b585f725fe2e440119370a5ff322c6a785f70502)))) (q (q (ReplayFast.packedGroup 6 0x31c1f083db249f0ae41f28a1092274dec489499d818e0f841ed83e5057226740a88aa6a49b0ae416e4d8987ba0f849c14d4f86224da49d284f7274a13ac6e44651818e17e46a780311b120c449cc86b30b8216ec18491291072210441d8837112e1ff432851ab80da37341334651818e17e43df87b707ee186432886850f3e197465450c780b64e3a862c7330dcd36266a793691b1230fc2758031249a44a26c4cd4f006236248944d5b89e60fda6a7c25317ae20e441f883d10762144422890310c61ff48638b911a9e35ac3468d6b018e17e4308824f04be185c8628d71060a0a426a7c033018e17e489d8cc71a9e185c06385f90572099c16f82dd04ca0124072835d01020de46854d4fa276331c06385f90d0a1a5415c8d5b04ce219407e80531aaa353c23b84b6a18f20e44228bd7018e17e40268267218e35ac89d915d8572331a89dc3dd07c219049c150c7818e17e4034883b0ffa20fc4818bab0c22093c063825f218a35c41828294a18b4da46b087330d6e342c17f83031a5e30a427a89289b9b0b5c30c4ceb80320bf2645c5f717c530be03691ab0c312f8e34a861897571a3430b4b9d8bee18625b7c05927012bd636384e2882717742848400876b0d6c4a440c7818e2f8c209827f050a2dbc6178cf319160ed4018802516f90ed6142827f076a321c1918c5f15ea0f7c1f0860304f2003c00a80b9041a087c142810b04fe119c2278c8117ea31b257ac3e516fa087c10683db020633ac4b143b58bb20ed412b4add83e202f21dac83f1102210444b880f07be0f84301827900920ed403783df07c2180c13c8015050a2ec41888b8b06462e3c1f28b8f07ba0f6c57a8add170d2bd61ee83e126ee0ad45ce864108a22eaa1dac28502fe2bd45d8832307be0f8414283111716180c13c8017001e2e3c1f28b8f07ee13a40ad81cf076a0e1c5df8b8695eb05fc1ef83e10c0609e400b8049001e0a0c13f8af500da0fdc07484e91802056c0f8832909d633fa57ac3df07c2180c13c804900da2bd41ef83e106b60b4c1b0875115412bd61ef83db0ea22aec1af8af4991733cc6178b6f07be0f843018279002e0054007828504fe322c1ee8d4f18c22e446b880230bba0c446768251108220fc407888126e205fc286875102b6073c1918d2f07ca0ed41dd83870efa331c3868dab8b820ad26cfc78f077533ce5b783df07c2180c13c8049050a09fc6798c61172230a4011818500de202c41d82509b271d443154cfd822633fa679c3df07c20a143018279002a01240078c8b19e617640188d8d16ee095c420880f00da039407480b919f9363601885d904ae3626420889726fd33fe1ee83df26d20bf43648dc899e70a1413f8c8b18ce2df46038025030a4dc44068823199a13e409a4ccd8222044c62c936918e930be5b783df07c2180c13c80150092003c141828504fe322c6668cf30baa30bc6338b7d180e00940c284fd26e245741fb4c2f8baa1b5c01882571082225c67f8c2f030a0fdc2788c3f26d20cb267fc5d50062095c420880f00de30be5bb84fd185d33ce6308b911852175c011818504ae2104407806b01ca03a405c8bd6999b2dbc1ef83e10c0609e4142827f19e631842eb8b910046095c41f8881120621044078017002a01240078cff199a01ac07280b8999b175c6c48d8d03e233346974d8d82fe056c274817f07be0f6c0ad85031ac21adc373835f06c2277a6c4c17f039e056c27485031ac21adc6bbc5890dd133fe2eb8b910046095c41f89031082205c40780170092003c10f820d17ae040c074806b02fe33fc69a80af039e16240ad86e90a061adc6b04d358112022c66393771aa933fe00b800f041a0854274815b03f20f342c1895e99e70f7c1f0860304f20054024800f050a09fc27b85d5185e00941fb8b971132039442180b904ae33ae0748bba999b0f943c683ba985f17549d28b7c97eb18fc5eec5db0d4619825cbc02507ee45740364b6f850609fc62d8d0b0bb200c412a8841112e0fdc5b784f71a592dbe1ef83e105060a145c6827f18b600c430182790092176412a8841101e01b40788d1d0bba119c6938751134f1a8c315441397c6031c20989a690b7140427146db82fe474a260c63910b6463a209cbf519fe09f46458bbf04f6104c6a78b91098223c447a810d101e331c6858b6f004230a41928d71061a0c7c67690c51a5d13066458d4f0bee09ec6858cff0c361ccc863441384f62efc64583dd07be0f8420986db004a096c2608d1119862e5c2fb804f00da039405c80bb0106005400c809904f2345c2db85bd0b7e18e417e8ceb08a2349c3328661079a1a146848619070e23c442882a28983322c13e841304f61b6c12d8025177e0f741ef83e116de3334617806f00e2012407280e904f22f742df85f10172130400c80991b260bf46bb873319e618e48cf86b9253930be3db87c5030a30bc192875d1b261ccc9af4b6f87ba1edc3e283db26e2061469a875d061e0c9460c8c1306422dbc6124d3587be0f6c9c6935e99fb2ed46e18bdc972f34445e6804f25fd1b6e5df827d170e0f741ed8b8d0db60c3c5c58321171e2dbe1f28adc8db709f45c687b70f8a1d745d893510db609f4927919f11ea225c1fb84fd16ee0c7c9b08b8e8db72efc13e8b87249e00bc5bb919f11e20434186831f171643145c744139022) (q (ReplayFast.packedGroup 6 0x267613285b105cd16d663885b508ba32022dacc59025a031c19a835907ba0f7c1f083db2276315c15c8a9f064e0cb438483ce829f4da40a78aa918c22eec63a85b5190e0c44182830b180e316c62f84f326ca315c9d480c707ba0f841ed82b907ca2a8c55389db07621c2455546e182fe06140408b7c8b6b053c5548bbb0b6a19469b28c568b6b053c9b48aa918ea1adc3288bbb18c213c43709399180e0f741ef82fd0026043c00c802f0b6a2f1464086e30a8e1324462882713392f160a79369155231d435b8651177631843709399180e0f741ef82fd0026043c00c8bc5125516d663a84f10d6e2f14373872d0dd20a6c06387bf0f9231b431c8cc30b6a2f4c2f885f90c9a111c63d89a718e1330e0178823118204dc2ba84c897a7031c2da85f10bf211442e18c7b0bb632025e2c02f09e22444412899d826e20ce0e780bc8dc34da463a84f10d6e17046c48c570dc232044ce8bc50dd2243445d84c90a8e450c63680910c7220ca5e2c5c10b761df43324b8d8fee20724cec6e119024da40058ccd180e0c0c1848c5b18be17046c48c5718ea13c435b8b8d133a1b9a5c6c90d1b12315c3df8215106618e4636855f0dc520ce4288d8918ae20cc06346e18b82362462b936918ea13c435b80c70c661b840058ccd180e0c2462f878b0dd22434428883385720a82370c5c11b12315c31985bb0b7e4da463a84f10d6e20cc603830918be1e2c5c686e0906717049b48c7509e21adc41989110f121ba2419c6b717891b860638901122220cc32b86e10bf21a14396862b18f52f162798b8d918613242a38451228631b2554caa9061a19449b480c7060e0c045c68bc51a16307c6908bcd1a1213f435b811326ca440c661890d0c6622ec41b84c70be217ec2898d1108ba114420f8d1d08ee345a5e2cb8d060e2aa4187830d0ca24da45e28bd71a5e4d9497f8cc6978b2f145da8c2526ca4bfc6094bc58f6e193c3df879d178a33140178bd32206244441281e121f133161ed936519b633143c583e514b5336e08986b709fa00bc06383e107b60ae466d93531421336e1ef83e114192f165f78d3f26ca4bfc66d4b8d86020c1c1878c011a9634b49b292ff19cd2dc60c291d295530c3c0a78b8d16e22aa45fd83011a4e0c1c6a2936525fe338a554c65115522f141808bcc99bf21141334bc5860e2f4c9ad92ff1789334e3ae8733239d2aa69ad86d726d20f743db87c507b60c3418383011552304c66d8cc3198a00bc27e811319a643e409a8185170e0a2c3ae8cdf0e66471a669c1130d6e13f440e88251176244426486e70dd2151c399877d0dc6337c3318cd30d46111c66b4aa98dae031c1f08aa9183e13f46e44aa9a5fe309469f802f09fa1adc0898c25018e086c10683df07c20ae455481ab171e06149b7935313352aa636b87b707be1f141f083db05161d746a0873315524dcc5504b719ad64d6c6638307060234bc97f8d0a8ca3053c06383e107b619442ea85cf18c235ac183830126b634bc685924f198d19460a7936907ba0f7c32885d1171a1b2417e830f0622043c63a8b71180d2e3606383e107b6321c6eb830706024d6c6a58d2d249e339a5b8c4f3005e172c2e885ad018e0f741ef86c905fa005c185830f18be31ec5dd8c812276315c9ca881d1176131c26485130a8e1b8c63680910fee014c99b8c668ca331841878d70829f4da40a785d90bae35846b8830b062234bc614802d19fa4c6c420882509de4e520a7d36907ba0f7c3288d4f26be00c45c6814f17de2ed408984f319fe3004364830505fa2f34009801704ae2104412813502fe06140408b7099ff4d7c6a78651171a053c5da936917de00c49bc414f829e4e9427984fd19fe4eae00c801301714d4600a80b896c700cc5b14c358026006405b4431839e02ea0a7c03126d2031c1ee83df188a30fc9a88c1f060a313c27886b7029e0bf408782ff184a0a3412b8b77107220fc02688bb0fee240c26489290a8e10c462486e31869053e9b48c3f26a2307c1828c4f0d6e13c4171875b0b82362460985bb0b7e307c5af8031018e0f4415c8255107220f442888451176218c4328c35228618ac2a38685051a1324261924d05be2ddc0048115046a039c0a78262a6a3093c1ac935106620f741ef86c905fa004c00c80b72753083410a81f6a6a34da41858c3f189e13c406383e126ca304c6e4c2b90a22285a5c6d35f0062353c9b48b8d1b9230fc5da9351189e13c435b8257107e240c37480c70f7e08541f093650abe304c2b882b914354d4606380e500620c2c12b8c25107a218c9a8938398264ddc89d8c3508a231226e4d35f09f24e9267ec10f19f936fe00c80bc971b4d7c6a7865101ca00c49b493831b7e2e346e484fd13d5372618280e526d2031c6e493a917612e360638d21171a4ea6279937e9b7f4e0c01893691b7e348408984f326f234b418582571a124e9e4208825272b078409b4dbf80624da4182828d1b7e374c9bcd37904ad4e0e6228c1f27060a345bb5383a6d230fc1828c4f09e20394063937f809a2e5a4d3c5db134d4d7e9af8bd6a6f31adc27a81131072210441f88bb104a240c26490f926cf15d43745361809a0614035510389ea1adc881535f818e0f849b28cc726770ae45094d4fa732170418183091a9e2f5c99d8d0aa6a30ae41f282daa67736246638d2f25ff) (ReplayFast.packedGroup 6 0x43c490d4c259176207260fc4251bf9228645084c29833190498582b2980f0fe41fd4bd383ba43e25e6c76d0ab52f263208664978b19043304bbb8e4a170a5dac1dd0d752eae31f8440959f192c2214ab9a4ce09521fcc03f0072011402185e90bca0fe42ef8ab914bd2af61bd85449573003c008801d09de2ae42768f4a95732ae42768e06834f069c0cb8222957316e42e285b715722af456784ed1dd63cf4220825508de20e43fc8ab51e7211dc2328f4296fb07042b14ad18a8a1c7429e4acf9e9a3ba479d86b71922110c22088391082151c23787f91176203c55a8f37084a11dc2898f41099603ac004806c957b11642768f4c957313b473d4ab78bf201341334ab58bee013c2084ab38bee186a4cec99d04a91fee86087fa95572314554c84312112a9e462882702692a96383879c9547028405183a6953f1ca49754a3f8b7216dc23b842313bf005422049db8052008c6f349d984ce0b7c4d7c86310912676860883a84cb0ba446c83b10dd107662da82650dc207624b0c7d910d30f9c32887388dc313a43a9426583b213a42da814f018e33b45eb8c2904ca0cd468586e102220c5c6b886b910d11b86614931b1a5e33b46148111005a13a49d34265805a044406389af04c907662da814f018e07643708ced17ae30a49b2802d0222331c4b082b904cb267441c82570b5a16a4173884704c92676422810d133925864b0814f19da031c19a8d0b09f60c5c6b849afa6ca45724b0cbd712c20f8450b4961a6ca22064ef8cc690d300b42eb88808dc307642da814f12c22f245da84f910d22f3418b86e1180125863a9896109f230624b0c75312c226bc27c84f709d631146278c3f0bba1b1c3a8870d0f32119c62449af89f2031c2fc85d9006213dc6278317183e0cd412b8839108a0ae41324961a6ca13e4609488184ae0f741ed8841107e20944818137135e1ba2434c0c707be0cd451647538bb24e92370c5d912121ae4420883f104a240c6bb88d88d774cf409b43d18f32276a14ec11705390ee62ec82e58062096214ec6c1099107662da81d9053a34ba15fc2b910c90af665188ec853b363461241d98b6a053c0ec8bd717922ed401885d904b22104412811103c213e409b41d98b6a053c14e8c29005a33b40638327065e076415e8d6b0ba6095c41c883b10a21ff415f8cc71b1216e42e0870d0e5a1d4c6b285f917550afe06383870c66258215ed13b0bc6331c1c38111263620e41bd810d10d21c320eccc29018e0f74106821507c21df438386fd03b235ac89d8cc703ee0e1c0f082b913b107660168b690ba6095c41c883f107a2144086888111fa07646638d890c5a16f432b868d0d0a18ac6b241d98222031c1e883870c660a7c15182e9076e0ee41728657057e0af404686bb0d7e1f740ec833721ed0a7614e8c190dc213e406383e10572285a370ccc126ee44ec67b84511a010a7601885d904ae20e408688510dc213e49c1838713be0a7c14e85b313c3002c17449df8572031a4edc5e3134318fc332496185720a7a370c5d900621b8412b8111274d1b8606383dd07c24d94609838713411946446891e8b6b053c6308bbb0b6a1b8432848c395ca2b9c2b589e68ca331644618c0712c2194247fc90311fd258662d831d190e13dc2ea8c5f12c2045c63a8c5f070e140c06383dd07c2268615c8aa492c30e1c35c82e9021a24349cb48c398b2083410a812d065e07dc461493585d221bc41a48c398be316c46183dd26ca315c1c389c3025e0de44c248c398be4d9462b838707ba0f6c51f89c314761c241d98a488dc3053c63085b518b6316437083dd07b60c5418b8c07190e044401786b9126a24444128137039e230c1e749358baa00bc1ee83db0dd21df41e781cf240d230e64386b90baa00bc3be91fb0dd11b8618a8317180e13f464345b5977616d449a86e118b2031c19a88c312c213ac63a499f8b7217043864961990213a43df87b7042a047c36384e50ac24ddc62b896106461e824b0c3dd07be0c8c62f878f070e2ae2370c6e1126b13e460346e198b21b84461c4f7190d1b8689d8c57018e0cd41ee83df07b60c8c62f838707ca2aca2dacc59018e0cd45dd87bf042a16d42d685d10baa3204643893512c2267c60386e118ea045c2af82e70dc621b463688c30a9213224cfc111005e04d48b482e692c3031c19a83df07b64e2a49ad13b18ae0f741ed8935070e317c3cc83cf0646073c6038111005e483a49ac3dd07be2adc3818ab48b6b3164063833517760f741ef83db0b6a301c49a817f12c22af455a8361159e267c19186fd18be0ebc568499f98b2031c19a803b06b2321c19486b90dce07c4486815b021a043c173496198b216d460389350a1a321c4b0850318e9258635c80c7066a0f7c1ed811705ce21b408688c3121a132437486e706c2055c2ba89de926b116c60380c7066a2eec1ef83e107b631c44cf896102a224d24cfc359018e097c4ed4961953e25841698abc8dc30f741ef83db0a0e2af44d08ab50646052462f83ad13c116d662c8bbb0b6a2eec0178111018e0cd4551803323a61b84024805b18ce17ec1fb8269100e22624cdc60115f524d61ef83e107b6267c4cd82d312692a8e063835904be0a3a2dac0c706b2097c2da89db81fa0a3a2dacc59005e044406383350b6a073c09b9365103a315c422810d0572))) (q (ReplayFast.packedGroup 6 0x3345dc803d0dc630e4461830f064230741d281f7184e02f428780971886305c2a483871481230e01580cd0b322ee43718c39007a2ebc60885e70f6a1f0c62885c911860c1c1898c1d18461d7435c873314120f343318b550cc9282639985c91822165c05e91cb1412025c8528c171ad22432461c02b019a31445dc803d0f7a083c10b81f7184e02f404b8c17074e2ba44618c1c96ab1a14316929d0c2d0336192831f0f7a1ed43cf8b5b089e2ebc3e1859906321d740668bdb17aa30145e88c810f1a1ccc5f9854916a903362f386650c8203349488bb51867055c05d4b5b8e220c7c5d787bd0f6a165c3e185991a7a0c9418c879f1b5e1d7468d878d0e662d6c2b38b5495d331445d787bd0f6a083c10b87c3060e0c040fb8c27074e308c1f68cd291871ef43da8597041e085c2cc83ab0f1a0e1c0fb879f1185143e28088ee819b0c7c10b87bd074e2ebc3da87c3199634cc192830d063235d43ae879f19e2343c3c683870e662ba2015cc330e2211b46198baf189a00ac2e580cd1add00ae5d78c33189a143c6428c7b1b8e32e42cc859d087a18b40668d6f0056341444883f709e2365a066c50b019937f615c89d89be71adc3734cb98b3616742fc85f71971341641b86c10d6e34141888dda906b0134496450f98661c4461987c70f6a165c2ce86a90a1e313423284b31879143e5d7850f019a11b42348d6e8a1f352c2cc859d18f610fc21e80150c5a16f48b2846d108617346e38d9108d217dc6b788350a1e1adc6ed4dd18966357a6e4c4b31b35368e3998a589a9b0c7c6a64d97864a376a6c4c6c1066a0b9a65ccd91084e32e26bbc641056535a631c88369ac317e42fb8c5598aa109c6354d4f8b36167465d8420986735846a74c118b3616742fc85f71822109c6194ce389fe338a6b0cd691ac2329e2858cf69063166c2ce85f90bee329c2138d7a88e720c42394d418b3616742fc85f71937326c2138d529a2f350408b88c0997f166c2ce8cbf084e365a201c043080533de3da87c319ee345a6b4cd4f217a358622b84691ab1336e9a18cdb1a2d353e22b8c389a9717348854d418a920a7269fc5990b3a456a208c0530bf61042696c6b7187e43e2693c0fd09692f0e3e387b50b2e167425a8bc30965230646088009a4313a429e4d178b2e166c29e4d118eba150a59ed1d70e7920be35c88270baa4d9c46c40c98b2e166c2c685990b3a2d2459e816926020324464882e9a131ae43744cff8a0621ea67ec05b22c933de0d08bf98eba47725d7cbaf1b4611545fc4ce389c246dc65ac5bb1969336e8e18ccd8eaa4772662c59b0b3a1af2661c6af0cb933064018894993b16dc9c24c878bca485a5fccdd1175e368c5fc85e519392fe66438bf9175e368c90b8c9d889e35a2643cbaf08ae368a640c50510f531ee2cd85990b3a10fc21e801918eb17042734c6d863e1e82633c5990b3a028c325844498bf011443340cd8b32167421f843d002216e420040c9819203343fb4c5b92321cf262cc59b0b32457a62bc135187f47d43744c2986a60d541778c1f84e6170a60cc3cd0f3d2f868af851097871aa45dac221041e1794994921702052ebe2cc859d087a10fc5d785b900220ffc6b44baf8b3216748ad871117f211ac6e84b758842107c00785b707fd2aa615c826690f7166c2cc887a91df1b1c8db487b823e138242dcbe1084e2f0a388c5990b3a1afe31f843c8d7b016c210466d8ef2072c1d3440b8d7e1d9417443f980ca48b21c7c3c3235d075e3f1911683a30db41aa4115a2d20ba2082d2df10b5032e10381048157301c06580ab022a011401c80431be2044c35b84e9003a004422b8e0f0886151c26488c5104e074208ac01d019604544848841104a07460ef90f882cf014c1334115822a032c2eb80ab0d6e301c2748039008600740088259107222ec2648547088615246ff41158156032c60385d70d6e13a400e8259107e240c374878d09d21adc2eb801d008600e40898259107e240c374877d0dce0fe408a8df70e66380c3c48e050cba1a8c2318e00822b010c01c8113022e37d417f8df88157032c603803900860454055811308ae37fa055cc070196045435b84e900720114021801d001e02ac6f88dff0bae022c88c85bd0c5a22ec41b87f7098e144c2058c1e8157032c60381d102ce175c31686b709d200744628835098e075c20580ab1211075e00785bd0a26109408a803908ae39420e8caa902cf011401c811508ae383a08ac039008a18fc0b381d105c60074021803909d2192c31f862d0d6e175c0eb82590226045441c883f16f22dd47028df310a220dc481892922da465437486e70cda1d943e7871111de21ec1c741d18072010c0e881d7022e044c6fa41d789d2175c007801d00721adc31f864b04b218b441c8837117616f42638513084a11b47108e530112102c3fb41d1808a00e431f816788da3842065c039003a010c7038113008a384c60384e9019639a40ef8c28819700e422b8e5d008a384c0218e0702262ebc5d98c0709d20fe400e8011097e18fc221854718ae214445d84c9098a16cc2d686b3176a170c60c8e230112465415087f7019630fc0b38e6722522104412813703ae0744102887d0d79315e60380390086381c089801d103a13a464e46bd8d7a1b041c74c3f8c06180470c80531ca9205641188149853) (q (ReplayFast.packedGroup 6 0x240c01186b90b9a165c2cd86e7192a1cb40bf854291df184467f854890f7166c2ce8c9a90b717a484a48318d820b9c26393050e2e48122fac113022217d45f986d30be51f0e8778bd0843b17346068009261900ae662821d1b0200ac2de85b70b3216743e180fd10b610f49948d7b08a6354a3e1ccc5043a36042cb859d096908766628ca1043a1a5421385cd2656094a3dec02d106117d62cd8599021e044c2738bf2885f07c491f442d8b36166435b86b917e6457c2f94221805a095a015ccfd194200ac10ec27d18d500ae10e85f30bea173462c8bf319fa109c308802b19a208846a9842d10b634fc6bd8639182e32fc35b9332885b33f41108d53043a17cc2fa8bb90b9a31645f986110052095c41f8903182e2fe465f84e90e6637ca110ccfd0442216c229846b1af61c446c8422199fa165c2cc859d22b635ec2238d271b0100ae10e85f319fa328402c8611044200ac2a4885b006a047404b801a844333f46338d7b043a17cc2e68c5917e600b412b8841112e08846ad8d52844308742f98c5917e617d45dc8cfd0c22088460b86b7197d08862e6802d04ae20fc481883918b22fcc21388370c5a18c46c885e50b861b2465f873309ea1b9a10eccfd1942016421387c7044208743e185990b3a0b8c2fa835304f209f463582cf0b9a319c6bd88ef197e1ef401682571072143c5f986c1106e10b42178a708f7b328413e8c6b0b9a0b8c21386110056152442d887b17e61b0419180970f7a085c1d28253107220dc31682b291df328413e8bb90f8e1ed42cb87c30b3a184436b87330eba0cb4194812d0056216c04b81f1258203f46c086af0d2a2cfa418c5cd15722d4a2faccfd17c517ce2cd859d16e1109e2fb85f90be2184441884271a822f546508281170a17cc2a488c3194d17ce2fb85f911de32fc2138d4116c217d42f985a90b62166c2c68599004230145aa82551072210441f88bb104a240c3988ce317e51cc608984f5098e04d426486e70dd20594398876324b130162fb85f90be22f54650827b106127ae0f0878d1a5923be2138d411062142466644278bee17e4602842709d2232e27e84f3197e23bc5f94427980a17dc2fc883106b217d42d485b10b3616744f58cbf0eaa302c2138cc5170a232c1828c8e981730142d488310bee17e44f58cbf0eaa0d642fa85b119420a045c288cb060a33d2465c02f07ee224445d810d0b2e166c08891d305ce05fc0c0833d0a7e21d428088cb17e6145c26349eb980a00bc4f58b550bee17e441885f50be616a42d885f10b3616748fe87311816107c6504c0b805e0fdc44a89030dd247f45b0859b0b1a16742138c0b11d621cc608830119e9304601783f71122043408882e725e2474a605c59d0b36109c3c18b6b862634e25b0c59b0b3a2dac2138b6093d716a44f54c058bee17e441885a90c2203342a48b5519fe230c0188bf31b0632fa5f1c28119412f46016813496e333d42138c8e906317e42fb8bb90b2e166c4188c5917c62e145e8812d0042470c5f9811316e12fce2cd859d195e109c6c34bd197a220c430883110a912f463088bf30a922f440a88cf697e71ed43e186110eba2f8c2cb859b025a470c2a14be38f6a165c2cd87c30c222f8c6888be30b2e166c2a187030a792f8e4188c590bee33146c38bf3182230145f181130bf22ee42d4861102fe04d44118825112a24446058cbf182e0fdc6a04c178a122fe2605c5a90b6243125fcc7b50f864d0c5fc4c058bee17e427484f309ea35049a18cbe97c72f8c0168b5497e7067c5e84be38bf217dc30880cd004e00bc42d8d41173717b490b48318bf217dc5f18c11180a3284418802d00422d5413e8b9a906317e42fb8c05194220c45aa827d17c62fcc60885f70bf22ee46028cf50222165c2cd8b8516e314f40c285f70bf216a42d884e916e204d46a088250a1224448628cbe980b17c45ea48318be22f542fc85f717722f8c5f98c11043a1f0c1a985970b3633d40888831170a348460648318bf217dc65085f10f8e088402c8279059e319c41887b50b2e166c3e186110a8614f43ae8509089e35025f9cc110f8617dc2fc87b50c2205fc8e18cc5194233d413e8b55192a13a48ee875d11de4d0c6c384f31a812f8e308812d019a2f440cf829897ab166c2ce841e970b166c2ce8b9b084e2e125e8c5970b362f44286853c97a318443da85970b361f0c6884bb98b36167468a84271925216e2cd859d10b52d6e422880896b317042dd866496ab166c2ce8d6095d3025c15848c38eaa230a520c8111149230e0d0850d237521ee283887a8a9300ac5dc8549189a230c52085092521230e0158bb90a9231344618a41985a1664371844f1871230e5e18c51118600ac5dc8549189a2ebc0668c0b0b9a304461e8a41185a179457488e70ffa2d4e2e68be295d3152462687c70f6a18b43578660948316643718447187115260158bb90b321674520844b187a2f0c2a44a41a2b630e2504d29d0c31230e2cd85990d6e1ae4621915f183915262288c2c841f171c93440cd8f7a1ed4066820f18da083c0668549064a230c6ed878f1a99230e3c4878d063e35222a4c20f019a1f1c3da86a9175e1f0c19283190eba15243468ddb1a561ccc54d45498b2e16645a9856716b1083e066802b177231342ce859922b6115461c40cd80561ef410782170b32) (ReplayFast.packedGroup 6 0x3a2c01f8d1517a6025c682829285931eec7cc844b08ca3e4c7458aa3007e45341648d148fff16e43d987ff0bd220643838c8e90333dc4235845108ba39fc7b98cf71ee91ffe3dd87b30f3a2a6464786d98f123dea164c681090a2d5a15fc2bf0591130604b80b8857f09742f48f870dae3de430885bb0b721eec1bd836306f20c743858707060a3ba46688f5f005e1a543498f97057e326c5fc83a3074a3d4c1498f91013e072c0e18cc51a0a13947c68e891f363b94029808b1a2d0afe088802f0b7213047a982931a3633147c88f8d00a60afc2298e88857f341441780831eb21ffc40c82be89830d6412f8c951eb20e1c5238985144a4bc438a8871194d0b2612e86110bde0b2414980391ea617e47d087bb0f661e747bc85bb0b7217141bd836306f20dcc6668d2d0d2a3e5c67f8caf1f223a2469582f106063ba40ee84c107321b6403a8101237207cc4df82d513891b6625b80810d023282260c3851eb24a2426089d50db2275a696c78d1531333630885ef00723d4c3dd87b30f3a3de42dd8c8f0d2a3e5c68d8cc525163e447c684e900a632bc744808b242a3ba4197802703ba0bf40878b8d971a04da657c0fd1a0a204e00a80808593097430885ef0502384440a8f971ef216e42db836305920e1464d83031dd2008467f8f9117a63a2407481dd011602bc4098851199a463c13c8ca11eb12f4e3dd803f195e345240ac69514cd0b267d087bb0f661e7430885ef1ef216ec2dc8c8f0d2a3e5c1648e89003e03a464a8f59011234ac17e830302523ba47cd81dd17a6205405742c98c2217bc2dd85b70f761f1c3d987c1007e34ac17e8019002e048409280b904f203fc1644d2ba42a0cba693c2070426040a690d075210e114c76c4d1b8b7216dc23c91a30d0643742204d15874e4a240e380bc96b700940268ab716b601b2688c1bf1a1f0c141d24d0581fa00cc05c4cff8f7611e4551844099fb08f40f94cf788f2453267ac05b0845338e08682e88f5b1d943d64cdb8d7204441744cd3908a2ada668c7bb0f66323c54c8373060a295c1d283b3037e274a666c2b7058a21947ac4cc588fa486265fc301074932e606a8cb5847a040a657c2c515d1329e48b8738991f2a645228c8f075e47dc52b4ca3809a224444c8893108a20443fe91aa97f31eec55183a3074a0ac40e5868117f1328600a82b099371eec1d183a5058a027c1584c95858a0aba649c93d12960ec44af4c8f93a64b4454c4c85837604aa287c4f51a5904162878104831b08cc0c64c818b9243124f5c4ef13d531ee2e3934c916312744584bf38bfa2fca636c5cb2411075e1ee81d697a7009c5e94c6b87b2328a337c0cf0cdd2ee63eb892682ef05dc5dc48c38e52230a5e1d213178507460b781d093b700c44ed4c6787624c1a62cc241250d243e1ed890e911f1f7c4474c55825a0332283c5072379314606b90e2989b166485a4c4386e60f3a61ec2070426042261cc03f244117d627a85f4985b022431982a0984f494415642e58b960b92611c5fd0bfe1f2a19dc7150675307604b8093059d305e2668c118382157a606c7c10f761b548ed4c0b80c61082602c211041207d25fcc64308892fce31d85db0b852f8e302842297ab017c1114bb984e20d525c2c23d01a6088a5b8c2d914952dae2fc826696c341643c4905a96ab0c0c17f81f6967f447c03549bd8b3a035c11148ef84620622465c60d22a5230e28092ea912b119c22a903c90f719e42e1466b818a127c335847490631b24386482f812e0aca398c7b30f761e6a373c24b0962042236dc23f07d91aee11d924b00fe02cc05890b703551a261ae835b1379186e3eb92e68beb00b469645f38fae08cc94193008a9300b435d44e1901a208c09a442d918e245a0edc90922d621920eac8a3108103260108dc2805713842a4802b0b9621ec02285c5080200ac2e48cbf0b9623ba015c02b170a18442708549019a008430d84e9019217b40ea8cbf09fe2fcc0ed81851772353c4f58b6a83b7186c06484ff17e6075465f842d09d218442708549019a17d40158b85004204d440e8825021a22ec48884c70dce1ccc5dc83010be60b9c0b4883083ab0324284861a819321ec30d84e900562e14491889512062264448861109c2152406680210d1232fc413810d10f613a42fa812d16c2166c2cc8511097e457c21685f311b247f48e986e905ce07540ed882f0b020322344c87b0c3613a40158b850c2213842a480cd0d12061418d8bb88d1317d48e9461b8c2213842a480cd0c364db4465887a8c3713842a4936d10f600ac5c2892311261ff421385970b36186c29f872d233d186e30884e10a9203342fa86da8a93166c2ce8c5489c3186c4618cbf09c22fcc0158b85004617342cb859b0c2214f467b817f0a9217d427a933e8c3700ac5c280230b9a095427484e117e6230c65f86b700562e1401185cd16c2109c2c686111072210441f883b1176209444b89030ffa248c30c861b10f61a24397850b0e621522461c02b0c222cfc2a4824f11860a6259fc4e117e604b459f84e909e6336c43d4b3f8bea13845f9802b170a008c2e68c0d167e17cc64a8257030220e408688bb10612cfe0158b850bea30341828bb891df142443d44e189c2143c65f44e18b3616648af85f311de2cfc27484fd09c246dc65a887a967f00ac5c28c91107e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c4938da28d270a3c3488f690bbe3d942dc85b702c20b26341847908a23d9a0b0c26b145102be0b0829902be02bc191870b05920ce65b8898900fe253a164c5e905921a347738f8509f22a041b08a4e859317a47c38ee909f2297a0c1ca5905aa0d6c510826b146d02be2f7816105220a64057826305921a443468f950672343c03f818286731a0413584b700fe261c173c35d13050b2686a87331f41098e6a0807f132d02be14c85ef00720a4402c817f0102060c86180ae830717bc01c8059010205842dc85b70d0609e40c186910d1a3e5466284ad0a86151427f8a9e830743547d082c90e660b5451040af81ca17bc0b082910532171415b826b058a060c348868d1f2a3e7c7738f5701fa3a1c0138089185a216442b8853102e240c43080af05b6194c09783610dd5060e86a8fa105921ccc47241619eda1a347b5415f8f661f0438086270eb900361b9800c810b29a44938a28801b0afc17f8315062e0d6412e83ab0b7217143348693001a177c3ad828d05060d8c1bc80850d221a3c0af89971ad2261c4c183d305aa1c544c086811936262c2ca816107ce2cf4444888713262464474824b0e6e34ac3bf882f078626620b0c5b9044a08ac6958979078220ba0afc6690b8a0eac1ac8317062a0bfc349800d0bbe1d6c042868f03063bac76e8edb0d72292c16a823107ce222441588ef02be05820c1c6690b8a0eac1ac8317062a0bfc349800d0bbe1d6c042868f0306384c7058e0902221ae419c82d504620f9c444882b031605860b1816105ce211c13143399c262dec5bf866914b2289c38a873d122e1cc4474878114b5060e347869107560c5c006875b0d260d642dc818314960b5416c83e71a9e222448c8da30e7a1c5450689491466326c1258d2b105e194c1e18a38866f092c2dc85b7229e356a042cf871f423ba47af8e111ea600bc27e8111009a021c0428d69026a039440f880b00d502160c18084810f03c45cb4085810a1f7434c408594b22414513400d87560c5c18a869305fe0d643348c791f3a31f47738f5d0d221a3c0888f9506f60d8c1bc8339132e35a44c3898305aa2604340898b11460a0466280fd1ea23e2c7438053066e17ec0138267109a2094006813108b2021c042822b08e5228e38a829304be1cf40ffc917123e21c4446833d03fe0f9a19ccf9d0d223e547cf86b90d1e31f463c83590b8a19a463f8069050233147a88f8b00a617ec19c8a4b05aa08c413390eb0c5f2134451912686731a3c52c8a3705aa08c41f3833904ce221c47490c10c5e239a63fcf9d02223e7c35c868f0526097c6d1892718fd368e32987311535365e1ca809f24a131fe173810d26911cbe1ca82b28d270d64334868d0d2631fc6418fa106f629a43978a4b06f2262411883e7110e23a4398878114d536463eb8b3c98b70f9c62d88889b0f08c46a74d8384722cf26c0c097059535ee11e824b13a135d690685a09ad3261c16c8932921708e46a746998d32242c1f34d2b9a56358610c81029ab7042c06b86829a9f1f7c914888e9a9b292c16a8a129a9309248a44d4194b234fe16c895c9a7b0b5c5094d3992ba0b5c5104d119da203a47304d0f9a1e0b5c16a894c9a1f284416c8946991f296c16c895e95474b7c27342bf8f660afc5518c8f07d61eec12e8d0f14ae34441f28f6b0bba1e749ab8f6e9a231ecc1f58a570f763ddc7b185dd0f3a3dec54c8627152e0d8436f899514fe05441984d0f8f66323c1f585b90f76343c68885dd0bbe1e743298a5b05aa0f945118f650d0211ac2288e7d229a3d9a59ecb3d0b4134b60bd826b06a9344668787b3191e0fac3dd8f6b07ca194c5528a5a9a1f1ecc64783eb0f761f047bb8f630bba1e743298a5b0c4e0b5454d8a2306ba0d8451c8999199b09ac0e84c8f8f761ecc66685dd0bd63ddc6968c8f14ae0fbc8fb820713a6344468792d0991f17ac2ee8f77191e34463838a98991f1eec3d9877d0766323c68889d29a5b333469685e90bd617747c2846b1d0d34b666685dd0bd61a447ca85e91f0a16e467b84511f1d34ae2dc85b70f92349c08189bd01aa1a0a68dc7150e79345e23384551efd33fe1d68a4899a30c0c0f94ccd8f761ecc3ce8ca6995f016c8d44ca794ce194c5354ca1a3ae16825fcc1bf07492a8e15f8aa319422fe412e8f6d1f420f943d983eb0f761e743c68a5a994317742f58f9c920b1f544824bf994ce0afc55187bb0f661e7412e8fa121aa3e1c7ce837314960a0c16a82d917f232847ce82831ea60a34708804d194d32861418f53051a3844026836306f23282653cca714d5241638a86990e7a24644824ca7a1aa3e1c55183b3138e38442e287bb037e0e941818ee909fa2e5a650ce110f761ecc3ce85bb0b721714157882f0566325416381030022005400c823d23720cbc0ad84e9172d2fe6650928917f226fc1d98a229943325464d8a23075e283a64dc0d5059532564af83af12952fe61d382130595241e46f89070d312a8e82985e11ef10afe55182be97a7256c5abc2d3143d2a8e3468a66857f1ecc15f83eb04ba3de49c48f6c85933db430887b30f823e843ae8da2857f0b2415f481981aa1ffe11e810a85931a342dc825d059217a440c870719a11b6636c8f7f08b23a0236cc46b08a23a0a164c7ff0c2216e43dd87b30f3a17bc54c86d90f160b2467f8f9308b2) (ReplayFast.packedGroup 6 0x370c5094de3a5ba1512038c01d01ca003412785b90b8a1ecc6a48299051e18442ef862704be292c0b08a6905aa1f74509868104d628a40388e2f1c6a11ac2288de3229a38c2038c02304aa2104407892700e1370e3408d5a998b0b5450e4337803a003412787b3020e0cdc6628dc31a920a6414785df0c4e37aa0c1c361030537ae2dc8a4b02c20b54816901514261a04228914d20453316532849b14ba1a0406b8a1302160b546624d4f8bf61052426c1cb03861392329c00d003a370c42682830bbe17743298d4f1425194e2dc8cf7003a039400685c50f761ecc64d882f1bd6194c53583c30f3937ae6f58e5b089e39326f5c8351f5e113c7db4dc3909a177419b83590f761ecc5328d3905aa284c06a8dc323fe271c4c48d8707560ecc6cbc79d14d521361ac884d1a9f0b5469cc373149533161248a4a909b093c14980e5198a284c2dc8cf70b6e213412f85c5058a34e43468d4f1c3e3964432885110720954018802d1c9648547014d4f8046095441c884110a2203c036804f1fa6219483b4d398b7233dc2e28d391c2e396c4328851266134e6011825510722104428880f00da013c7ea886520f1331607285b90b6e1eec19b8cc50d062ba450e80d70216081c11e89bf1a7209245084d398472353c1d583ad074e283a662c24f052616e42e2868104da0b145f18e5f2112398483f88e58046324402791209027203c036477f8316439c39c469785723eea347c17b06a900760068f49003a299a042d2f1145500763d982bf248e1f0400e86110c4e1a5c348868f010a01a414682852266452410483550efe1a0469c88130e2a3d7416b893306be23923bfc7b32292082c1f587811989021600e8697057e093c3bf868f0b7216dc34186270c221ecc9238373051e097c13580848d2f00743d982bf248e1a5c14682850f021dfc3d9914904160fac662c5b90b6e48743414697857e1a5c1b98d968d2f1a5c7bd80ed129d1a5e6f68f77093f03c44a7401d8f660afc92385b90b8a127c3c086970d1a0074885883910a2211466284b70d0211e422c82b11fae30b415c8fb50502365e89984bc998b1a3434887810b72331434082b11fb230b415c8fb908d6016470c9068998b16e42db868319ea0adc83e8c2d1fb20b140b38fb8803b1a3434887b3248e093c767801d08f23b246f584511d7500766628ec10f66491c2dc85c50b6e1f243e3868309760adc8bd9133049a0a047468d9700a617ec88682670102211400e91188d2f0afc34b8ed7129e1a640768681211212ec732c37322651a5e34b8d4b1072211434a87b3057e491c24f8781129e1a6416b86811cca00e4040804900b22dac7b94e658d2a12dc2dc923a9bd700e4040805910a70dcc14846978d2a3dda24fc2bf07c6093c2e28293093e1a443468deb107220f442888630d2e1a6415b82c505b630b40748e1e8d2f214c767449f849e0a4c12f82bf05320e041b487b3248e3e2c34a8697093e399476b868101d23d427c5c8531ef734444a74f7790a63b427b9c4b71f75337e66f88389ed7005c0404deb84aa442c0118dea9ebf293416c89509e933d2479b4e179c420b1470b4f5d93024b8450e4f5793124bc45144f51902634e449389329e931ecc7a0cee50175127e52e849f129d3cfe9b5883c9cbf1a3472f8fd90046095441c885110ca4534840499da02a3cfc018899c9e7f3e9c80f81678bf6059a79bc2bf14cd3cc651382d91291356e0818d5b020d1d8e3b188ea84ef1f243e390b92592088c92881bb04ee006a773c7010a661d6c1fe85ee954b1eec3d98aa49dcb0f1c8fb4edd88460374165462f8bf6014c31782669db7070c858439187220cb2743c84516d539fe3ec8e529ccf097414c4e5da15e40b4346902a9b47090c6d14e55878202f2729c23123c939460298b6a91df02544774e23813202e270cc0390101384e7c38e8908a63e42707c0570a49382e0e583a89c13345c7c8844f1f0d360606c8d808e171f64118870a941317e45044d978426365c1654e0180c614842124ddb8d1a41aa6e3cddb1b8d37fe34084b29be73cc427b8f4a9bb71a543488f489b8f3d043468f3e9b8703543408daf847a368e259810a9ab7092c2594d3d89ca1492647c3c918ff160454c4c798fae2dee11985a08237003c08d49af86b20dec1b18379152e28d44ca87d90e2a08c41f3888910e62464978825f0526184439e400d801a299a482c4951b0d23be0f480b491cf058c92a48e5926625641198b3c914742ec133485984ce215e4d782da810b02144c448538d321a0425b40af90a61a4405748539f3a1a547cb484d88fa01942114847812a07a405e48178a4e107a15fcb71129d02be3468f94801b0afc00680af07920f1c89986929027283416b89488f030044409477f8d021a6669e894e8d2729ac4e3858114c90b264cc89790b02264a057c00d04ba0afc3498339015d07fe687807f130e0b544c040af857e0eac12e800d02be02bc0ff828f02c329a452582d506ba058450941ff8bbe17747b68f650d321a3c2ef8f65051e29a40ff86911ed216e42db82c883ff097c30881610e2a1cf40ff8a4a8d2702bc0af869302be1cde534836114951a4e2ef85dd1eca1a4c34ccf6d0d223da434c80fd08d639f234ccf6d1ede1cc43c48c8e8d273db42ee8611051e097c34c86928e174bc499183e68d33)) (q (ReplayFast.packedGroup 6 0x491c1f18681131234e43ea82330b42237446d8919115e41f41b990a586be420671792e1252e346a83ec9490cd628aa83bd07714c941e61b983c907d541de28982b70c5e1f543e08d2d0f66491c4c48e2f145134e669c8d489a5b0da4696503585de0d4a815c6f10eb91cfe38b81690f761f0446488730e7d203617792408f4f3e4446e891911b6163c38987a725ce1cf4474880d0b921e0c401502582ca17cc97384f51ae93f5e11987db0d2a126c53a90eb14dd1e9e1198f9111ba2324415871302ca145c969818908120084036473f8a2a22cc25f82e30da91cee39f87a70e753e567338a4a9eef25741698a20893312644ac4e679fae284a0afc1c103e900360af800d1eee189403f83791ccd3dde7ca800d14963ddc7ebc2d3129d3f5607182229f2b057c164c7b3248d057e00682c91f2a196c31286ab09621eec3d9815f0e0a1e6a0afc15f0a893f4e04d82b09f2b3e545354d8786c2361a7bdc5431ef615127cac15f1f2a29a27e4c17b04f13f1e57482b10136040a7ccc5710afa2a327cac2c9001a4c5c7ca800d059219d433b85b90f763e4c7cc4fb589fe14927cec3b313a13e663968a4b1312299439b8d8707560ebc1d98a3d138e06fc11e9289074a2ba4158809b05d6040c514806925c13e567a482c89f27299424a8a5c9ef7133454f486190c220ea164c94f001a0b241698f7685930b245254f5180b20202633d29d1739285650883611b0e0eac1d783b3141e26fc0df83a505c60bac72c8a0c82bf0dec0af49dd949a0b4c50a481b93020b4c4c3449994aa0b4c50e42c9801a0b2424c881b0cea21f64a8849512b1206e1b9890e8947277439c4499801a126425182c90c4a19d433b85b70f661f0449989510b2a033c4ae825d03060dcc1488299127a0fac8998059044e0eac1de83c912b209e47c8894b12be236c0d887652541126631286750931128e164800d0cee251a24ccf510702178c89984b50d550b2600686250cea19dc2db87b30f823dec12e818305920dcc1f5913322920a6414883bd07920894104805904f20d4c171881b09461264539481b80d2030c40d887d00d2030c46f866701e602b42be89d690fb3e4497a481b93a22a5452180ad18ce03cc40d887c9f231f5c2d04f8f815a271a7c5c019002e038a7bdc00d1eef19dc509462385d64402164c6230e023d420c1c3c724d500360c187b3248e00340c187b306e60fac89983c9078e0b227b9c1690a2936066c092509ebb2a4c1af8a329eaf01a41494a41948201b2006cf5702fe060c00685e70bb6178c2dd87b31eba3dcc1f58299052201640408013006a0ef417e832c9ee70dcc0c14f5d801a060c3d9836907d60f243314f57801a060c8ba86629ea31ecc3e083810eb93d263d9899c9dcf058c3ea92e125d21a54416891d1a353b068bb86629d1b169c103855e9cc308f44de41838306299a6ffca990b02274a4d7c36306610e2e119838a84ef0d7468d4183857e09dc4d7800d0bb6178c2dc85b70f661f0403d8e610d06198c9ac8a4b00fe179c2ed818306721ecc53480690bc61eec6ff8a2902c6385c73f4e6184961f2406b84ad0212007405e92850cc537fe2f385db1af709ac1b1829084ef0afc1ab82771bfe35321abc4a114c909de00685e30bb61ecc3e0935904ee29a20c1c35903060a4213bc9af001a292c13b83570cc509de03f8d4d01aa01d43e482771af62744084927f0a8509de06a807b00d20ce44e392e1047a28a4084826b1b0209da1abcd4d0d02297453280690f820ce439b890525c20eb45148a3d04d60d5a72fc2eb071d0d5e175838f04220d5a72cc1630675392e171833a9c6b15842ad81c509c538c63eb8e2f84664bda70fc7db0b4138660b18188935f00342f385db0532178c70c8a570cc61eec3d98e17135d3866695800d0bce176c149826b04be0a6452586630fba38641bd8a689c330d642f183790f761ecc4c48f57046221c444383e71c2f0eac3cf4deb94aa261c1198dea9c070ecc51c4deb930e29545138a4d14b21f6c24d92f69b87343c4ad8b5796ae295a695cd4d14cd2a964c3898105aa26524cec3731a91241e090832c8ca704640be46378e2a0d7c39e438b8fb6241c2d041ff8afa2a0a042c5a111ba236c43988af08ea021453a41618fbe4952006c00d14cd01c60928222803b035c0ff400d80e20074006816107160b543ee8a130d0229743298a65093618da329c07b049e3b9c3408a5d0b2a01fc4c4835900d229a41b18a290e2a058c11883d30cd2394c0c583ab105220b455288e9123a29ac3c187388c6f01fc4c4835900d218dc534836f11ce28a231bc07f131201a4970836314510e2e69c816084c71c540b190e882c3057c3d9801d1a9201c403f800d049e19a4329829104be05844c48a4b14d2397411883d305aa1f7407e8a1304c60b14135868d14523d5c6948ea51f921c5443888731a96221c475883907ce18dc1c588512329098e2dc85c5206a3a8c885883910a230b422c8fc7204a0b1494941ff812a02644de8e010915060e0c181ff04c609ac17346538f6600746a4807100fe00342e285b70bbe0a144c48a4b0e6e0b545098681193633d452e8653092e2672329c0fd1e4e0b7a19bc49b25c10b7e8538ea51d32114474e4253856e0b7c430883b04a501c6533801d066e124c03886531a56082c1248a4b05aa) (q (ReplayFast.packedGroup 6 0x62440288e9268a0444047838d0a9e22740dc43ef84663e4446e87d7141a476c71784090c5d0f564398a2723b6058c204833b14a20b8c20342f98af6293a15ec7bb037e0e9417c91da81871ecc0618a9306e645241f5823f13aa0f242c08a9a8187152c025800d0f6619a43e080c31522256450e89930cea08bc1ec91db14e616541b9914907d6082411f89d107de0f245218a9503621f3c3b290351466058c38a82bc81871ecc1b9914907d608fc061897907924bca061c3730f660fac8a4823f018624f41e4858112bd030e1b987b307d6452411f82090a960034061835f07aa27041e4858114710f563d387868187152c3d983eb2292089411f87870cea082400687c1018627248ed849d1f22237448c884b206a2702061c54b0f660fac8a48225047e1e1c33a82090b1e012c00685810f4e0ef41e48a49144629dc51c83d50362030c24e816322563e42425c7d721011e9e3e0903523b51e1e64789d28f0b0f243cf43ef8f660ef43c1820707dd1e0e3dd83a505e6476a39ec1710a751ad633582968c6b18ac14c454b8c6a1ecc4ce854a8d3318ec32f466b8bfa18aa31ac04b1a99185616a89be8c2718ec330454b80961a6228bc67d10f5145611c87df06ba168420488dc89370bcc1d2433993a60ecc54c42bf8f9e1b7c39c404b809619dc5334187a416061a025c2bf00960ce429c89888673012c15f800d0a5a0ce433b867b149629843ee919b09361a0452e859504620f4c33b867b0cd21f0432f8a6b06f61bc40d98a2906b61c5c39f888911d60f9c3c287832071126e37686610e610ce612692f8857f1454006804b057e29a419c853513110e2e2698c1086731f5433b867b0cc21a0433487c114961cdc52e83d30462466c24d859514d6149c5308713036628a4204888911d61e1c1f342bf94d2145433b867f001a012c15f862b049603543e487c70a96262419c851724860e2c05880b304da42dc8aa454b8a2a003428b86770cf619843dd87b30e6e297c8cd854b14d60f343d0454b8d0229742ca87d50f7619a43e086df036628a438a81630e72245c4389325067628f417181bf07820e9228bca5f0b0a271a28ac1fd057d126e98a8730881706fc1c742bf8096399415f41b386c606ca204c9190e7e1b5c97341b384d606ca203c7bb0f82133c37b86d48097012c532438b86f20a5a1c4c313197d0e0601d815a86df1b5c36a41b385de0d42042c56314a5012e042804b057e035433b868113120ce46d141698f661f041bd902a809702140258169066e003425081b2866f292c1ad8a28836708cc3ed867b0cfe1eec3d986690f8228a40b18d75025a292c48585c307560dec378832b0eba0bcc3088a3d07160ebc3278d9682d300343e0826b06de0e041a8404b84661f6c042868102d211c420492e50096124c34a849b1fae29347af8a75145601a406a8d1b0216247448f823d105a22344e4818903c2223a025c40902d24b94042847104661f6c2c7867b0cfe1a0400686691c3e35d446e88db10e606cc52c8a89146e170c1e982d912161c5c45986b3009623a4088838919c620220d9c4090466387c46e891902d24b943ed808508e2495433d867f0d020adc0068669066e0394025840710120f4c4858845036638bc55b8d1a836708cc5158a2f0366170a19bc2331c3e237448c88731192236c3ed84711aea163c798833707ae38bc38a8d1b067617cc97390250a2e23a430a8e5102221adc425890310d6102c374440982d210243ed86770cfe003451484a10c5629a471792e104be01a414b4471a71a4d7219bcd411e620d7c19b44098a2605a411987db010a1a0415b866906b20cdc0728a29094229a40b18e2f25c21c547c88d75009a2374010891900da1cf47438808880f05fc3ed82db144e37ac42f8ee719a6346a19bc2330fb6163c6a08f5f1e621c5419b849b07ae058c70f8e2f1aea237446d862f009a008448c88af11d219ac238806d1a361ce435a863510121854309883682d308cc3ed80850cf619fc340800d0cd21f041358a4b14ba1cdc2508b7114d20f4c6c385c31f221acc46e8919080e05a4530440786c61a3a1c0c2ef233506ce3598169a04a1e9a0b2c6d30b8502161ab81b3010a29943ed89150b1e4be411285a111b628a43d9838107d619a41e483bd14c229ac51e87172649021653281b30d020d5c48a87b3248e0f8c15b86690b1e1f6c0428a89132e29d451b816504660f5c38b85a111ba236c464887311d2145428b84bf0812101c0b4895d10b235241ac930482d3163c3dd8669018a22c440284290a9e06b42b18a8e810b07f40b4404b84664b9492a8d75004201b4025804f009a02120b4c7db03661a041ab89150f66491c2a5858f0f7619a44c589831266263c1eb81690e2a08dc06285a11162237446d8429119223a440285150a9e06b425f85631321152e3ed81b30d020d5c48a87b30466168446e891906e60fac8a48207214a08cc2d088e10b1e1eec3348a2b145e25242f98713116212fc21485631462152c47683d5077a289248ac369254609ac48a41b38d020d5c3d992470cf619fc00687c11a5a34e498192f907020894104820b047e0fac83b8a650fb606ca83bc423002a09b490e41b38b1e14942d08a5d131228a44a789c711b6170c1eb8163018a136440281b314c534e6534835714ca41dc3e08d2d0f66) (ReplayFast.packedGroup 6 0x316a402c0d300cd1f3e2fb8c7a8f5b008c89082508f4f01842f9422d847208b4119897a8f0f05dc977466b8bba19aa3c1c605083d1d9e1048d608e7f16dc39f4765a32e0a5a061c20901851d8e4d6822713d91d8657984a115e11cfe2dc868289af1eec3e086d509ae006a2f9c7c90f761f1c3d985f28dbb190c22046bb81ae12ca337c7c90f8e19a604a80930445194602f84228c5f1914158461b813e088a2f9d1b504f111d685b84750035159604a8093034a088a2a8c23b02920de48df81f700fa01dc93c454f82a214ea2a6c1e50179152e103928c8a2b08441a9442b8ce21992204c03b017a0e3600c815a86df08f461e81f4811f082404742f986e60faa164c01501ba4942160c6770c250a6e113924484ef0f040b441b785fe0c1c14c416985e62fe2042c35f06dd012e006804b053618a4339867102d2170a025ca690096021429a800d010a012c14d852b059209dc03f81b70c221a7c8ff821914ca090c29586750fae292c11c8a610e260b047c98b3c85830d640a881aa836f01fc12187c1036e29945308a4b0cea28a48ed8f930a2909de16482c0836f05bc1b6924103560c3414c404b8536012c98b82c1010a495c025c2c9036e2a4c540804b037202142bd82e313a906de04282f90592297c025800d0856126452a824300fe0de40db82bf13a106de3e086710ce6170c1f78a3306ba1c541bc87d90cea29cc2ca8a1d07b21eec334822b019e2a5437a81b714860eb40d883e71112222c4438919081231ac4748277150a05743b3861103562a3414c830d071911d609e81aa885715dc52f43ef86ca20321c6c4d90da90e2e50682d312910cee3378a5285930b2404242f9810a152c02587b3152229fc9238b5712b615ec4e982e386f20afe0a486ba819f08ac1d9891b0ca20afa042c085019e0a6c98b82c19496012c733429b8a96299a0dbc3c3036d0986536842b14f5074e5278a1705a6254a0dbc6710f760bcc17c41af82c61c5425140cf9cca02164c48a69010a152c025800d0f761ecc0d781d31522295450e86750fb20d8411891db14e6033c4e885450de61e7c1d583c507ce290c4458887110a21e40db8a8d09a631320dbc42b036e1d9c89b82c10aa1033e33a8a73019e476c11883610fb20f4c3dd87b30dea098414d8a3302c61e7c1d583c307ce290c44581b118d50b0625f82e318190a6e8ed86f505de30342698573151909868ed86f50cea29cc2ca8a7d025e09845198163031220a44388805067606b40d882e3071e290a130d1db0f820d8c1779035181a44040ae84bf150a0624889930083a706bc3dd87b303a60f342a287090f3d074e0d78085001a1eec3d98a4b03a619d413087091c2e11d2130c7bb0f6609841d5838d23b5098633a83610aee241453641d38a9615fc4e941af810a152c025800d0cd21f040e98a9114aa2a5433a87d906c208c48ed8a730b2a06bc1f78a43075e0f9c44393250e2a1c4c5198a8506c605ec81a41af8b2a1acc52a823106c21f641e98a95143a19a44e883b307ce2224445888710e6246442e829b1466058c38a870b067631ac99288e904c206bc3b089350dba1ce214dc0cf0f7619a43e0836305de40d41a8815d0422097c63582c103620a6c1d48a4283a702140e98361080d074e2a281d314d6152c2a7800d0715101e2be8a5a87171eec8ed838b1f31074e2a68545010a152c025800d1bfe19d42038a3914b6275c5118a7707ae058c06781d2880f1f5c2c78669093a0f4c2c089c102c61c548ed840705c60bcc19d87ad1385101e8ed86f70cd2101c60689cd09a61cfc3b189ce8a9b1514042854b001a15340ab854f0ce219d4339857d14b6170c23a836305de1bdc1d5832a8a9f15f454c454d810a152c025800d0f8237fc33886750ce6153452d89d7144629dc2e1836307a6033c81a815d03a73e4c0e9454d8b02271a24ec581138911d67c98d8688530ebc51243ef837e0f043c143d58b02270217cc78307460af60e382b08187086408540859e920212047c219021102162a5804b001a030c24c81b905f2023c042895b129a19d41b082bd129221f41b7c2331f22475c42542bd8cea259c4a3867512a2033c1b091db07b21eec3d987c112160eac1b7893d057a32541c6c6f50f3d0dbe1b081d302ba40d2042c04b018606e417c808f093208cc2a5800d0cd22d5c33a89dd018a12747c888dd11b624644578475010a11c41f7884b05a6289a042c04b05f21264119854b16ae19d44ee849d1f22236c3eb8669116210a4062858f001a1eec3e0836f06c228441ec91db206a0574108817b100a29442f984bf0a9a02121b7c7c100960be424c82330a962d5c33a89dd093a3e4446e88730fae00343dd836f05a6242c50a8a230756476c81a82ef0dea0574195812d1ae90dbe3e082331f22237448c87bb23b640d4177817b14a217cc30d84bf06dd0be640d893283733ddc52c408f86b2012c06184990a960034047895b129a19d48ed8363129206e44a9887d02c608cc7c8851511ba25544398e4b080d074e3eb82330b1e3e444858d7511b6074c40241b98f6615ec2bc893d12be0f3437a91e90aca255a047c04b018612643eb823306b2163c2a5800d0cd22d5c33a89dd018a12744588f9111ba236c4158873123222bc23a836307de0f641698a2707aa476c0b1871525c2102419d8d1b05f2)))) (q (q (ReplayFast.packedGroup 6 0x6d46418465177906d60da85e508c22ff245bc1c50bbe17942308dce836b16542c786951a9603b40da41c588b607146b385db095311846b641c588b647d423084631ada179c6318bd90b8a16542c78695116e322c6a881c5172603c425491bb117122de34a85950b1e23c447a87f9116e10342548d5101e207145c9520583aa1032901c5950b262c228fec5911625458627883f722c230962c885930d6e130a2b2cc2521f107162db8af90a32358c2b28cf500b62da40e2895101ae2d16058823d24f915962c7819f035214c4295852f1856343427a87331689071601985b719ea016c7008b690b7216342b280fb137a19a400d81c50892450c6ab4565806602dc2b28b62937b03ec4de51fb8132006a8fad1f508b635ca8fad1f50bca11846ec51f5a42e118c60151ef81260264427440d8b2a164c20651e5a2c2475a8eec4e922e5475e2c88593022613128e9c11f0035472e1b084a2916b013c207483d8a16100a0dac4a9116a20f2046c851011a0a8c0da87f6a38f1f9c1f551c3803e01b28dec8a52377210c648511d8f16173c32b50b387be1c7c3e546e78fde489425886e7223a42cc8a78c1d1f662f22567c0a3159d46de25780d521be45ae032916aa3570f343d151958e3a1d728c9c7ef0cea169c105848e801b00348595097a12e09e28b5c60d084544ae33b90df22560b328b4c5bb0e5545962eb932ea2bb3ccc2278f3a8d971b3c36587caa2ab1c843e586cf0a4945161cb92bea27717941ff513797563c9c06c82cea25703641594651a3521804328806521bd3d063f88f40a2431b1436187caa23f05040a991eaa22f176c31551138e361c642e143778fda0ddc891510b8fd247c438c86ed0eb90dc61b89234999b1c7c6665103895619d487bc7ef0d5d43c63f68d48a1df10e424850eb814e07ca3ffc23d095e035c08487ff095e035c6288675109e1f8c35686af0dc6180457d8c4c8fff12bc06b87fea1c707d405381d8a1bb175446c86b9187d43561e092888dcf035437350c580b601f48ab4783883e1e0c861c6090f954306611862aa1770fe416886810f0542d600d91eb00b20b42857c16f035504c68778130a14f4c7400d50a58b7e18aa84cc5bf0ca142062db93a2a0fb010c1fe46db8c7a197a1bac3c706ea1b6a83cc7bb0f5e1aa283bc7bb0f5e364c3544fe98f761ebc3564d938c3e18948a94b038c5204e63f486ae826704e4002813293cb044c0888fe88bfb17f46c9487193ca21c23edc7db0fa22c0a828cb331f3a2bc22fac5d70be940d601093609b7f1a746df502b8fca169a647c64f191d29163b78a44927f08bc49f41698ee605a2812c7e720f106ce39181b29cb30d7c72c43ef8e460fba13bc77304ed3f5e3b6922e8d1f1ca43474cf78c8633da239c59508e5383e02d8e0e9f6700cc07e8fb29f8f11f45f14fb7864e1e641964fb580b6015c5a14fb3a50a02f2765d1451d961174232844b1d6d3e7e7cf8fb308ba119474c4fb39d3e11ac80a4f9fa05a406c22f8ea49f23112c8094f5f8496169a0c3c233030d3d26234845b1d3d3cc607e86aa9d973b2c226845f20c53b2e75e84471d953b6e02d8be29d9317949944e87889e3b12733c5730afe2d02728c0a10aaa0732725ce351756006427191ee892f27bc24b89f89c5f0354081435786ae299a70bc243020603547e34ad595aa295239fc73f0c2528be5178a569bff47bc5d54deb84920f248d64dbf8bca184a5adc2b916b5368e85b91e29b2f17547cf4b0186622c041944d83888e3eda6bac50310b935860098dbe9a9f1adc3744d4d8e1234b26a0c36502de478a69cca9f0a8534b637e854499c7030c2a5810b137a1942668c5450a7605c42924b0f8e0e1bd48ed4495892a2c3a65fc2c50c5d1b4e182879c82531b4c0944c958ba6095a647c5d122c531ae027804d1f652b2e24a8aca92fb307c525422d92fa08b262dd2cf1a4d30a62388986983f271c1d68a3c97f308ac406499784b6006a39ec73d03550b9e23882e7132d29161e183a68ec715147da8542835f04bc113835f035d08b61168762945f29144e949a5a1322cba344c689145e0d844d24bb98e6e26225b8c313052d2d5e12e8660968714942a14b3d8bb61982580c11d02b52b5656a89d095b71bf43ae4a45875a291256ac3ad14852a3e1b18c2895130d8c0bd868f206a307a15ed1e1057a46ba4bec22d046208ac4be49e595120ebc1d989e495132b9c1d68a0a946f15142688542946322344474a2f8d122b52464c5fb119128ae2299022942b464c22b846d08d2418a4f6c51d02f9278e74f80e91c6509a6029826893bb03c495e49cd82ae07ea4bdc5890ae616145a1491d82c6249c68d825f123a25ec149493f8462089c49f490586c22412038c071003526763e487c70f4e480c13c41298252139249ec715127926463288524931f05bc3d3498b829246ca28ac2eb0a2a0e92406c71506ba20324bdc82d24f5259e0298d4e92a300cc040493d8fb2360a48dc2070b4d245e20c806683b70ae40ed491585de1b52476c695177123ae0f1894491c3113c2348ec89193014c4ec48b3837e33441d248b18bc61972038c7c90f8e04840384885838e3b6a43ec24b01ae12b4084487b824a42c243cc7d907cd21c64f68adb07622c0242ec11f02b521661d789e290974144346904e9037114c799480d8fb2) (q (ReplayFast.packedGroup 6 0x128c29391fd0b222bbc2c88b2d0f561ea436b8739123e223410088790756164406783af0d1605a44e7468b8b222b82251c7b10f56164410087a90b262d3457e8b4b0d1621a42c9859115fa0d64251835d24822b4a345c5910b260eac1d983af1406427c57144a58b1e12941f7c93904061ebc0da86c718221a2c2e0874d10ee12a43ca88b10fe21eac2c7854507de2c544fb8b3315922cc44b18af09273080c24987af0f6606d436384850d1616ec3f787e5267221dc254468b8dee06d2242c4891362213a101c58f090a080c252c591164d12162528493090a4a8c28c929e890b129449c8213090a1a2c3dc851b0abd24e621b84a5036a124c5af89690d8a06d42e19229127125a62c681b5094a25a42498b5f086e25b449c85c292db16340da84a512d2124c5af922892d31b1c2af8211042a4a0c89048b79646170c21b85608d674c6c01681112315129690682038406124c7af86b30a4e25a424985a704161acc5af8527041a080c0da85910b1a2c4c43b84a509522c5c2f18675252d1ace45b84930b4e081c101824123ea164c58881b50b26140486d85891649128e2c8859315fa0d844dd42038946124c10186b30e5a13a42d382470a81258e1ae80ce92831a546e749398bd212a2498c6c50d8e3042437c5e30cc91dfe0e587790749128e25186b384064832251c2032539121e3b687cb041a169a126c60115f1080e2c88487040649642968b2a8407163c2c88487164e128c297848701ae06d436b87ab0b22080410187a9136625b412680f10efd121e25184870d16146c24384a30d161ee4109855e8d17087c10c858d09261f2c345841709064af4591468b8a4a154c24444878f82128c10c84870a4a06d43638485257a145a251c6b30946124c5af81b512621d44437848b0d16123a498c6b309262d7c27481b510ee15140b8886f0916123c94186c7245212a2437c4a31262124c28c851f10de1204951486f8eda163443787ca92631acc251849316be13a40da8877127210dc4a087510d1612a42f18cc28d1710dc0da84e910ee163c33a89310d1525060da84e910ee1acc2c789410cea19ac9cf868b8d162cba4a0c4a309d206d42c68493091e146425485e30e1a1b14890886f842a157a359c4e9036a1634249852d10ee21bc4a0848f0a321acc254494189d206d443b8675273e12a249cc493109e48dc95e86750d324a92437c86f036a128c297849324621b5c3d5820104061ea495585a71ebe081c86d8519232624e425289f9136e2d945794939928224e44b18b65825e472a254c45b095121be2968a688d67178c386912116da2da427986b2894706d42c8886f24b214bc59589b3049a128a563c5dd0e1909361ac8ac706c22bbc126830b07d9128e2c88b2b036a1b5c3d5820104061ea424984a3025e48c44fa4b5f8cfa105c247486f8b22163c94646b38d8e1b2435985910b26031c5b68b6516be045c265831d118a2d9c4378d88958f0d641af9101158d4b466b69335175948a62f192288d171a2c22d8d6c8d1711743458d66a57b06d42f185e9246e4a966d384471ad94a5e59187cb109e1c8421b85c2a46f112c22e8d569363084c241856288034ca408341b5936216442c78b27252e10044d892a5257a06d491b920ca57b164c2c784930912146458f52a5a52e100424992a2a53f122424587bb253d4a8e2ad855d0f764a92950c6010a494a5e4d89266979b13345e6523789b2145a8fac59313e5246e3f2891a936326c429381b507f647d248dc91b243d47d622d84010892355a874c72123e12d762b18b238ee21dd42e1440188022d74591845b1acd2c8e5ae8401036a118c5914b5da1d206d422d846108c62d749098d6d01322eac371863f16d247d2905c5d709da1e346a74b5d8b1a2f645fe8b5d07fe18fc0088bab2416110a8fac58d241543a62c7859313622c7a591d21717ed26c690184010b26124c95591f516222bb42998535164626c41b090e900d203c491b896aa3eb47d42c99297253b13a42c98493253a15043f585a7048216144f9529d8a722c8a94bc4e909261cb436f8541048e169c3f28b2495131ca4544529381ae123a8b0c5d522c14a362968b26a50f028422150e98f56080410187a921d14a0e3e084810a490e36008838ca4d317fc934527b8b1e2c52934c7210b85499e2ca858f161949662c8858f1519492e2938b26a48b043c9a0440188c2100291dc03f013202da45bc5910b262c72454c03d0169100645488b7080148b631e863f0ab548a631f85c2916f22dc2749232916f06d41ff91f5007e22dc612846317e213fc91948b7808a00fc0da88b7118a210c64884631779100645481b523ea22dc2009229118a210c1ff80451922320a200c4e909f610040218c4aa45306d48fa8c251b8a13fc200803f243b118c5fe48a988b622a231cc5950b22024431c8434a41b164c2c78a84915335b430881b50926118c5ec920d115219843f7920f80961aba454c5950b2218b42de863d0c7618fc3208d571992024421a88a9113a10346a8920f245e298a907c0bb259e1234211520d8b1e2992905c6610cca19d43f1876d0f9632063908bba96431adc61288bb121a320245bc3ff242e4ca41fd8b730156071627f8ba4836b071445b81b50bca177c24986ab0d2a164c2c78b21165e149c92948b9802e056a0dac5e50bda) (ReplayFast.packedGroup 6 0x19dc37351ad8792471a1e5c373198508fe11f83cb235946f6108820903ed1e9633a848887d703843d2436b86d60faa8a5c36b0e3e0d4c104914a8c3b16dc2df861d0da5464e0dd814103ed1c4e929907d03e910b63898361260210b439c518b847e0f1c0fb516d87220cc2709c23b25911b6636c8e1282bf08ec0af50f7a34628525f1d2b117c60b42875c7cb0aa641da84ec477175541de36584e4a0d31f8c64e4fd58a3214427bbc6090e522be276dc79319393a3625890f693fb159c2bf857713f9392e06b84af02110e5e304871d15f10ad632483970569376e33a8eda8c7718ec31e87ca9b2f058c1af92e89b1319a47ea4d7180962db2603c677180d35ae8cd85c30c820b3a6b2d279047a088c08480b12171355631d8641244d34fe95886dd1a7d352622890229a7f3c9c1664d3581360274326443b81b610ea37cc6ed0df2170a348c6910d2a376a348d0690d2241c2697c24b0211343e52c8d3f152d342e9588f2699db0f8406c80a10445212e84e884a96d70ae43198b6b000e0a82675c68d1f75337e3f48168972319045c84cc790620c9a661c3c72341318606b80d1088130a6355804b0cca301e3f186ae97af307405e4bd38d8e48a25cbc7b10f821aba4f0c38713c20a8a5c8cd77055e026c168443b8876213a5b6c0d505a12da6040803705212d9e60383fc96cb035c33a84af109d2d7e320882e969f47440994b4d80961aa25a5c31b061e4402450c8a126892cc67c7894e965711dc8b54b29813a11ec21f4b258b7e16ec3154b13947e11dc1ff800f002232c421142678572099a57ec4770845132645d84c895e746f455a4aef88de2ad2571c26b05a10dc638f837086ff0dfc9874ae186b649da56ec2b9156d2b4e2cd926e957f1b3417e4aa18b761972515c5e30cc128862f3829887270e4c17e4a1f879a280e11e81f693f300d48e949cf8fe20faa24dc773093526ee3f88d48936f1e4c83b49b38b962e5a30dc2ad0136186a4d8cf1709e6406a4d5c129153d268e23184611d7925b631f844292d3188431385c28ca7194c11149418f72149249dc93b1d323a7c2238e9c927724ec80a844d202524ee22f8a2a85cf0b9c61449398ba2172c2ea908e923f172c6cb491b8b6e1092489c5bd0b7218aa451c71f06a52206176834e90d31eec1d247fba4f207ca369d1db0d5112a6255926284cf1fec133438b88ee32ba028c0511ad612a4440838a89530f74369438b80a212a468588690716031c10f83df07c2283419a835b19da26040a780a7248522361ad899487171f241f083db1a1e0e2c98f8bd290d3031c1ee83df07c20f6c5088a2711020cd415782ad19da1704675438b87be0f847bb835d071512a61ee80511ad612a4369d1a326ca2f5c22c8d54895301446638881095234bc18a84a91a5e35ac1898c6122da0762254c3e107ba283c1ed8a110f7e1edc1d583af070e288c3698cec80a30f74106821507c20f6c02883ab26b6331c44092ff1422283c6858387075a33b44df830321d6053a028c0c700a22e440268d2f26b62204663886906263184011831509520762434c3df07c234bc9ad8881141a0f6c50880c700a2097c10d820d1a160a3c1ad831f03562602028d35b11020f7c1f083db00a22844506828d1a160d741ad8a21130218a403f8d0f143d01460348d2f26b6220406383df07c2228c50680510626342c183886880a34d6c44083e107b6284469a80c704be3184148802906b22234028837906f6260473f8a209147031c12f88a303b20c5414848a3829e33b46b280c70f6e0f7c3e283e106260c84685875d1ae20cd43998aa0911b331c0638881094921a619a8cec85cf0f8c17347ab87e6116c89f47a99e6225423ccc231046a24ea37fc6a30cc51bbe15c84a88d17025c68245af8bae244c6a745ab80762b7227ac11309ea1adc264458d8bca4ce2254c089094b12942d585a911460a82252c255094620e42d788510541128e66f8254892f070412081f6890f08248a444858dfe1bbc2e14169a3b61aba067c59502d2033c2c88b0a836b180420f416982d206d429384a4836b128c0b480cf036a124c2428241250a48c40e089310f5e158438685b9229a316419181f4890b124c0b480cf036a163434587e50eda246c2d382070abe1b1c43b84a90bc6392c31f851b0b86121424386730b0a125a345c4a3092605a40da88770952178c9cf870d0fde1b143638e8c894b033c90144a382d2033c2969202890b033c2ca8b0687df072497643e9806647ea101c7990cc905a693380cf836a080c0b480cf0f661ebc24983ef0a121404242855f095210dc10985e307d22d7c2e143e987d248321f7c1b504061d34067849307de1f8c38685e30bba1aaa1f7c1b504061d340b48203036a124c95483ef0952178c3ca933887df080c06781b50bd24254230870d0f2a48721f4c169019e080c0da84930fd61fbc3f292a9086e22c425485090bd21c32100c24907d105a62c8858f164e16442c98b1d04061fbc2c88b2904061f940b4872d019e06d4293870d0bc61774348894082d305a410181b50b22163c3a68b4e82d3080c3f585911655033e101859107de12943f58b2b094a06d436b82030d920fbc3f587e50fe6128c2978591019e0d64880816906c20d744d1416993560d7c55f40cf840612943f287eb036a1b5c36483ef0fe6))) (q (ReplayFast.packedGroup 6 0x4592240c02b0901066601581989ab300ac9524d5380564aa2676c02b19d934ce0158d888c7700ac31d4d09805643aa678c02b20ed332e0158e12994700ac6b246538056194a358c02b0d61069e01581a68c3700ac30d4abf80562afa63ac02b22a9319601590c08cd300ac33446cb80561b2a62ac02b22411e0e0158782984700ac84b4bff805642ca0c7c02b031d2e160158b8497db00ac61141d78056075a366c02b0d992f9e01592c897b700ac89c4bc380564b7a5dac02b251d2ebe015926c974300ac8864921805624825cac02b23692d3e015916695bb00ac8764aa3805643ea4fdc02b22691f2e01590d8823300ac08c47c780561f2a111c02b04451ed601586cb15451c5e015806308451c4641d87fd1739126e24d85c284cf0244133420f8d6e083a30ccca31245167600c82b28b3731d42224599805e2d3a2cbc5d71a1110f638b89fa884f055c8c542178b8216ec330402b884e00ac2cb859d042e11242278dd1087a109c10b802b0b2e167425984570892321c5f6443d884e085c227845517fe36e45e18d6e884f16642ce87111ee610f210bc02b0b2e167410b8d5908b6372210bc02b0b2e16742598db91b36321c2318be6819b1794330402b8f8e1ed410b86a9042e1f1c3da86af019a16742cc90ff087a165c0158bb51ab100ae066859d0b3243fc21e8217175e109c342859708d2172c5f384b501ca03f45d080250c3223d4407806d009a013c0154217819a16742cc90ff087a085c909910f1ab236a422d86a31b35085e5ff8be70d46118c6cd40cd8b3a166487f843d0892115c22a844f019a085c3518bff242635ba10bc7c70f6a4d32066c44f08ae112487f87c70f6a1aa45d785970b3a4d5c5ed8d5f096a03f45ca8add18ca033462a85e7007a039410b8665204a46dc6658a450122287c010859b0b3a4b3c2108d53009e01b44be88091a661fdc183811119e146de5af8097265e02f256ec0fd172a039421386850b9a008c56e8ccb258a46dc6a9804f185d2b76011912911ca20e456e802aa6af165c2ce8c87176a2fb29a9c3cd03ed4d366af8bed24261aba87fd0ff0b7a17048f8934d0b322cb62be856716594d460079350a69b43fc2de85c123e2165c2cc8b33964e15c45994bb5976a12d256ec84515b943fe3da8f7317fe43fc8878da9089e35ba887c46708aa35626dccdb908c211546cd4db99b5211246dc50ff8b72170490986d297ff43fc5ff84571b5143fe236845517cd3dce2dc85990b3a456c21f90ff1ee635bc2368bda9ee7119c2348bfe9eaf139436387690f3d35ee1ee85970fca1dbc30249e987fa0fec007910e90b308c4385880d02c6097c3088f571ccd1c5e42c89e8836735ec13581b304b609740b9919b25651c0638b8f728de31c0437885c284c708c43ec8262a6930f6c3f886ca93c31ae42e7878b0c661ba44868851021a278209fc0db01be04fa559cab326894d0e27f9172a67f0bf417f866ca1c70de40404bd5842a0834871406380c62f523c2c7e70e121e1299ed28f03e94cce93c81f4a663028c32582b0a65f06fc1e28a02a64b1b8c22186470f414c8e06f801aa5ef08ec10881f3016202cc85b458d83824bda240c63f0bca18041ff800f0022108c2128443090249a459190fb0f9618ac3f0858ca63b45342dc909522b61dd404c803f187202e48ac8a030a0a3042000c001001204d298ac03b0a9b02542a6518f8f821ecc3ae51658b86248431550c38c0617743a590ed224219242e146058c0a430a453c5fb00a60ae420a88a702cd3b9e35c9164926b044435c89349d8b1eec3574e7f842a463a61dc35f1dcd2b8e2308ec48f57124c3d547ed8eda1e6a2fec5dd0bf90dae3f6836a923f19dc5714393824a0e4a440c5d9123d21de2e682208f33142443b423984721e620b9c17311011f6e3ef87da8cf3025c8a2443b8cf210ea067c0cf187535760678d5c9747033c5d14db5819e36d2655c0cf1955347e0678d1e99b3033c66c4c73819e31ca5f5c0cf17d536de0678db69b33033c6cc4db3819e36ca6dec0cf1b7935fe0678d7e923b0d7c48e48b3878222ca733c3611cfd04163638104933b161473346078c0e2672385c35b0e153a4e2368e92a61b035c427530789564a1239ccc7906be1ce446e52ff848e169a97ec7e5228d4bde11d814b03ed3b1622a846d1d894bce3ad828e894b014c25252ed8a3e1092243c351069e1ec424352eb82a20cb2974c24103e94b9e6858c9a8197032c96ec0b324f14b4e03f8da28e731c540b1882b10e624640c48e590e7204b497e52bd874a0e84957c64915d1470606b91c0a5531d0c3a687caa123026491f4199a71e03f40cc805700aa4242952c69d0d4a4482098c909005a04c2951cead03be3c8294fc5db0cb94a762ea83f6a52f14e425e528d8fd218a43ae4adb8fc22b6a941c7bb0f3d49de38f8354a4df1dbc3f283c5081609040df879f062207da933c71506ba1ce292cc7b90f3d418675d845720c1475602586ac9a4334848ea906508b23afa826c895209a113c8224ab3a19a2aca6a7c90d1a9d48de06a8ae2a46301fc8f1521d8fe2448a901c3c1255d0fb61d083a3040e1ebc1f651fd8ede1e7a8fdc0d70921463e10b87ca90ab1c7c1a842e9870e0ba442a918ea3eb164c2c884caa3a7012c91342698bf609a28e8c04b0921472e38487a28dcf) (q (ReplayFast.packedGroup 6 0x51b62ed8664a8d70f0c5e4402b87b600ac62a8510a8cb067ca32472f813e1cba8a5c309229551a68e290af28a9519e295872b281b3154a06464d8c9a170aa32c1a1051d518e106821b0355310e62183cea8c3027c15954418bb65102a2fc0f5023242c2647c5d50bb2323c7d0540b87521dcca05545d8b721f2aa2dc09909215166061943aa8af0644a1d54558c06308aa29c14d08e9514631d8660a89f176c88b90810f2e1e4c632544d85d60f3a72ac0971caa4d2aa25c9f903b22f0a3bbc7730eee25a2a24d31703d207c405880b3018643642a2801b146e04ac1858510a88f0f743e393e593f64f92a22c1450035338e14593e10a96030c86c803d19c608f48d491ef017950fe1a887b9287d4ade3e283dd0436149428193630a020cb2874c7e321d21f1a621c2ff0751221611e87ef0d4a04242a2823d256e4c220e3c31f00ea221476281c7188608f4a214885860e179c18f827d020203e425788851886510e94081f4a88318ec32f51f3a3e61d7438f8278a87f19343935383a6c61442442c3dd110a088c1d487b90eee1dcc2e193830c1d382e3bc8e0a8ef71f1c31d877aa87b1f8c35441c7860e0ea40e381c3132d50ee33480bca87319c49eb53f3802a4fcaa1bc00f26b143a630290e9084910ae36584e2801b1abc006842aa86b4ffc76d8422a867083410f8102a863310c64e941107512dc65b8829298870f3c62189ba9d8b1ebc762542f86d20a62a16c063084950aea118669039950a65ca8c22a84f36a450a542589fe4db24b1c71512c5507e5df820b283d508e07f80f7044550865df8d27196a08f4a0fcfd30b7a308aa0ec20b214a433aa0dc6590fc6196c3c994198e4e1f1a9dac0152769505e3948542a82b13e427d8f88a82713e46e454118c7a4f963b985c2a76b003c9da4bbb95a62eea57fcad10a22146c2a14ac195824f9457f4abd86f22af249bc233126d4fc62d2852727e1503e2a085a50a46088aa06c6cb0a21502e3bb85c2a81316f43a74c678bee319aa03c03d09813cee5e184e29037206c79d54059ce639e42288e74872b0e540f483cea8035004a01c4f909f64072a00cf0909ee3c2a9ffc60508451c9e39387230b854ff659183ef0ac14fee15985c105f92dee32387c6830f061c5bd43918c96468c3788390a7f328dc095474f8b821caa3a2c7450e9e1f1a9fbc6f10c7a354a9fac72b0f8d2e465c882cca7e700640be53f184461504329817d178614429f7c5230a854fb629187c691db23b471847598f261e5c3e347498e921d643e353eb8bce355433253e9a202150a9f3cd930f414f961af89ac8cf719ec8cd827705654f8e32486b0a7c3083410f810a81c7026c07153df8d1e150a9abcba126ae02029eec7b70f921aa27eacfd50a854f6e2a18fd50a894f6631f8b64987f30fc09b5151a2a219925a1ca3716854f5e3f486f127ab444c3ae53d38322066c11153d182824c229e7c79f0f72183c8a953cd9a4e33f29e0c3a70eee126a756d3c11d594eee9dd87b915b54f2e04b92bd05594f260508baaa78f478486890c2a78b1cac31d53c3a31e4c7a9e0c0ed01d238f20f9c2130416447c0f951c78fc62d32757c9cf238e198a399c7331d5d4efe12f80c70d9a0d2c9dec63b0b854eee37e87e10f394e5e2f39396a7730a9c24dc25d09354ede2d28ba0a76b005c85a49dd82c608dc4ee92f0a76714a41fc53b18426082c0fb53af8f721ebc3ae454d81fe153217bc0d507c202cc0df840b17ce0bdc7b98175216e460225cd19909714eb63248d5297c7016c8b58be2a7533154366832e8a9b00ec6cd854d1ee54e9e0be8222a74b178c33293498cb61f8c6ac879126914e8e1f082c50c0618ac9cdd113169d4e663ca8c54a72f35543305395974202029c6c279184606fc967538b8b6e16f461453898a4210829c2c5b704f14e0e29086bca6f30d8c6295377993a09e29b9c24902114dbe19f8c52985f01342fc8c2ea6d700cc26053698f023ace0ca81a504451cce3998eb2a6cf18f43e553618bb64d7e9cd862aa6bb1bc48c75359972a09e29abc195269b19a405c5349972a170a99ed27904454b7e08e801aa593454c3cd510f9646443a954c3dd05e219a400d47c38f864c6a952c94d12920d744ae528f87de157a936c04b169d4926106821f02114826052801aa36f2c8c2ad51b58f621f043565189802e04ac0b58950a30304840be5167a2ce015c0b78080a2cf49dc1aa85ff0c5545963df8560a243012c16891211b85455629485250f621ee43e087c50d5a319289cc1df1d4144d63c485ae95db25ac1698aeca2431fbc35644a58572129243dc87b21620484111510f8c8e11122abc5571cfd44361cf82b2a1ff2c8c2b050fb9cfa077c76f50ed838e4492875d175148a25f286ccb85259d430e12e8664880310043559213264e041a200cc870bca1002860c20b249142ce1ef816f0445429609e814d23d5425e1b2898aa0ef17946b54f7380c201741114f478732088a797c5d52411384e27e88d923124a726e8c1e5044537266e48f4709ee3cba6e4c4eb09da3cd26cbc7d70c6e439c6cb4db9813e088a3c3c3630f0d36a6220843f0c8e157a6cdc0ff17b51b6e2ed91810db51b163868d890d861b1434f86a70f8d3626852870c805700ac9a440638056018a6b7c02b2185181601586049acb00ac99e4d5f8056) (ReplayFast.packedGroup 6 0x8c41ea42ef9776032c5cb8291052e179c442868f06a20bbc8ed8e8d0a8522162f3806901962eec4dd92230fde22144c3925b29a522165dd80cb006e179c91187ef0f6e26ec173807500d24b8c2a1898904620f5411e888501ea49fa971c5e724461fbc92dd0c327b23e4a911cb5902d12eee3148bbaa0d3040407c822297772eec2588e4b94d615f45324bbb81961aac5ac8cde885310a492a48e79312292c5358a2914ca1f4c1ad88e68ce31fa433886ae81970de41b980ca8c0f1f8c12f80c728f912765dd87c681970d8c303837b019609ec258849306b21272621ca271c6229624e1ca3d1216270c1d78b719c6228e2521ca430e15181e065825f018e181c5b88243183e0a04141836d23fe152c3558ec501aa4d648348c228c0f032c3f88249050209ec141942f24b6152c303925c983f097c06380590a963dca5b8c0cb0506483c06582831d8a0a042a5825f018e2dc412586e70fde0d8ca144b7181960a0413d835906c60dec5b88c531032291a5c2c86104a12dc66288a9b9f261272524cfd715191ffe5b28e4b23821ffc91140cb86f2032a116c3df0fc632e435640cb845a479c1ac80cb22ea0a34144836306f6292498b854b286219640838ae9148a4f8406190d90c4a187c8ba8a9b132628cc5498a5510b22dc456a4a9b8a9650c432c810715d22914308898904662a6a5b8c0c30a96041c05880b30036170c0a082f527f12a6e8ba8a4b2946127460f87ff1f25032e1b1822d06b20a241bd83730196292624984b1093b127453240cb845a0dec1b98289051a032c523c98914d228a452594ab10b1032e98b80ca93872a6c1d78a46930b26144c340cb8a8a041c31280b307fe152c9f080c3170a5124065449d931229a451494a104661f5c1d58738845b08b424e91e713860a4c90784b109260d645b891c722ea0c0432c82bd2985270e1168293262e2dc418c837b04b6280c108927927b6201224ec49d0962270c34949c9840e0844a1d8d26938712742588a65045a1274258829306f608f462f8b7106360c649e681ff232646f428894c70a861464402449d845a479c083854b0d563b1496294430492092c11e8c43074e0a4c01e837b24422d94a5a92e3120a127452d4905a5ea270c4eb8a7714920eb448249c38b0227244e183af1209510e116810727c2030c3348293007a2dc418c81070a96280c05e422d845a092c080823d241e1a4a116c363045900363f7800c845b51e41bd84b109260d64116806922ea29a452587d9299d08b6258849300d20d641b99443045a52d41ead4d102c628cc1ea8a38a96b52d44c954d1831620ac44494d129a7289c52c92e114a95346a57816120a20f9aa21c0fd0a8a055ca215479a9a2012ca3c806906b23a343578f930f9a533aa3cc6ab00f601d45b2867524421abc3ff87b7193a51e2a68c37b00f60424725808f00962e5c3558e8d0d5e1f8c64e930919ea2d0aa67c9891452239c53254cda62a349aa65c7e30f415326363832ea98f02c4059801a95b32b6452d4a7d83fe29f2a62c5430a8a140c54f549b83fe526aa56d4ad130d530e4be94a0a5bb040c96e8222a983327435454bf82f249faa5ed2cf020d52ee1f194ab294152e65b289a121c95266a4c8330a8f70a14a3d4ad995b2271297bc9d507662a6a5f3c37d02924bdc4c5442982ba058c5f38429147152de3dd87a0a96b15f44cc54b38ace294a4c2c999075e26127cecf9d1529290e1d78a42a96305040a9801aa95f1f643e98a9a819708f40ab80caa95b26641d98978a95729ac1d989c6a953179433283ff0eda00444b654a7a512290aa52c14d027a006aa44c7910cc94d7693c9488920f4e9c1118653120d442e2368ea68ce7442c38d8ada8ce319c4339935ca947292c534880d14512e560638b94a943292c4858a6493f716f42e0872b13f5527e302942ca93b13fc606549b952a29f42c3c58713a107fe2bb81fe985f1724617549982a64f421cec39d0445525e0fc81fb006a49e2a4ac3ef0ab9459610a9164a173084405290b8a92749e432940cb819607daa48c39d024a0bf2a47d3310cda1afa75bc3ef250d337e3f48b9719be178c3ae444988c6112422d8eb6a91b04640ad53a797424e9aa45cc550e191c96392860e967f008c59f43a9879e0bac1d45489a1da0f3a7ddc5b70b7e1c326c1cfbb1b063eba705c3cf05fe382a157c649055d521e32487c6a90b1fa430e93110d521d7433886f08bd317a41ff538980c64e241115483931650ea2ffc5ff0e555206121945323c551fe04f82b30562070c33b90b4a7b7317c1bc831b06324f6aa3ec273197151ee2a5825f018e08f440c9454a8f303d407d8c5116ca2be493f9220a8ef1b441945439820203f494092d69973196432d9153283106de3f48629052e097c0638cb90bce1a74a1087c717fe444c6aa81b6a8431e4c31e8664836f18a414b825f018e1fa476d800f002a018413a92c3221606dc4238d2699731fa4314931f0c3a4f0c2f59438918732e4a10473191861cc2a18c7e323a906de64e9225052e09e40db8b852861483e3f1920e9db7097c06382791db64d6223ac37904b611d2a3ad30919691d963b28298a8bf03eca2f442f8cd210baa39d31324c20efc6e154718c3e1a6c35185db0b8625bc31f884ea4831c9c9204a9d82c62a74978546f86f20cb2a35d46b1aed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6c5784125824a088a2d0c46708d22fea28ac7e90eb90dbe485849306dd12c602685f91bf912be2c28589168d10a617983a2880f4e0c197440187360cba177c5c10c9217fc3e342bf8d9646da0dbd1db0c99057603d90b102ea2f0c292406782ea146403340cb978633c2006c15d001a032c15f415d82ba032c4dd81b7038e098a0dbc0cb02ba26ec0db826394d2292c1ae8a28836f101c065800d00fe1fa43148297053206dc177931f278648044c783252461057600680cb04c6057420384b10d3e1a8c35384011b2612bc2148a64895f01fc12183df215e1f1c394853b0a1a1e6a214c15d0196098c20384930c2226ec5258a69127a28a215fc24300fe42bc0b783df057e053409e943b2612490a200c00d01961004203c0cb001a01fc121833ba3fe0344069945321810576203800d00fe090c065829705320cec25882630926097c06389bb149629a453294a124be237402591c710e6181c32c8a290e2a0cf40ae825b1316520c4e48e1721d5101e006807f01960a5c19d84018962124c4dd8a4b057e52ea19dc00d0486032c8ff80c3183e0344a4042638c521fa40068243019601fc14b829904c6333413890af064a47ca131c00d019601fc14c8297038e1fa41218263036e5214177c07f052e097c0638299048632749f5827918462f9c62d4263a4221abc60f85f2801b032c4dd826317720cec131800d0fc60bbc1ef840109621a7ca0b8d930f8d0bbe13180cb05de10060069431262e003419d869b04c6187c06584071f263474200440786761a6c131861f001a1ffc2a1820d07a90cee131800d0fc6032c19d8407095e12c421493110d5205dc7e385430e621512214c3df0fc6196c32c869d19721c9c30382970d1e1af43074407a41e0032200c54307ab196c3f191f122a62b4a1a4c21b0a490cee131800d0196483c177c49309621b82131c0cb001a071e31486730fc64f74988861d2786248437c400d801a479c06589bb04c6071c176c26b05cd071e00691e704d600340e3826323ce1b9c33b9225019626ec142827f04da150c19d8a46838f00348f3826b04c600348f3825f01aa1b9c91280cb13760bb424984af1e4e150c2a2826d069201a417781c713110d268f3826d0cee4894065829918be0cec9f5825b17ae0b7a19dc0d507c208f44618c1d24f9071e11894af092601a408080fd00f60f540e39279152628cc96b83ab0e150bb6131800d0dce032c4dd86ab1aaa19942f38a9b04c6003437380cb0d56355433285430a8a179c762922513762d945678c17148d098e314800d0fd2479c33b83e101961abc3548d55274a19949d791950bce2ffc8f380d5244a0f84065826d0532040403d947f120d06368d48caf2479003698b80cb13762eec5dc80cb137600342038a54801b2994065818d04c612bc4c48231177652bc006833b04fe1894138860305da1a9c34f849307be184448585a10756237448c8a691b221cec38786d7288e2414194823d29320d2496e433b831a2eec06593de85db032c0c6800d17760a149ef4263831a2eec00680cb0802098c80a85450a8613a4347827f0ea63da2131c18d001a032c7c98c5104c6470411e869284c70a14347824c831b2eec0658989031a124c31141c78852242a0c6c00d031a180c0e3418d85da10045dd80cb13760b9c006868501ca098c7c99015205a3e9c2a285d109d206349bf8e32831b32bc80f818d08a23f14998902284c7032c4dd8bbb001a18444c482e7067601a4534826314510cee0068c510c0219d4065810719c60a3a131c2631b2e2952176cbbb019626ec173800d0d0a0394350946d193a176ca5c86411f263f1468e863b0a86147c80f818d1f4e071e142947b297a09e20c6c2b9119100365dd80cb1376071c00684af096245ac3b28989031a239c52a8f7b2965063600680cb031a26ec5dd84b105da1d944c48a651496032c24984af20f20a64988890b0756032c12d85150f0e241406880b11969063606589bb1776003424984af0962071c3b2898905da4c4412f80c700b23cc4080827d0e6e01ec03489890f0e063452a8a5b1422293411987d10b42495446d815d115e249419d418d831a29923b2cbbb001a12c424980cb0dc32624311ca6514d2021451442ed977600340e384af0962032c352869d193a0bb431182990bce4efc9f44623819626ec5dd81c7001a12bc25886a50d3a0bb464e849304be0b9c13c8299001e005486192c30c7a26243118a55144e021452c46238c462a4c54a8a330e160eac7ce83af294d188e063890b13860eac86a89c927810bb664e916b04be031c02c827916b2150c7bd87290c461dea0c6d4af121606341d5812d0ff60c9c1758904801b071c442827104e61aac5cb825f018e032c5ac800d01860a6408387650bce0bb48ed94c71d1a1a4a006c6ab001a2eec06589bb17721b82473c36114d11b860e3827d08022eec06588e71ed24054370854491cf071c03d888504e2097c0638f9301ae328c34948859d8a1aac0e3825f1776032c4dd8885020e152c9628989149629ac5348a290e160eac1d783a7147922160e386ab00ea4dda0e3cbbb0196071c35584b127be071c35580cb09260a5c03484b11376239a177d4d3130d071e5dd80cb05de12c4148829727be179c332864101fa01a434e84b10926032c4dd82e70a8a071ca5a943929a6) (ReplayFast.packedGroup 6 0x54ca4942678bf2099a558caf7166a0b545584a0597564fcc67649a5a3322b3c1f544a1804a00bc6f841439a4e050c67e40df81be09e224ac9a5094212524feca012102178c9148699092121364fe8a0510994bbe28d8730a5c73be478d8f231bf22d6c7774e8b81d23a2a84cd19922d624bc84c82ca933b09ac149415584be031a0a1c14302aa51d2458d1eb059d10f604e8baa870b10f44ce88b1070a0ec421e52dd80ba124296bc5430a0610642925265a4ca1f1a95cc0db26454a1e99686e4a5071ecc941425993b6175c12c932d0b2d49f60908abe97c32f8419752598f6249626ffcdff0d7d1c9620b8724a4cf3fd42298e96a4cb24143414c01802a25b2052c0a502e92fbe5f784f1180136c60288dbb09e236c292dd1530f3d437628c90dca36322042eb85cd20e53d5e4e189db077209642e6906099ff1b2c8d8499d99fe2bda426c9fd13391b3e3d8925a874747a47ab41298cda04a41d183a10d9e2132502c56d0b0a281245cc00f1171496e3dc87c10939495636889049ca3049c728477b865e14443bd8406a48718fc943523d82525324272414b829646ca91cc647229948d60f5934ca30f461c726846d1bcd443604f910c8b3b19241cd859d157d48c63f78b4ca44b1174225903c9943428475447358fae32843eb8734a44705c463a4651a5621942908c47f0e2d483e9b1877902514826255841ea40f454c3ce42a7851e0a9c3b2800d04b6481c09e8f911f29481e15390c121be1d940068f949d5b3ab407680f11bc928363f193e686bb28441ae8a0ca3ff1c9c91a4f93945a2a041ae8a4e9b73026c6dc4baf975e3e4a4efc51f1ef50c1e20f84210b7a277a153c297060e18a4153913317710c1e18386a3054e47fc3265201945225f4534880d149547fe35191df801a498c05d43078c5247fc18391df228a15028ffc28f1d4a003401e80b90132404a88acd932229342628d8d08860f477c18391d597723a92183d1d5054e477c14786250d3e003405d803d280e09040ab80b9012a02640fb8307287e479e1739012a3ab0a9c3f791d4a3bf44cc153c2a7052d0ed649983b512990cde19b8988854f18a415351c78c86450a48bc179122d4706a3b90aaa27f024ca2d42a7854e2624534835f0a861a3c51442a7854e0a5a39cc2330e710a9e89f86a3054e278c370c00d129d0a9e89f86a10d3600344a782a721ae284c1698f4114950a9e2ed92c516be4ac4153896f0dc1245e06f891692bb500c78584f71e310216499895d12b202144a4513fa27e124c2a1868f0dc146469b29487105d44fe147800d227d42e61a8834f0e4e086431f90b8a2bf086485c5105929a25741b08932a04f02741114ea5a20a11a42338ea49e8f46047a35013a04e119c8095027a036113c81342a7854e32e4393839b06a126c64d89030a28b1a3c173513f9f3e1f44892c03d1c451c1637987050b85404e22a9012a20b406c2368e98a1bb1b2c26f50c598aa2b1a855c32927220cc27c8c67725653cfe79f82548fa31f4480d8f912029425e8e48baf234518268b58608a083003425a502d8c0250b26cdcd9b0445278e8c889e2a0472fb42e14fc78e4e0d52304c68f083e302c30483549f3b05d48c04f93a4ca170a7bdc7c70c0a1caa7a4c72706a13cc61de81fd26953ae6012802f1bed3a7609082fc8dd704641c046e58dd616b43724e8d82b25112326c64d1e924052743c3a3074a0a948924e179c2e1092709d1ed0f3d365e277904093ff44fc4d1c7ab134511262248e131b2d26764ce89fe93972a0c52783b3139538ce0f181e11ce5385e8c286049c2711a47434dfd9646157a6f9c1ef03d2088a6e4c3df02424ae26d7c14f024104960179206824304840924dab801a198a398cdc909f61cc2242c745090936468558d91089e3a7240dd405103611642358f2a9b37155c0654d498c86110a5bdc7e10eb92a4e6f98d491525190e3218b7a983f1b7460f4c8d87fa32342214d979d72115c82e47458c9219143a24bbb97764cc26c8d0ab1d31356e384849d0a81352627c8df299c71f849ea4b17a956292a556cb17155a0b545754cb188ee32c467a4ccd8fc21e7a65cc3df2831328e93c920898b734fc5b24c518efe2b3a60fce570f8d06c61eb8163036248e25ffcdab05f92fee8cc91a307d52f9e38f92ee97774b1c7934b958662513419644018c92451420082b2856b1f1c5b682b496cb2b3c3bf9374968f1eec36a851695e3134c8db4ad78bca142c8ef48b187662b5a3a6c7430e9a18ec4584ac99aee489a560d1ad0cc52a8602984a2953727e436a4a9389f641ca52cc5e30f2a5142523c9050b8528062e08aa09393012c3ac49c39386113c22b8e8093873a0c2348f7e937700349cb49b581ee366a043c04d010d06ce1b181b2895f15fc257498b8c7e52a2161c2c3283d24f60178e12926b1f64933442d8fb210b23b9c4fd21b910a63b98428924b05bc84b49218fca3d7a483c03125f51b463689490920b097c5ca48ff84764312473c00d1b5d23260068d5a918714049be48af870e24d2442ca01095e27fa3ffd2f714b11f463e8845d1a911f46813844720591dee336915e8ecb1fc4882473b91220fda39bc8ff0cad1cc6277941320dd19ce339845b08c2406a373d2130d13317c14c4673a05a119c80a464d9e92118c74c46238d122b0230ecac9136a)) (q (ReplayFast.packedGroup 6 0xdfc31087570e8e0cec4eb85390a62090c147825f018e27c41fc8243001a29f4259868100f244c45fd437f8676275c03985390a62090c14c8297007a097c06386b5219e0dfa35ac03d28ad0dfe12f80c7048600348f191c525a6025c04c84b31be246644c7433b86fa01ca082d0c1007650ea039c24306f20cec1bc807304861ad4082913306fe0c7c39e4105820a003435a85e10c56180448989d704fe19841bc91ff00e6090c4d48191064a04f440289970cd21edc3df879b12c526a64eb8073020a26a41bc800d0d6a09fc2f0891323fe198401e8da30132098c80946b593ae03dc1bc807304860a3c12f80c70d6a44cc29d873d262a432235ac379051e097c06389d704861ad44f8c03b28ad185630a89d28d6b04140068379051e180c31585dd13ae01cc4d486110486478c8678331065a05c41d591cd0e6227c2082c379052e097c06389d7053200f4121945906f20a5c5fc852f24ae0a64039936d04be031c4eb803d048603dca1d80bd042205bc0c880971c6a1b5c190830f020a1ad41318a5f1b2e3c2271ad36d04c6258c52f90eb28012fe612189d706f20a6401e829704be031c039853b02e250ea4ebc2430206034c068876706f252022c3c5870af615e44eb4b199c7e414c472904a958b39fc1cf919093e32bac56289f117f22c624b1ca5f1452292c53489c712c629aa647cc8f22c52a9e55390f49b2f13e46cb44f1a016403c27890048b0f161c54a4d419eea413c71e88e520911a0e3418b4e94fb097c06390af238a308a0ffc1ff14f915662ac844292730c2ca0544758eda38d21efd15319990e6604f812107324fea0a8cc810a4901e684c89a480e70b8c844815100f201cc23a816f04860f7c3348d61003505460a88d4108eb01fc23a45c79272171c83985cf20e1171e2e39294a05b40b482252958b9241d2214d0d1085146be3db9294a05b410c71c8fa909623f2a35ac97d235e2c5a23ac15106f2478c061908902a20de496785370a6a14ac00684b3238a518c8f18243205a097423a8097013246646f8898f0d6940b68e2946304864f6c9c14df1801a37c481692d9052d4e0e006824309660a641478603278218ac8cc8bfb0bba45b2989c2bd2625422e9c1832aa11301fca044ff79c0212427ecd08b1fb242247fb89e1209d50c62b58a6299831754660459b824e166aa04c53504861aee00686bb020d166e05085550b354fd62f69328a7b740b41fc829486cb332c17f81f703760d9417e4775a7b62a322add30b23460acc3ba855a948b198c9ce925a8d771aec08144298852170a4d6c663042e2f14522423994c615c45354237847208da4b2c239135a08bc4b24fb9837a42a4a048d489f17086409592b899d733ac7dc44cd899a2c8c9fa44e78f6a3e2c27349ad847208dc4d64a1b8aaa10fa169ca5305a6286aa17c4671cd138ae2338e2a9c8b393422a8e44a85b012c6e183e10f8d2fa69ce82170c261cac3ac493788d2116c5f44237846e24daa09c01b282602d20ffc1ff0b062a525c0d1370c7e2e042205235817600ec91a542b9b521572a0fc5f10b854ef69d4872b2779288e51189bf143b160450e49df8c7a277c31d54198bc6522a06fc0df0921499631d92649677163c2c9859516752516a0c91fe9287250c2be894492eb241413c46198b961862139c25f018e1a9434e8273157d25ce4ba89730ae225da307c7c70c1e2c8a4bac57d0ace25d2a0cd3bf248109ce13993bea82f444c28a4cc7998e0cc286dc38d10ba436c4b64ca383f6428c0a08ca28e9b1d349cf5413a4f204aa052c0a50a494f0614293c0a69319649a450d9a1b24d4230cc0250c314bde08d92f696a315fc5a8540f801a19825f3c36717cd1c963f2879e8c8b19f439242c384260b0a163c645058d4fc629993f0a7bb1ec4a33538da81e2b427a0c00d1e81019e0078066977f03fca15454d977e153217bc0b105ed0f761ee938c85df191417744b18d1a12c266fccdf0d554f06a319468a7730034a38402b8fe200aa95bc3df256d19ee33d862ea64b4ee49e046c58bba1b1230cc5f90c313a1e04c932485e70bcc7435289a8224a2254cca2312be0b5c54c40a58422086405247278e4e4f72a02d2830d31500e1688b91042646ba9fcd27903f14fce4df82d713a54fae819901ca7bb457c1a953db8ae627429ecc04b1722370a15ec641057a49829e1d1ed23714e5e4d2877f17f54dee9bd8952a7234eac05d927305f94dfe2ce87c6a6f7293c16c8a7ea6eb012c1668dc2a487256454882d914a947a63f291e89a17342c99842c7858e3f4a813d243204e25b2522ca4505f94cb60b78a8f8e4e2a3a5a8c58916a1459610f87c9109d0afe2df9165057d4c8e427848b0cfa109298fcc1d059e4ec405b53178fca496a951ce77254534e62818d3883db07b40f38ba0a363168c3fa419d806a06740404f6b80263daa7c2ce0f0a8122068d888811f1217247c24d9b8a3a146c6cd531180524dea550c02915414bee95c848e9ab71e446ad52f7986a0fa297ac9170a8501ae011806aa5b33b7462950bb8eb6445a5f0c52717c13b768cc8edca13342ec06e80e108410bee49782fb05953b7684c916b0b6e3b7295ac52725692d462b98b509cef07840f18e769be303dc96c4c658f221e546324ced9a164dd2165d1eb05952f86203922b17c12cd66938c2295ef) (q (ReplayFast.packedGroup 6 0xf760a1829304be0cbc1d5837306f60d8c039879a873b12742a1439980e62d0a1cac25f229e1e720d8c395001a4e7410b81430526012c0d8832f06c60f74259839926f209e48fd8015002e25b4998933e87330e54006821702860a4c200839d009606c4197836304da489c1cc804727861cfe00c82f11aed0e66025922702860a4c13683dd001a12cc06b839503620cbc1b1807301fe2d7c1cc8f47284610041ee92db157910060a181b1065e0d8c1ca800d0bca033431e800d178a4e7410b82931aaa09e4007801705fa26b468a8d26873b36ac1ca424986c649f41bd8abd0a862bfc28887c70a3a0e720d8c363072a1cfc006814305261004693939d184609241d583dd09260a4c12f835906f606c239fc395001a198c6aa80cd07ba0dec4e4807315fd0f760068395095a050c3da87ed0e7e198c3f2939d04960d8c19783dd166a0a4a1eec0f705260f7493e47ed82860e5400687b501aa092c4ce8663065e04848f687248f6b0e5400684ad0cc61e5c3c9939d0496050c2008e2f001a0a4c6939265068a308a200c395001a198c0a1829308021e5c1b183cd259e3b6a200c395001a198c1e1804b16be489a1d6c9e90a4e2dd21cac37306c60eb40a18293072a100412f879d86f613361b1861888030cbc0258293080203fc07b8121009601cc00685a3157e480c1ee92cf0b6e182c482921722621b443ba93f119e1100607f80f7065e0a4c039826d183a489c2008399284646042d193ec872b124c0a1829304be0e541b1837b06b20eac0d8439586f60d8c1d6814305260e542d184cd1caa19e4a1b44cd809603fc07b8073001a168c3ce85ef0eea13346cd8540899b1b2c5e185270f6a1fb42668e0b04ea531a3ced217007e16dc4238c228eeb1cc42888aac872b01cc149804b01ee09b413792270eea0e523cdca691452292c3858988872b168c3cd87c7072a4e349f8852722d2485a3bac7bb0cf2489a1d6c143075a1dd414984ad22d6349c67e87a30d690ce619c8a568eeb050c1d6837b06c60a4c6938cfd04be124c1ac80730d2306c43d185868c3301cc0068a2914d229944c488ed14cd161e4c487ff20a238c44e08e03144d0eb61bd836302860eac03983a193120ab65348a2910b2292a0d8c07314ca26244858c42828709ec0a1803d055a179c1b1837b06e60c4c180804b0742152c2c38a03190e2db42a592bd24424c3427480c3001a198c9ce943b262e089400686050c2a0d5c30c91cf145e2b541d6858f18f228445138a3b149a06c446d4619a09e40fc7d586191c79161e0a182ad06260c0413d836306f60dcc1d0854b007a280c061943b04961cf21d0c5e700962db4962803d001a198c9e3939d07424c5c90b85868cf715fc3ba458781fe01cc2c38a030f3a49e22c3cd610d7614421d0c5e7001a198431e866300962db4962803d26da0e8450192790f3e1f943ce43a1801a039426d86050c2a04bc9718a2f075a292a156c143007a09ec189837b06e6097418082ad0a96161c1d083ff0a96280c274854b257a4f2c061800d287602f4125809906ae391c7ec82e3145e1a4430c8cea85c7212c17143a182860c4c18082ad0a96161c9e5936d0741161e13d80d516da36043dd83888a7f003424a43a186020ab413d831306f60dcc1d08c9b001a1cf49428497156212c62b88a628743152c1d08c9b001a039426d86050c2a12c40978dc7145d0ab6180825d06e60dec1898143007a09ec156921701ee14fc07f80f7001a012c2c3867b092e1e8c28891b10a4e1ed233dc0b1009603fc07b800d0f46280c28887f5038249e403387b48b0f326c0068615017a02541d08587145e0eb451d83b10f46296a2c3c0bd01324132156c14301ee0c0412e8313007a09ec156853f812e309c05e81bf0cf62db495e42ad84f6050c01e831306e60c049b682ad06f6326c07f80f7001a012c55687a30a7e19bc24b87312362032a29fc00d155a03fc07b80730b0e213429f42ad81fe039426d804b09622db404b82ad279608440df943a89634b8c81684fd1f5a415c7208fcd09624152426c4b3122e49fa30ac61513891e76039800d25ea12ca36ec021185d1aee96789ed2875136e00686dc87bf147479d414382860f7c022c04522750f7e0a1800d0cc6050c26d83130a22179c0069405020e01cc9ce8661262e0f7c31f86bb0966150c10585190921050e62f84db06261e8c0a1824922f61aea0a1c1431a4e09ec00680e5142a4b9c180933107421e7451783ad15b11e76850902c8c0b01cc0068aa4875b0b544df83ad141d136e006837b0626097426d8663020e003439e85a30c0a198226dd36d1a4e041c039873d049612b4081854101a2136a39ec0730a891b760258a4f14fe2db416a8a1689b7168c50a942716521b7426d8d0885c701cc006899515222a5c6c38a5680e70b8c03946b5801a03946538b1716323de2337c97d162e1dbc3f2879c8c0b496431d45598c0a1092298c7bf042a157c426437f91c241821bec49106e302842ac8e7e848745cc1fd9385052501fe06b824280e701fc039433b8e62297a121c00d096504164d5910080e7090c4eb80730676042c9f080c306fa041219dc33b13ae03dc03985390a62090c00686b5007a0dfc13f83710e7a064496784b3017a4cdc04c866f09211cf601e824328c6471496980970132012c6f846b580e6) (ReplayFast.packedGroup 6 0x2941b1827b072a0de41bd8abd0a2207ec6f1879c8c8b0fac2488213041608644a0942887334dbc76e851f26fd0e562f2913b073212d4007801327520cbc1be919907ba1b441ca40a58092139c1a1837906c60dec1b9827b014a0eac2b0c25f0f350296255916b0d3a169435281fb27520cbc2b080470c8a1504052843d226e523c93e40a592c6196c3cf925906fa483c05246458a4e2f84793877a8ac30cbc9d485e522760fec1be80130a4e0f7492a93bc868712f4273804906c60dec1b9827b0686168c3318217273a12dc3c983c30ac250b4395851b0a4e147c3988bfb1559158633185e507f6149c5f443438b4616941978663273a12dc52292830f3e49642dc859d0685139e024856106f20d8c1bd837305260c4c18084e70bdf150c12d869d0d4a12d432283d521862d6431f863b13be124428d82131f15139e149825b2276179c34e86a50b4a12ac0fd84e712c6500c8f493cf03a6437439844e78a4e503428885ef280647a427345efa18632749e245878c8a0f522b0c4bd0b460a4c18985e714890f4e1eb83d3157515363228b2287bb0cbc9d482fd175e469c64e43998bca508489d84b5001e00449ac946b23310df6870860b26fd0126024803b09820c5491a80bb1c460df410c919d03063e521bec219096e198c9ce92831fed09263eb8738848748b44bf4049809212f418a85a304861e7c31e9259250609242d2804906320d8c25b939d06870a4c8cc92d904f2308c02e837c8493168c2d2921503420c0c18a864125aa090c941879f057a1dbca3082b3002a0e3404d93f104460d0ca0142438cc6012618183150092092425a824323320dfe1b98f94848712d432c865b0d3a0af412192b100ca232c87442498092124c0d0831906c60dec1b98293157a097c0ab85870f35090e25a8243272e3f4a121c4b509224e5c5b240498d4a1a1490a8315095601243cf91e90ed247c435f85f106322204124404986f64854352869d09560e642dc8c9d062a1a1418c888103420d8c149916b17020f741bf84e9028a056445882790092090a1bfd17b06fd0f7634e8c9d16b21694352921505864b541ee85410e561f1c88684cd8b4a3dcc9f843dda2f6149c4b14399862a199431e874906c632745ac90e10cca18ec8bd872b0a4e0dfe4b1814102a622c47ca424986fe4cac7ab424386fe270c7ab875310761ff45ce8e431d6a03a4496418d86f6034a0a1c5bd28b9034e124800d26c2050c0c682491a4e1d9c18a82ad06c60c640068399049638bc111891301a2034c6308e8d048628521cac7c7068a4d62124c18d020e050c0c682490282054ca3a42498492050c18c830306c60634039800d072a0e3445c8663273a012c1498d2704f20e3c56443958492050c0c68315001a198c92c8319028a056498483dd072a4e741b1829304f21d9c0a28159261201cc96b88c8872b0034331804b06060d8c5b692271a4e097c1c791a31a4e487c33d839487bb092c081424982860c540c68d2704920ab611e81f88493050c18c829304be063418a849306e60d8c1ac82490f46258a124c073028a0564984810304961a420c6c3dd050606341b98143055a092c11e824887bb0f740a183190526097c26643dd8286063412582ad8076030c08593d1287506360a18319001a0634156936105250ab607f80f706c6003498a854d273a474c611418d855a050c0c683dd0f460e640ab81fe87bb0ab40a180f701fe046418c83630076003414993150a9a508c7b9801b013212cc96c91990f4e1242156c14306320d8c98a9423007601cc2b083dd05591586058815702ea15021eed213262a03dc07f8119007601cc0ad92cf27e10ab698a80f701fe046401d807305263dcc00d94c70ca6149c1c6418d862a050e0a1875b028600349b08143031a17bc9e682ad07330a0c1b9824980962db412442ad828617bc0c6828906c6092c71793cd22f619bc1564249801a1dd42bf8614831b0dcc2f781430492152c06190d9001a244c141828906c61fb42a58a031ac20034592832f05fa244c59e9213031a039499f83a722861eec986849523520f720c6c0c30a9600344898b25242601cc12586811ebe06348a687b10f5e15843da92b51a7909262f78143001a244c59e87a324260a2407b80ff07321fd4039832f009609221ccc143001a244c340914d01fe03dc2f78b2524260a0c1448363065e048417e922b07321fb66b88ae887330cbc64d812100e600343da92b507311ed695a85408eeb29546628a908d6b2aa415c88568d03092c06b84ad021517be0a1837b06e60d8c1d582830512012c5b682ac87bb38247238c6b0f590e662d1804b1b361dd2156c2ad0c090b8e48d83fe8363191c2a99142828700341b183dd05fe0b8c0a1823d2326480c3d1821705f9050e0d88143020d0e56039800d13a627544e0897911da27420a1c3dd05c60e64967800d273a050c1b181b1052609e41ca829287330bfc3d142e387ba06c40a182e3001a0bfc1b9837b06c601cc0728293020e152c061825f26f2436413c860b0bde0d5c6a085870732531a2f7c2930a964de417f837304962d5400686630d690b8e17f837306f60d8c039800d0526041c2a58819229e097c13787f50cc617bc17184950b0d0b8e00686630a7e0b8a2f7d0d323321a0461c85ef212d1e765329431138d10061bd8fd51579)))) (q (q (ReplayFast.packedGroup 6 0x1cb402885b5029e36ec67d80311aea36c4773439781f603d405381d910f60cb2038c0bd05160a3403880b101f603d4053807500f601cc5f3811d0b5607a40ec832d1f3a088a08ec3310652047485840d7a50e2422038c7510179007605e8751087201d4038801d07d2459200ec0bd0c4210e403880fb003a42c2038c43901f6029c06b8daf0516035c03a843901f60064053944b017a01ec3138071252609340ba8529072e4c3421d9281028204aa21dc0bd0eae01d406b80fb00320a2c053944b017e14c403a80fb00f6088c3218eb680e31f040388b46887302f431380bf00ea01ec21c80190ea210ec28b847505ea135a23ac5170f8201cc29e84dd05ea2d1a21dc0bd249210e400c930d087617043588771088510ee924930d12d2191c3584439817a188431390b113fe10ec8899249001a49b432e415d955a181409786148287244c2ed911724d24a8207ccf5d132502f61428d71009600344898073051a01ec1458285017e4c9c59e80f902ba2ba407d80f506ae01d421c814304020f1c05e809923de32bc3378e08828701cc05f8285051a050a21ccd1d0fa202642a19157244105760398f9f1d9631842a19373228903e603980bf001a12cc08080f901fa244c59e932700ea0a3423a83db040237ac8a487b1078e28542ce854302ba10e44bf44df8bf6014c35a447580e602fc142800d01fa244c59e9327051a3a940a1d3df05cd02fe039828d001a44cc0a180fd264e02fc4898b3d23a902fe05f8143001a189c5e284ad1e4e4c9c07e8a14817f0a1464d86270c42050c256932701fa003405f913d051a44cc0a180fd095a4c9c31086270fd60a1464d85330a5a02fc3a38751001a2cf433182170c7611d426f805108d22fbc26d40bf942a003472b80bf0f9616840284143850a050c2fe887d1a5e4c9c06886970c42189c3f587472492326c0068c1f1d9618ec34194408d2f17f469780d1264e0a34899828500ea01ec0068913003605cc039800d18c22cf436445fd80e60a34899824b001a17f404c80b1264e1a5c204902b0a66198c36846978d2e1d442fe8073264e02641469133001a244c59e86d197721f42364c2e70fa11a5e146828b0bfa026405893272266092c00685a712421fac3318b950d2d17f685885fd04960a3414280f51b9244cc03a828b00f600342d387af0f6e1fac08c81211786244c947832d266a450c34bc07323cd19be3378691a0d6115482e466f877220e4422846720fe3f6c6c1869702cd194e3a886458bba36222fec00d1f66198a0a1c24b051a0a14322865301ea0a2c006814307c22db408c81210bfa0cb20a1c6530c8a00640068ae90c5e4d9495781428ca7191400c824b22f24924329862f27c60ac2329c00d0c8a0064489824b22f20ac2322c07b261242c404b8d2e8bdf1ecca5b459d8c022bf22b0c0351ea1139e244848f0432409a193c69b0d420be462a80c704be1b0c36386c90c520034272828f0dee0c9c01a819f096b3e1404042f98c3e1a8c91484b50d42187c17c85e321c2003427384e50c3e47c431485e30e1a1a84914869b001a158414789cd00664d442a880808ac3055c19390e1251233cc9df8abf0026005c9d58ca289cf0a0c4978f9489cb09fc14582a6896b003405d844887bb42641f543998ea21b121c4c5e7178a09ec1448641001a437c8958213014a0dfe76283888687097c7ca8a65145229a44c490d312de38c20e6c343039a029402586af0fc6392a1a1c3731e6d07361b98f37014a3b145cb87ef00961f1a052c0a507c20f6c7ca40a5814a1a8c1bd9360814b0d0c052828125620dfa052c4b506860294019935121c50296052834303523dac3c085a51aca084c14081bf24a20dfa0ced20b20bd02961a18373050202940ce92b11b85067605284b68317384c19740a586863b240d4837b0b461a7425580a50cb619646ad828103162e441e191fc831706a43c0837306f60a041b1806906b24b0c0ce93cf07560c543c9849d0a82144425f81b913124b9449f818b1cce20a45138a51118e1c02052c34306f60a1c1b181cd062e0c7405241cd89560d0c76481a90d3a2d643c08bab06e60dec1438f6b05020d8c1bf8f91172200d491592b509ca1cc44e58aeb1502263442c8a2c833b1e041438f6b06c6016c67a93ff286a35ec0ce876d039a0f721cad3510bc612dc331939d14b2184c97684908687011c18d834306f20d8c55e8d4d0dee0a4c25e86a50d3a178c64e8665096a4384914863d23324b6496e93588687011c2f1831d06360c5c3aa85a306f20d8c05287090dea1e442a082932692241430984b70cc2296491489df0a361912052c5a30bc60d0c6ac869d0e1a327405243438bc64e7c34c9081014b149c9de404995da2aba023c04726a202ec1a184bd096a1a94024831307822d7c8cc829306c63b6a024c363008e02ec0248343097a1a7435284b5014a0c041bc837b04f617ba052c32f27520de41bd8293157a150c0528399258a167460b89a48687012402380bb0b463b9417e83ab06260d8c1bc837b0ac20a4a17ec0bb0b4a480c2d193ab26a207dc93c803d065e0d8c17e86d10f3e2d62052d35123324e449bb40478092139c1a186a50d3a02941bc836306f609ec55e8395008e194c33784b50a22378c51b89a525723b6c60084908cdf0de420046538092139c1a186a50d3a) (q (ReplayFast.packedGroup 6 0x3f0a272c4e505023e92272c5f9014a2d4c7fc44df850e063226ec0a126d107be0f792111be5135e55a8685096711bc25b44759d2a1dcc73c443983f2151220ec7e10c42189c903413b8276321220cc415009e014c70a4417851213921cac31d054d07e605f81f90fca0f349f38b4c83ef174c79f40cb8026005c9d59332817f02fc06583cd03f5032e0fc83cd0bde032c05f92850fca16940fb9271158a466494280cb095a02fc1e684970fca07e43d085ef1d0e16940fb821309220e543839153082e09d41ba8dc28737147ca4f439583f246aa11fc82f047d0d268ae82b588ce115479540cba50a032c25b42758e120ad2065c0bf250a16941e681f703761f940fc87a10f4646f40fd80fd298e0d241ca916b250a02fc03985a503ee084c0fc85ef235e1e8c24b87e50e1209d40658474872b01cc40286fd07290d2605f81fb250a16940fb81bb298e03f403987e503f21e843d191bd0eaa0d2440283958e121c1c2a0841d22a50d260fc87a30eaa02fc94285a503ee06ec0398213092e45ac18d8709247a11d42a042fd8b4a00cc07e935683f30f340fc423f8e5e07d20fcc0bf250a16940fd91bd03ee08540de8d05047e003432c8c87269a00f40fc93a5014a0a9a11fc0bf03f64a1411f8ec10b4a07dc0df8b5f0872489c695423fa50a12dc0a1c0bf250a16941e681f7042a084c0fd91bd095a4c1c0a18395269a00f40fcc2fd0661050e05f92850b4a18fc8549352817f050c94283490c7e42a42d280bf272607e205fc349260e085c0a1928508f64c1c1a487e5017e08fc3df8c18847f050c94283490c7e42a40ab85a504460f7c626823f03f30f340fc436f87be088a1a4c7e523560d2428383cd228d0d260a187e5189a0d240f88e86869331340a192850b4a1f941e681f9235e49c40de8d48847f1b8c0f887a2828705241e68157028608fc3d182b58dfa150211fc14902ae050c1e69285047e150437e8ccd275e1dac5ee4275879a1f9400685410dfa33349d791ab0bb6291211fc15702920dec2a041439fae0f3494285a523260e6c0a987e506de050c18e82b523561e7c92c8a45095a4c243df843b0a4a088c90c94cc82870dbc2968fd7079a4a142d291930736054c0a48275242a08fc20c84ad26120e8c0a184b30f8a0d22259c43b04464c5424ac2e71b2111d694285a524e246bc292843ba97e42b20a1c3cd250a16948c99309095a14b43f2852102861e8c3d091af0e0e088c8a9841d24f1050e8b58143273a33d414a4419847e0f341b7843902a64a142d29193096e4ae4248852108324fe491a83e11b8510e63e087c9250629642f7436f9fae0f3494285a523260e6c0069307056a0e8c11f836e8747182454f436f801a0ad42968149242a479c00682b5079a054c94285a5029209d43f2869d0cb2196c3518c8124de0e8c0fc82151cfe0dbc8e043a3801a02e43c08298856b4a1418e80a5235509d61e68275064a4a142d287e503f21e8c941879f24b20c643b7876b23222d5c891800d056a3e5213ac041064a4a1490a87e5042a079c93c87a325061e7c92c863b0632179c8a98bdd16ae09d49e79307054e107435e439b8fca140c28383a286df14343c8849d1aa615021b6d0ab06520bc41cd91b886731f8c2ee87910cb21a6c9cc902285f717743e38d9329150b860399296858312ac87241c38bce070c1608b908387096c2f382fb0c82070c33b86608387179c17d86412566070c39f838f21850b562f3803d05c20b545af8641012e1dbc1e182f51ae202e217ac26d04de0bcc2e142e1807a179c1708c1d0cc6003405c42e18cee1a6216ac03d0bce474c9d582c111610ad601e8c1d059e22c4454820b079a464a155d0410965076612f92b083af0db4135891f02e6507403e91ea82fb196432d8a8e823b0f843f187c703ae454c137912a81a31ae40888c3e817f18fc51540bd8c660a8a00ec07b017a189c1ff801c814701cc4c4401d850a003405f801d09664ac405e93031a5501c634c9367253d007605e80bf050a0a2c146800d003a32bc038817d05ea03440518495205e407c7d38f691d3e175c16a85fb1541028e17a828d05160a1405f80bd003a32bc038817d24924c0c00680e50ec240bc80f8fa71ed23a7c2eb85fb09be014c0148fc509460adc051811d0e8e1d5c31782b481a30bd4146828b050a02fc05e807102fa189c981800d01ca076406887611ed240541708861077107660478c3d00ea01ec5b68c9b23361f043dd81d90147028c49d40d1817a4c0c21c860505ea01a4146828b050a02f400e807102fa023c93b9249187a189c9818621001a03441b783ab067228bc08e804b27360aac8d3436f8fbe242c7298163159503469248c3d047a0424068949907560dbc0a08bb4887302fc0068b2e85eb0a3414280bd00e2023c93b930305e90e5e0068a5700e600344468a3485eb01cc19b41d98036429c17a8a9a82fb492431087410e961bc4321863b1d9501c605e875100e203ec07a80a7003a02f431393030c4202fc142828b00f60a340be81d9065a0e5c0908095013210e45ae81d90e8e49b44bf443980e61d1c35d926d172905f629f807300f635d403980f501f601ec05384390dd614a407a80fb00ea2f6c64d8119260601ec006817d25be0fa404a8b5d0cf618520bec0fb01ea0464039807510aa05f4334945e8873) (ReplayFast.packedGroup 6 0x4c9c71680f10f5903b6078892c800f026c7b080ed2006174c0038839077208847f792151e0d001e1008ff504a6026c7b080ed2006174c0358fa510a2211445d81671fe22c4c56184771fde3f0c0188633185a0a8474b80070016456c2518547060e16c428984cb0a323ff2129c06b1f4a0ae47e182b704024cc47fa420181da115480140ed80d63e940768201056e0ae49628fc2840301ac7d282e31c5a013412986a30bb6026c7b082011fde00c42ec84a30be24bcc31542e384a6026c7b0806b1f4a08047f783b91072211442880ed01fa00cc2608fc30572059c4328ff107163fd2129c09b1ec201ac7d282011fde40041298e2d09ca0a42129c5f9077220ec3fe8839108a176455b8dcd1069080664380ed840203b47f7420181363d8474b802900d63e942f28ec907fe38b49198011009a13fc22b8ff512da4c2c67686ef1f8503b62348e96817f00d40cf8d7480d701ac80080ed0d1a400c34a8ff9040202fc74b80e91c5a139434280e5027712f48998f36817f01ac80080ed0d2a3fe4346900304020b6416b868501ca04ec05d866322ee02fc25c8a1082772d7c05d840b0cc503b609d8fef01da094622d8ff881db01ac800809b1ec2173409d8fef077220ec3fe8b9d1fe203b4801820101ca094427283f922022cac96c936b24cd0946035809b01da400c10080e503c7029414c413b81da400c1008ec91c5a03a429840ed81363d8403590010b9a03b47f8813b1ff24e84645413b84a2026c7b0806b200203b47f882ad1c5a00e402c846d26524a2c74b85b9071e078a076c25103c6019410080e516263fe407680f11d2e38b401f809907d24bdc04082e302ea4a2c268813a84a3026c7b0806b200217347f783b910761ff42288b9d1fea3fc422e8b2b1ff1080604d8f6100d640042e6825120061a341008fef077220ec3fe8b9d04a63fc2100c25120060804716805901360a041ae846d1d2e494c07e92eb12a10e3e07e809907d2450c4a892f709aa42dc09d435d80d640041288ff90d562052129c2011c5a0a04035900104a2400c346805901363d842e6860d084a44041298c5284a3080471680591a0e3b247f78469089e116c74b8ff51ff200cc9c9863f1d6e03f423d8eb312a10806683806900d6026c14c818d129d01ae1c78e9701363d84014806b10820942035c3bd1fde0e3c74b82851c5a03a404d8f61101e0d747f8804f00d64d3c783818504010d761de8fef071e3a5c683835d1ff211347fa84810b550d761de8fef071e3a5c589835c877b0e3c74b82851c5a03a404d8f6107722104407926708be3fe41de8ff100ca16721dec04f23850e3e1c7809b1ec20ef48018c871fde1d4c27c85851e0e07c44e343bda426119c7f7438f81360a0c19442f3833627c2156c5cd0e223242122c5cd0e220882100c2831fbd026e04d9003040211b474b42018136400c2838fdf055a0034039824504fe09f48008e2d0d1a26540c288cf1fca08049c34245848a233c7d282ad001a141c7ef804b16da0bcc0c28e2d051603f480088151ff10bce039860513023cc42f742459f4a0ab4006809b2006141c7ef8d071fca0974100804b07ca2db452b82450d1a3f0c80092af15d216f43e542ad807a026c80180b90132078e22a8ff48137141c04d8e97007a078c19582ad001a388c7fa82f3089e3fba179cc3325210ab604d8e970a0e0ab416a8ac11b850ab628381e301363a5c16a82011a5509167f28fdf0402493a0f1c09b1d2e078c6438fee83c7026c74b803d048a198c0068e2303c5091604d8e97007a0f3491081e3889e3fd204dc1e305e6026c7e185071fbe09147f283e5055a03a4716827d1f4a070c15c8dc322f646b46618a22855b25341f691ad1986324a122c2f30096078c04d8fc30a0e3f7c18f88cf055a38b40748d2321820b3c6e189470792091415c908114fa3e92156c50704fa3e940e182b91b86251c1e483c722664fcc50e8a9883c7026c7e185071fbe012c91381e3063e233c156827d26763e92156c0a71c5a349c0c286052316077c4e341e38136012c9138fc3014e141c7ef8fe504020f9450882b91f4a09f469382ad03c6271a179c09b014e179c28382f3071e00dc13e90b8871f012c1c782f3001a026c2f385071fbe341c71680e9129a0f947f2831f119e506c6919241124a471431e83a8871f0bcc00685071fbe1d944e78487119e09f46918e2c85e7141c179921d138e273c0ef88ce85e70bcc2f385070c52505c31f835d88ae3fd2179c00d01363f0c2838fdf254a03a4716827d1f4a0ae40e1835d0371026e32090c3077a0034179809b013e00642838fdf04b60e3c930891f1f2246b40e3827d254a03a471643bd8c822d5a179c64116ae35dc96185071fbe096c32085e7001a070c13e826f04d609b413f8e2d0b8650449eb80e905e60ef495245078b421844283460983f6271a2fec3892585141e1898fe50a0e13947168d0709be09ec1b980470386012c7fc8dc30d5e03c43f187ef129a257c24c8581138e0ebc84f894a8bdf0ae47e145078a0e3a5c2d5c46d2005168614490008a0f141c5cd8fee8a0f400c143803d1a0e11447fa8099031a02e2272c507050e0a347b0900109ca23dc42183b91a963fbc298cc871d2d141e2838ff9003a4004290c00d1029141e1408fa501fa3b247f7804b16da284c93382b92662))) (q (ReplayFast.packedGroup 6 0x187c1a8802b00220ffc1c78015010605f4314869b0d461a845ac808523520824063805126b631c46be8cd700621292104cb59001a0f54365853b1bfe082422440858032005400891ef010a4bea106c00d0bb6187c1a8802b00220ffc00c801502fa1a6c351896f043e47bc97d8b59010b08b4874402b82fa02143ce86a10bb6187c12185c105962d64106838f010a05f4314869b0d460afc8a082c909a64c2c1128213042a123c240802a84870b2c00680850176176c30f835102fa18a435186a10b8647c431f821f12fe090c4e38de32456140c9519247079d0b2e30f817d059647c40ff421fa772087c17142cb8d4205f431491730a76003404280bb0bb6187c1a8869b0d462b4c116c93700a102160be86290c3e176c34d86a106a20e3c04285450a7645cc11d8171045a2f541ea941915a62a8c17c872919963a7455e832c845b05f43148b05010b055c30f82cb0bb60e3c1a8817d0c521a8c0428bd515460b8c193823b04590c9e0be800d0bb6187c1a882cb071e02145ea82e3154618a434d86a3064e0d74116c54315fe1ca41de822c86bb4f74867807d00ee4d3499943278a464fbc0ca90cf0bfd0be6006817d0bb6187c1a8838f17aa0b8c55185c30c7e48bc870869b0d461a841098219073607d427390d9017234cc01982cd050609ac860822c85c72a8c006861f0bb6170c31f86a30d424ee44b7821304160e6c3d2408582fa321c04293b90426052e10581f4810b1a8c0a580848597176c30f86a10b822d641e6820c844b140c59182c90abe0c9c1098c81091e150c1fc9464805700ac56f8510841b1c141ae417d8c52187c2ed869b0d461a8497f85a7041a05f42a083d513421a8c931800d01761a8c0be9173089105f60be82250a121bdc17c42258c521a8c35085a7041a0b2c3dc817d044a2d6429382cb02fa003431486a324c6187c2ed85c30e560e3c05d863f135e4d3c224422586721c920bec2cb0a4e1a8c35085a7040e4aac93186290c3e176c0be82e28413321c619940c82fb1a8c35085a70412089495592630c5218440be83c324010b8e3dc8b5917920ea439542cb8d421a8c2d3820d0d360b2c3e3422d882e187c34d8b030bb61a842a1854505c608b40ab82430e420c9c4bf91ad07aa0b9c68e4327964639fc8a042438c3e176c2e191f1048508b635085db0c3e105c34d8b030a8615141718511045a0c9c7a083ab07410b8e26785190a36170c95b863a845b1a6c58185450c3e144437b92290891021630f869b1606176c350800d190e12a41bb822d05c602142a284ff264e278c75680f905ce452490e83c9040e37f450342e3921e498c17389c71d3e077c788422d8c3e1a6c58185db0d4208b417185430a82243c9318509071e2e52171d101277e1a3a0a5c4a90c3e176c34d86a125fe0b8c4a2816f045a4d0c8b99329245a052c4bf42e389521a6c5819327071e4d3c86094630d361a841be8fb705c651ba1bec28f0bb61a6c35086cd06fa32ec10d44a986c60de41b9934f190e0ddc144869b16060e821bbc3ab1cee1822171c50921890b2e2ed861f06a10b262df914127922bc2151c17502a1086e8ce82e304f1055631487570c42496c038414f81760c3418c831f02aa09fc9a7821b028207ac0f2806f0076447c0a78bdb0595086e20b91a11b85055601d80b902ae052418c831f02aa0ddc8bf854482ab01bc1928319061a07940f5814902ae055410d8dc304ba00549b682a7054619a4049854503f21fbc25485412712147454f8c0d298209e2151c7e923e5086e0f2814903d601bc01d939483e34fac81984ed202d05560f5806f03ca447c0a0830d063e00ec0a78bdb009622c20a7cf73059221a4959406f87c201bc1ed8d2a80df00343e487b700de1aa435780a5018e097c14b9351271d01be1c7814f242601ba0a7c61f0c520034063825f04361f2410f87b7041a1f1401d89a71c46519442785a70a8a150c281852526a246a2037c0a70b6a01441dc883f120601bc0a7800d08ce375c6808ca90b2e1e342278d451b4a07c4848406f864a0552001c8f111ea214440782a3000601ba0aac0c704be055418e84d102aa1d44286831d0bba031c12f87c500760a3c0cf84b9096a15140fc937c89a300741474155863a0552265c099196112e601d815b1ed6007407d80f50dd605560aa8290894707e4524448b92a2016414843398bc60ce46324381833e3dac4a885450702015c02a82411ba101c62ed908100e1121e33585dd0d8e476a163c489058e122a209c18d05310fb60908abf21da4e9a1eec63f01990f1e1f086590cb61a7408e86cf21321a948cc92b100f20f745fd826f03960f0c84b43bd862e0be21c7cc5f082d0d761a8879f0cc90d4631e915085c7187c14c425189fa3cba100c03f0825026e0ee89c6800f09440038fee80d73ddc1a8400780d63e9410090010bf2026c7b080071ff248543de8f06840308041288fee84a7210c1dc4251800e0942043c08709d2094c8b98fee84a713e47834201a3ba021e10080071ff201ac7d2809b1ec2341c1298fef0bb2021c223845f1c5a3fd474b801d00b60934657848301324bdc47f895084a7080499382531fea177c0038ff9242e113474b425380d63e94716804d000e3fe4078809b1ec2341c24090030ba624b2100c09b1ec2001c7fc806b1f4a3fc402987531fde) (q (ReplayFast.packedGroup 6 0xf843208b3d082601d403d939d01aa085c83b87e504960bdc03982c5050209ac5eb810906da1cbc3ac9069099a148ca4683ed1f6d023e04780d30cc626ec15e408f8cc6007406980d506ba01cc320837f00960b44140837d0bca0f746438ce302fa434c0478be30ec50df6069835d06fe012c17b807b07360df45dd8bd708910e6e06a804b05a20a04135825f003a2dec30c437f80960404069837f00ea01ec06a82d1050209ac15580d307c20d74320821706da1e4c3cb872f07861d641cd8bfa86ff09f46b842bd857a034a1bec51f21310c0e59e8298857b0f841ae8641031a0a6414785db2745034e0698662852b3a342a240d3978a49841e180d30bca0d74930876f26624b1494182bd0f3e1f940398303080247ec155844881a7179c2db80d30c820ac400e9261002a0a5415e82eb04f20a4214ac3c324c1034e930876f06ba034c1e18ccc81a70df41ae8641056200549ad8b3d178a4e742f3827901a60a521bec6410562027c72f926082fb32040be42f7847a198c17b92c524c20f148d242f78cc60f3406a8663047a0d7432092d525062d7c17b82d086bb178c5e2433f80564972165c23b26650afe2f289a0857319f442780db09121804306930d21a60ae46e188531b8616f42db82bf050e00dc6619025016a197c1ff8eca857f370c1b98296857319f42448601271508e65b4829682cf0cb48b69362808f089479a82bf0572059c2ed823900960d740238c4f00e20b2c301828e8597454c3e542b9808e0ae41658f4306ee0cfc73d437781fa050a15cc23906ba0a6211cc2251e6a0d7477585d90062011c627825510721fe44228239031a0a041658ef31e8603f473d8453273a3cf41bb8f3900a60ae21bbc47719e908e611c80a51e85050e33184b7097a050c05d435d8bce089479a80470cc218fc2278f3c867f08942348f34864f198c25b84bd02862cc211cc22508b63cd2112c23904490b268a088b6844b08940b38e070bbe0fec1ff800f008e0b240278f390c021094294862a859308940b38e07242639ec1648c5f0f5a3baa164c04701ca03ac25e8f42847308942ef83ff0022003c62f8eeb242639ec1fd81671c0e011c11c8f4d243620e43fc85270a664cdc315891308b23ce42f88f3d009e4d5211cc2250bbe0fec023853326bd089602382391c0e089473d82c901fa494c25e85350f023412164cf43044a39ec64384611e99089611c8e071d92089211cc2391cf60b240788f431e96321c7a6868d18be3bac1568f391626115479e42c99e9608e473d8c871e9a1a340348c4f0592063437342c9808e25c211cc23908ae3cf211ccf4b01d2029c1648b131e72239411c42c980d2011c7a181070d2a25c2023c047059239ea112c46d1e99011e1128eeb1736011c7a684671e690b8623b82aa844b0b8479a833f1e7a484c02382251c0e1a14193433f808e11547a643279e961aac1568b131e710b8602382bf88ce3d3215cc5fb08222aa415f404780560894703800d008e3bac15c849f1e850ae611282e11c0d011e02382c91cf6003416a827b017648747ca404780560894703800d189e0a4c14b82b9008e03c47a142c9844a381c07486e0857300347a582251c0e1a146278ef3052e01342fc89d9056e0ae477e92c324c2027c023837e844b0b241128f3485933b247a682c908da39ea164d3290b723b247a6803902ce003416480150236115479e90a920f23232164d3290b723b247a6803907fa059c00687a9189e11542308f3d1e86026491d914d228611ec85b8df30b1908961f982c91e7208942348e7a85930b247758f3502ce3d2c34282f980621734388912885c7172c55a90cd17390b861278069001a078a165c167102a3d2a164c27d006e059c7a582cb1a160b2426080971a0a003440a8f4285933cf473d845305910b2e13e8ef300963bf4166933a85934fd479a42bf88de0afa0b3d3271e6a059c22d8f42857f3c9c77e416782ce4c9c79a4167803a0a2c142828d1dd63bcc78c83b91072211415f8f6b0f020b2479c80530bf6059c1348aa9056e0ccc19a8efd000e45b45ff42c9857e007402d838b12a23cf42298e7a857f0a2c77582851de60ee441c8845051a0afc00e82e108ce3d342ed89a70be2180479c805302ce2aa415b8efd28e60cc215fc2850d4e1a7c3518f4d264e3cd415f8f391de617ec0298c4f05160a3430f86251dd63c641dc845110723cf4422826915520cd477e80070d9a472215fc6a31e9a0e2c2288f3c848700cc711423998be3baa116c7fd18f50896233845b089e3d347a18f3d043f11dc9c940df993a2d6433290e10c7e4b648cc80de842b153424e420d801a00ac05281cd04131edc1044169842642a4991411d823a317c32d93290056003414c80a518be4ca4149829907fe003c3f186af02d2301c37985f3067e527208ec11d0fc600ac00681cd014a08263e486ae82fb444c2a1411d82fa003432d865904121a743dc811d041a3e520bec709042a196c32c87e3001a082434e820d0f3e0c7c0be81c31f290856104869d0fc600ac00682990522097c48280c723e22dbca06420d84121a7432c865b041a1f8c1ed9247139e243c4db839c841b444c37d928c8413196c32c802b185105f612f80c70f2650345234085a8de1512015c02b0022176c00a861f010a170c8f8863f27fa08e2042c20d0bb6) (ReplayFast.packedGroup 6 0xc6c62f85c7001204a418c8051011a2a4c116408d8f161ae426a8eba80a3024400180450636317c2e3800902520ba418c84fb0f161ae401080d109a638ca001c003008a0c6c04681290122014404d8ed8811b0144189831903f5014618d8003008a0144a038fdd007a04a4174802100120444711908704f60a247de908f009a099a028c31b008a000c6eb84de80070a24046803d10ce000c4a7831b05d2000c04682a109be031c0288dd316b6339a046c003050e0c6c1c4894e80070ba418d80e918be000c2338ebe80070a24072803d18be04a40048111008a0c6c18c85c7000641cc2289085013202dc0e78a930249000e17480450636317c2e380e5280e02440048129011a000c1b982f71dba416c892845120f502362338fd0800718cc1c3868d01ce03bc0788021009e2e74478800310a21fe40468181017a0a7c55a83d9057611ca048c313008a0c6c0488c5f208e119c82b409186020c4c0488319014e1822180c12903be0246022831301223ac401e88670626011404880090d7204a4174904506ba13f4144905309a6162449e40918512317c23383130602073c75483a5007a02449108313244a40fa048c6330626410c2e780090d7204a41748021022202421d2cea907e23f2a048c3a5207a024413d8fa8874b00f4189904300a20a1c18d83190d1a0e94633903a874b063404c8477016e0aac24b843e8123024488443018b9e04a4174802100120c043c480d0860313ec09442e985d20c4c23a828718be38e418d8129060211ac2288de51c7600f491081cf074911d61748c5f025200241438045063611d42838c5f0b9e1e2c29284fd0ee6278411681cf1bc200f422892211c39149670d84fb13c111d61748c5f02520024143804506260c6c18c85070f1614943b984750c1114960e783f11bb9141ea178e4e85d3317c0048287008a04a4189831b1cd238fc72682e91c42141c3c6877285d30c6c02282871cd204a462f8e4d09fa00241898e3f070e045466d8ded10da00f441288d9039e0ba49108e5a8a0f073c0ee83f11bd9135601784fd0a0d11d60048287008a04a4189830109f6278470d85251c890fc601e83f085430c6c26a422d804e0774068400b809e17ec554400985120c04022831300123f8c62f84671fc10026180831b000e1e341808129008a0a1c18d80070a6e0c4c18c8c5f001238ac713400998be1724010822d09f63fb40f08469089e08241fb84751fe616cc2d881251122224c292800b001221443fe8fc1054237344d9422d98be13ec22a84671d263f9c2928fbf0d1a18cc88e853111f616c411645379ffe38a42e7802113d63feca1284671fd502f61c380910179099627e826489cf044c55343ff804e00840178de686bb173c2ea9044822b077401381110d720e1c08a8136856b2784174906284cb175408886b904c9011614380450bce0c4c180831b06e609ec15a83ff041a0d749ec43a59c8238e449e8e24808b0c6c0528045011e00341d285e702520c4c1808289050e137c33080c7176201445d38b8f170e2e2c31685f90baa22ba1d2c3a509cd141e660929c89cf01a418d837304f60e240e1820d1b850ffe9f084de874b0dcc16a82f682bb00340ae4389a866137a15ac2890bce0c4c180808f0bfa0e24052809f2626498476283a48413172415a412987fe2e6c1ff820906360c640948c49050e063401e8e2306910ffe18d8319025208241438e0518920c4c73c80e9031a39e479280470f4607ec3c688ea856b1e3427b84d28413179c143825b07fe0dcc14482b5014a07343e287b70f7e0824a1642b585120c6c18c80e509be023c0638051182631145ad8b768253119c23683190252317c739412982520c645cd82b489ab501c9b284de82530c6c18c850706020c4c29284e709aa4db4023878b0c9e1e8c29b8731025213dc77d83870aee16142b68ae713ce125c572453793c2119c77d450789ce4db418c830108ce3c02273c4d506360c6402383130602149427383190602141c1448f048a0f0c04189852509d20c6c18c804709aa1e2c34684e71dea18cc88e853111f2240435b8851108a225c7818b6b1dda0a0427f8df512463c02273c4e913c2119c5cd8efa89ab0c6c18c804706260c0477f86b909aa139c78f82891e46119c78d85ed212a13a4283868d0f1214c62e787370dd114963258c51105d141e316863322863be43bf882e89cf18c418d8319008e0c4c1808eff0d72173c13d82891dde3c8c3468a0889ab0c4c18c8c5f09aa3c6a272cc5f1e351356189831908d639c2269c6e923f2248a268c5450a8244cc88082e6899f45348a1928b09fe00e407e847b247642a46088eb320f202049db84bc899b10542d8892a896b4d040048b3e8953044435c8c5685d3044435c82e8894b2aac27a4067802a019a037c06f28bd0bce03782f2893f172c5ce44898e462452217c02b1419104603789b4833301bc0cc440180de2f6a1f1c3e305ed0b063f782c081b7036c877423792ca167c11b43ed8142286a1eac4c1011f003404740b5807602d41e1c1eb00de37421dec53727b90ea60a48af6874300748b3439d9a1210aa1cdc35f15390dfe037842e86fb0034047835da1a2478432f42f79f2a003469542c58d5e00ac35642bd8d5e0294354417d9b720ac2069d2090a75023e33180d31ae2023c06989bb06ba))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0f486d1109e42a42e0899f0d9d1b4629a86cd00be14bc11d806303d2065c0a4853903f2107c2df8fbb0d9f0d9408646cd8a5e108421285bd02d214bc210819704764aac11180e105ed0f7e11d85a70f5e05242978535035643048e2816d1c02301460585bd0b7e4c8c1ef855f228511264ff866908910e261c4918512e90dd63f983748263206c36c81311a411b2e3f786a884cf01f403b82668d8b11fc02d82668d77018c21046b580960b12358d3210a891ab63028cb48d4307e429e469b956a013c520467f8b4a1682267c04b059e370a115c67f059d08a64e3822b04522532028c051099d1a660288e9c842b014410a469780a2523234ac05126d10e06028838088270144209407180a201c219cc0510671161e028858682ab01440aa41ed80a207b20f7c05103dd137602884dc8d0701446dc42fb80a20bea17ec05105f910ee028843a831b01440c6439980a20e622acc0510ab119f602886ea839b01440e643df80a20f7a242c051090919ee0288fb88cdf0144a0c466d80a2506a335c0510e99183e028860e8cd30144813464780a2366a322c05119fd0ea602883a8873b01441ce464380a2488a31dc051238d18be02890c48c37014470b461780a23dea215c051085518560288d4882430144090460580a22d122fec0510e8917ce0288df28bdf014460f45c780a2190a177c05105dd16d60289068893b014424e45b180a2522a2d5c051274d168602893888b1b01445df457780a250321dec0510779153602894548a970144a11453780a24f4a298c0511d651496028944e8a0f014487444fd80a250a2272c0512731137e028939a89af01447b944d580a21b12269c0510e2d018e0288062896701446b7449b80a2357a240c051090111d60288d5888e701446a9446b80a234ca231c0510c7511760288cf0834f01440d3444b80a2186a219c051157d0f8602889bc87b7014463a43d980a219a21d8c0510d950e960288c54873f01443c1438980a2308a1b7c0512191063e028818e86bb01445f6432f80a21b32195c05117850c660288bb4862701445d0430780a2465a180c051169d0bd60288adc85d301443e5411980a20462158c0510f8d088e028822284ef01441b7425b80a209dc04b825b052e32fc9d682b104de1bc212dc277012e3eec4cf882f05620a6412e825b0642126c1cf82f5052d09de3a8899f158e1914006882f04ee02ea063c4f9018d0b1e509894f05ae299a15dc2191321030e0618f22846308c457042b58cda4bf462c8384855b2ae430b42a180a21ac214fc7b927c9089e1138e18851301449fb8514850f0d8443c426780a208ec99e4265848e433a116c05119ee11dc10482ab24724e2428f85a31cfd082623b830683bb14e429a870c830301449a64129811e02ea092c939079d0456233844f210504361978003065503ae9639331058d02f60618f2301d63c6c9098e71017a11b479240ef8f32011a061c10d1dc203ac78d80c3017a3c940778df9024a3c840948e712436116441c8f1f0ff22c4c08a84d71e3905f62598ab482530494790810d1dc203bc6fc8023017a3c940758f1b225220e43fc92170b72115478f8b13229a2bbc78e4125817a1184792411581de37e40868ee101d63c6c58982ad1e3903be05e8f2501de014405e8f2501d63c6c08a932908aa3c7c2dc8611099d045605e8f2508c23c82086c0eb09c9039e428884516d5031e27b8046818702f479280c308ce3c6a061c0c71bf2030c07340c7801a007408680c71e41043605e8f2501fa03be2368e708187039403480ef00a202f47928f21020e030c2a5844b08ba3c7c78d8c391cc24c72077c0bd1e4a174c0778f1d009e24b2077c0bd1e4a03ac78d8b1308aa3c7a075c0bd08ce3c92073cc5f1dc103460258f37244e0bda063c8151e4502f605e8df91d923c6c234844f08b639c478f8f2100660f5404c86e319ee03f498f92c1092e12f493582f6817b02f46438e710bca0fec284846308ae3c8478f898b07ba0afc352879e817b02f406382d500063abc17b40c7818e3c6a05ecf1b017a031e2348e70817b02f422d8f20817b3b841dc88390ff2113c78f863f2726087c5ee846f1e3a2ad4791409b80a205f2048c077035502365f9918e810711542368ecc80a30f841ed82f6808b3dac0ad40098a322bd2001c2890252000c174800901220114010878b0b9e13ec0f080d0808b014401e886700a200f400180090252023402280830136336c43688251066236204dc00900061ae4048812909aa0ec449e4045800604a404882e900420024022809b009a02f40868cdb070e0a8413d8fa2817b2244128409b82221fdc400881d121a21ac132408d818e04a4001800900a2026c66d810d008a024404682e8813702440048045070e0a847e7408d807a0084088881d026e073c1f88fcf24420ad2028c00900061ae4048812905d2008408880450636317c2e38051011a077404d9071018e045409b8fcf103a1fe405e9059009e17dc55a8b8d106e11bc2198f2720c502f6094809103ba0ba40108009022204dc40f880b008a02f413d906b1f5e03ac026806c818f04a427d8002817b04a404881dd00060ba401080090222011408a81371f9e208c561827b20c63ebc045804d1001026e04681dd022213f4092408d8d723b5c1048ebc80a30244001878b008a) (ReplayFast.packedGroup 6 0x9942d191e9056209cc23d84ad04f6255454382d705b2286452883bf17f509ee256804b01b61db42d182b10a36156c81284ce84e716542c98a6f0a3637fa132c2530cc6012c2c784bd011e489c8ba877484a7163c532859509562972127c04b0b2a164c2c786610cca1a940ea876d093a29bc2558a8483ab16542c8858f14e212ac54641bd89fe2fc20c1c4ff1b3905ae27f8db282bb18f4150891282530f941dd40c78d3a1a941ce40a98a32082204ed29d01134444206405380a6163c04e8663011218fc89e86610bce02a44908a64815303f42094089813a00dc0298663190e01cc05480c7009602240949227081230ac8ba815c825316542c981290b22164c2c78a85179a2a32063c09d015203f400f803700a6198c2c780c702d60aac8cc8775031a37aa0b5c5950b2604a625685271611031e2ca84f724f612b458340a9990e36642278d5c813b014c01b8663013a4e4c8cc80bb014345dc6e1409d817602262c8858f0945014e029800d006e163c04482ab233202ec0c184988113014c2559393001a007c2ca85910b2602ec5388a6f1fae149c2968a7714da1b7c53a4053a3be00dc00685950b1e012c5399199067e126201bc08f0b1e00dc0298a9112b20b64094866322ee2952029c16b025100de02585950b1e297453284ab0fde0b1200fc01f180606f46ec8c871ae636f40298685006e2ecc2ca86a31baa0b8c6ca821f089e36b2029cdbd037a376400f8c0300a6050c331804b244e45d417b4053811e050a00fc01f1912317c029401f837a376422b8dad006e2ecc6de808919d22b0c6ca809d1ae6007c05488e517ea375204ec4571b5a36f40448ce91586365401b8bb30bb206aa044c089003e014e2348d72803f115c6d680371766007c0de8dd91b7a20f49198b13008e13a46ca804f04ca475c08988c0806f031c6de81bd1bb2014c0508dd5013a36b47648d73006e3224018868b19d218e49a388ac818f300c0de8dd9013a36b476484531ae50286300801d0d46093425e852d222d027602981bd1bb236f484e8477013a02840ea403780a6016c6de81bd1bb200dc0638dad0c7e427423b8eb7013a075633f82aa80a736540298c89018e36b413e85950b2632f44538d0b19d1031e0de8dd91d92113c6b940539b2a06f46ec8ec91ae616542c980c71baa0a1465e80530bf6105412988a4818f093c6ca81bd1bb23b246b98611081a1fe44488907037a37646de8ec91ae611a40638c03033e03f4052848a837b36f40de84551b5a2c4c0ea42678c0218ac2ca858f08ee107c2968a72837b36541398bb3037a4c9c0ea41bd837a322413d87f911e2099a13dc593224e103465e827f1ba909ce233846d180616542c9804f081e1fe44788d732426099e3e78dd4847f16542c988b4837b06f40eac4671ae506f60de80230ba608fc60191191b7a484c6ea85950ff22ad46ca8b1303a908fe11f8dd522e64d3c2748047243620e445d91d704cb13fc6e5423f837a36f42ca8c9110721fe455a84591b2a2c4c6d641bd837a2eca115c09d09b906f60de846d180506f60de81d588aa36b20decdbd01fa090a0d5c0310b2a164c027825503aa103a0cbc6a30cea06ac3dc87910ede0f1c1578197251a09ec1c185870a7906ae32d86590cea0ac424e91130a75065e939865b0d4600343c8819726a24eac0a780a5021a15441398238832f2c140fd416f869a0d1c153416da4b22b6a076c04f01d9052600e8e2f0a99032e212848306dd017e1ba81ab02da08ec29785a30196017c0a4853902de07d410981970cf647420cbc14902de08ec0fa8213180a099c132416f835608ec0cb816f07b23414492419780e6017c0b681ab095614e429785a30196370c07083eb159e450c31d822b0e9d05b603981ab096e05b40cb823b0a5e168c0a48539123e46740de8551240608fa0dec5b90b82190417786d282db0de40a4816d180a08ec0fa8197034f099c8e2416d8a6a494c0b681e9037a06ac0a48d0506f246fa0b6c1970356032c0a4823b00e612dc2d181f90a62069c8598223054e05b49018388832f05240d5823b042607d410c82fd06f246ca065c1ab0b4605242978535047601cc0e0815f073e0eb40cb81a707b20f7c065842a87bf157423d942a875b06ac0a4815f073e125c29a81c10b4614bc03982fd27564304215855f0aba48e433c84ab06ea133a1cfc7bb19ee48ba1b2c47b19ee154c25b846b05621b2c86b826b0bfd06ae931807325563cda0b5c1f90cc505a653e82a680bf14bc11d805f02d2084c23f86ba82d314bc02f82090b46052429a81f9047605a411185a100c605ac23e842b0aba480c30d416980be168c29781f9037e07040b4841f230a0e7a0b4c149042208ec02f85a30a5e07e40df81c10c36016c0d58535041214e425581690b82267c0fc8535001e0ff4331823b029228541b283ac82d3017c2d1852f03f206fc0e0861b083611f425582110a6a003c1fe82090a7205a42e1865d0b620cbc50a83ad829217cc086416980be11f42d1852f03f206fc0e0861b00b614e42dd9183124a185a02fc52f0a6a08ec0b4805f075a1c4c1fe83fb042606f40e0800f0b72110c9914169829214bc11d807307be065402d8af90d7a16f40b481f5089300cc0c0405f829208ec0cb805f02be112202fc1970476169c3d981490a7214d40fc86cd00c6)) (q (ReplayFast.packedGroup 6 0x7c0338be50c7e178c1278bea80cf014c2278bd880a7014c284801e80a72fac00f805317ee0e643a8833917fa119c033405380a62f7c0448bd9015313e402840898f32007a029c01f00a613bc27c8bf117b21b1c28c912d0bd1014e00f805300cf1e645ec405397d61654583844f08ee2f92028c08918d900be31e82f4803f16542c8801f02ba00bc0288067176e014c9b6917325162ef45fb8b73192220e43fc88bb156a2f7c1fe83fb001e16dc21284f50a322fc2029c15d00a200bc0de815d00a2019c5db801f0b22014c2528bbc80a7317c0174051805e09940b5802f2426014c2c9925318be13fc02880a901ae37046e28c7708aa32446ce81831071035e00f8c25118a210c06b8053190632446e740d7803e1adc017816b0b22164c0e2845518fa31bc4508b1318d102a6028802f02d6494c27f80672426014c00f85910b26312c6238c410d6e11544508c37162630c2028c02f02d6494c27f806700a6007c2c8858f00a22de46258c4101fa30943c48455117e035c61b4051805e05ac9298c5f015203f4028802f24a613fc62f8053003e16442c78c77190630943c48455117e31bc06bc8d32476073c2c5405182d603f4017925309fe014c00f80d700a2371206bc02d0b22035c27381cf02fe2d8a028c16b005e494c27f92170b72484c029801f08aa07140288d9c838b164425240a9805e007c2c881c5094a2dfa033d215005f0574029801f00ce00bc0548bd91ada13ec6158063033311546ab40a9805e13dc00f402f80ce014c05482e9005e119c13380638076388a017c0a9005e007c0cc82fd04a222ec1598c2502d6014c233806285fb02a40178025003e175439d42b380a6119c6c7424d886204ca0ccc053056502a6033815d00a6007c2c8858f17b235b43c480a911a20662054c15d17b2007c0298d6d0f12019c2c8858f01520666218858a8153007c0298d6d02ba2f64017806711ae235442189110152053c1a340a9803e22ec6128d630ff205ac0298d6d08aa355c0178c2b033202a46a841998b2a164c02784cc805f019c0ae8053005e2f646b68b9308aa090c6ab402f803e13dc017409d80ae01541e1402f85d2014c0cc8467175a014c00f846700ce00bc6e78285196e00cc09685d5013a363c12988a5108608841458c82813b05ac03385910b1e0e2c4cd805b049a1444a4a80810a5e2d02017c033003e00bc233816b00a602746c7805b010206a46948b2100c7371403182668333066417442b388ce312a0ccc16b00a6119c62581991759099e2278da6845b311c0a78c7c80cf0acc116815d00a6007c1338bd91ada30ac3c4803b00ce0cfc17e8d62868f45c4631433f803e1e242e78c251176353a17ec0731aea140c8d58a8280cf08b4133816b02ba2f6461580f701fe04640298d6d003e1e2403480730b2613a4276867d1ac60794a6391ab09ae019c545426788ce014c625805302d605745fe801f09ee00ec07b80ff00e616442c982671b8a35d428181e504ee29ec26c8a7884cf007c0129160845b05ac00f82b3045a0acc17e818500e600340298d6d04ce359c346899484cf0acc17e818501ca007c0298d6d0b9e13ec0b584b518c6003413f85e1193240d440487f904a611546a882671aad0bf6159806905fa063468642fd82d6007c116c2e901fe03dc128846702d6014c6c7844f045a369a128c23f22220942159c16b00a60acc17480fd057d0ba60ae805305af119c5fe42bf88ce2eb2159c16b02ba2f6407e8b928117026404b808a855f34641f28d3a84f700940178b7884cb13a4929416b80a636dc0b584671ab905ae00f815d17d600fc13280cf07fa164490b85ed18e612940b542658a162d9c1328db282bb0574029846d1b6d0996282907c84a716542c9896683ab02fc0cf878103da27e20c1c7f916264d146c2415d88da014c00f84691ada057427d92151895057602984691ada05746c78b1308ae369a0aec05302ba373c2348d6d003e165490a8c5f1896320c01381df01ae371427f928b15e62eb20aec05308d235b49a78c4b004e077c029934f1896007c9a18dc501af159461240638a3211dc2108b3b0b361694031408b999218e46ab40538116075402980d702ba11a46ab415d80a60754045845701af2f642278be4819b1a8c2ed8bdd273a184c31e82e881170754029801f0306099406b8253003e014c0c181d504ca035c6df8c5f011631f4351815d17b9022e48485e50b2a164441c889b019a1a8c6d0824f011618b421a40cd907e240c41c889b246613a42f280cd0cc62f143be86e50e5a244c139cda10c72338206bcbeb17ee317c3518bdd22e61bfc5de891309d21df439680d684cb099441e8bb684cb17942ca859118be44bc0678c47186e30245ee808b0bae18b421a93111159060e0ea8053107a060c61b8457176d060e00f805303aa0994919913b0022003c62f85e5265236fc139827b0306115c637427b88ae2e7a0c1c591192220e445d84f508ae060a139c59517ca2ef45b98c9110721fe444d8ab50c722f7c5e38641178a0acc332876f0a0d09965f5825388ae36620eac05303aa2fac2348d5d07ba0afc08e923283ab18fc1278a3f0bce2f742ca85910b1e094c5388a8d159e110c59481d5134a12b42d185a5099e0054115917b22920da476d829284a718fc1278a3f0096164c12986630eda) (q (ReplayFast.packedGroup 6 0x154c0e28904812b001404a8052806300140298031012b03f4036cd0500cf024c04a8694806302a400f803100ce2ea445288111086030c1dc8d25063631f2018c01f0a0200c405480ff26fa00142c8858f00da15149068b27090e01cc28d876d097a1a9c158406d803e140401880a901fe4df4002826500a607e415f8025047e013c4528811259a01b207fc01f0eaa1d4469280671752229440888430187013c012805300da03241dc80e5045902a6054840d0ff223c42fb8031003e14043638005080a014c01980fe815302a420688a51086030c1728b7e818702a420687f91122229442189231922030c27c8c088187103445288431922009405488110b96007c280859306220c7462e8ab30e5a4dc40bf84d0815310343fc8891114a220c40885cb0c2200c400f850100a6164c190831b064a0c3c129827b01520fdc02784f91842030c60d8ab30e5a01b49b8937d01ca0d843be9407076e0e1c60a40a981522de2129c053007a10343fc88f10bee00c400f85010d8e001420280ff81fa127c8cf86850e5a12f425b937d03f2145c89f80b6806303fc20690cb006103fe00f85dd0bc6119c6e74031803e17ac2f185b90a021b1c0028053081a22943fc88431122119c64189070062369c04c9143229a155423d84f904ee312c07f81eb247d00c6029863919ca025c6488d0517590016044801f1aba00142f18050800b00c45d180050ff223c40298033003e00046d985010112357420285930b1e094c6da85f7233e1cb49be825716222c54297892103f22d8a12bc01f0d8e014c2338db7089e13e46cc80cf01322eac08f851725f5094e00f850100a61d4400e937d067236dc22882431b3100c600f80011b6614040448d5d006236d43a8937d067201462338db6806302246ae823f0ff223c445288431022009400f80011b6614042fb9371233e05fc3968c910a821514639832106362d2c8bf82e71a3d0016129840d056500060298001007e17a400f4001800a007c0008c2b0a1a0142000c031000a357402985950226475c46288bd104e22741298c9904ce00046b380fd156a2e4a000c253193216542c982671ace095c2fb817f00021052133cd5d050a09941418b931ada343413f818518c6174c9a0425784a6326402985951ace2ad45c9827d0502122a018c00509d20144277803080a300146ae805300a2031c46288bd117e210c44e88ab04a6022c64c825705ae099c5c942d780a6357401d801f0b2a164c0279345082a359c2f885dd0ea20e6431585450a8210bc00685a502ea0dfa12bc0530b2a164c039819f029e2e4c631804f004610542d4825680a3007c1888cee8063014c00f885b185500162758005112222643fc88bb1086475c01840058b22164c02884c5098600142d683f680a3231445e8843113a0144018c40d04a6014c00f803105ae1d44142801d181e14341c042d780a6311c6da8cb304cf03f45b74031847e2de4033801f174609941928bad16fe00c464a4051917a2274129823f118a210c1f9801f00a2099c5d18ba9170617743a882650c062eb431584170ba208845bf426780a222f444e825304ce0ace65582851b69099e02888bd113a094c462884304ce32cc13e8c7d0bb20882133c253050a09942338cb684cb007c3a886a3067201c2128c4f323ad093e2ca85910b26163c5a484ab167107162f187950d4a197206bc5c70881014e06b846900a506f631f824e83071e543c885590a3e0ac20afc4ef23ad035e0c180d700a616542c885930b1e057c58e8b1f161212b44b580ad13e605ae0e092e882bf035c0448c2b0306014c00f85950b22164c2c7815f03be27bc4fb89f5095a12ac22b846d1aae35b421b85e326721e543b6816a82bf02240c180530b2a163c0af81c5037a2c320e2c0890306035c02985950b2209040fa81c1161606f623b84571aad057e044818301ae014c00f85950b22057c0fc824103ea084c0e08b0b095627f40de415f8112354406b8c0500a6007c2ca85910b1e2c9c58689310382057c0fa820b038a178c2ee85eb1ada359c63192052435071645b85170b7a12440a885010a8a154c2394183803e1e646ae40d7803e060c029801f217a035c02981bd88da35b206bc0d70b2a163c5328a5d08ee11f424684ab064d035e00f80d7217a354206bc01f01ae060e85e8d5c81af007c06b81bd0bba07144528843030635b422b86a31aae4ce43c8879506ba2f4c9148dff08f213920e2c253047e32641428b928307035c00f921b030506f606b8d67081a2294421801f1ace352c0c1c32518c505ae25e84b703f211e424e89f282bb0c9400f40d7a17a007a033c40d047e2ea2029c01f00a62edc03390bd17b1019e03382d6818f1b0408b91f480cf019c00f85e300a62edc2868beb07ea031c1cc866b17ee1a7435284750cde0c943968743177a32b4231941e818f019c00f85e300a62edc2868beb0f221e5422784eb17ca2fc431f9275023e1274063861280cf007c2f18053176e14345f585950b1e019c93a86c70a36035c3c887950562113c28b8be5087a2cdc1f685a504ed035e0298bb7003e49d4286858f26fa14b458a4067803e178c0298bb70a1a2fac2c9844f17ca18fc03387910f2a37fc23c8cb9093a13941588acd062248a4305831d17962f0419a8bce80cf18fc437801e80a7014c5ec846717fa) (ReplayFast.packedGroup 6 0x46a4255803708da3a0a01bc0370f12020a01bd1b70c9e4b245a8846d01063b1c2fa8e74803f002490984171efe007c327800924261804700869f0d4e003434285d3006e09540fb883f0b6618b44818049209a01448328929241613a482f851901a501462ee83a50b85012605d81e903dd00de011802d1c8a431c1a4401f8c9e0024909877d0caa160c2c487890f1e4194826839906420c2c28685011efe3f9c795905f022e152200cc78914d50026353859d08ee00540da851f01ad000600f8053003217740008601001208043a88d5d0c56269c353869f1ada0e942e184551aae171c28f8208801300640008601003e17743a8862b0056014400c8001003e177430087510c5600340298009006e2c8c60880ba806f0064000801f0bba18043a8862b0d3e1a9c2c8858f049e147c92582fa8003000400c8d7f04ca363c029921308ce354200cc00100a6007c00c80372632354201bc0010032007c0248037063a30c201bc037000200646c68c688093000400c8d131b16012401b8c69011230c427c821c8113000400c801f011214040299275012a113c0318d788113000400c803718d201ac6c24019803201240348037053101ae27587528063061408984ef268100660248037003e00643aa80891aba359c631831d185600246b1815f2376231200cc037003231cc0188d8d019d00c618e801e803300640298467089e373c10f8da08033007c18e87550092002400c80ff09d600c200cc0371882363463b400980a6007c2ca85930a0214640048b090a7615040098019095a017c05b4049806e01ac0458097003e027406180491b661d540d485010a321502061c09d00a600cc000801f1afe361407e87550352140404085450a8201542d285a30096191a04ec001003e030c634831d013a30c2061c01f009231cc18e80cf013b094464b83b88093014c07e80490346064c1ec80c2811701ac0458097974600045cc8053057e113c10f8b9e8117014c019808b00d600dc000801f012e35fc639805b013a033c43b8839117609446d9850115f6146400486bd0246049c15c848307c214c4040409d80a6007c286819f270212e4058806e812f0004029801f012e031c618850d271e067c04e88b8818f022c01b800100d6025c634805301fa019c43b8841104a13e401b805301fa00cc05b81cf026605fc24540978332014a045c06b006e00040298d8b1b6a2ea463e805b01fa00cc2ec938f0102019c623817f003613e4922406b806e0004029801f00d64cd46ae8d5118c6016c045938f115a30ac42188771acd01ae029801f26322e4a01bc001003e0c840bc8037019235446988d0d018e07840358b93011622b404b83e51106367c968406b803e0c840648d31018e0784686815d00d206141f289c7234246fc4c3403780d600dc2e58179003e0c84000815d01ce30c469b8d13030a13e40f0859881cf01ac034817900a6039c76e9099280e0fc414b80d504da1812073c06b00d205e400f82970c1a0fe40328b4b04f100de035817900a6007c19080011b1636d46a18d2502ba311c0c284f903c2119c0998dcf103a087c01b889b04e501ae000805300d6362c6da8199175101ae0298001003e01ac0738b9917462e0c306806507f22cac700851f173e11445d682d5061e0c1a073c06b012e09f40008053193e32ac65b84cb08a23292035c17904be01ac14b809780a600f400f85eb012e000402580e70b7a060c07a80fd00ea35fc42784228307014c01e800481cf014c025801f0bd600f4002800100a6007c00680fd00ea197c0c18d7e812f18fca078e2280d7097c0bc801f00a60c8401e80e7012e0c3c14b806b08a2316c0d8406b84be00040298d8f1b6e34a46a38d0300d6016c07e83e5035506c612f800100a635e46cc8d19055e33e4035805b01fa06ae19a8081261e289a073c00100a6039c66c8ccf19ca2e24265845119a9039e000805301ce363c5d68db7033303f403380c281cf17e407388f118f505e618d801e81ff13cc8f289228193007c029803d0bd1031e00f85eb00a6057490b8c2a818703f402480330185022e6ae805301fa0124019808b018742dc960805f0d8a0aaa054c2470482217204ac11f007601cc42e81e503d6531c98481790445012602d89508063007c49188911176031c1828c1a805f00bc5f98030805f4204017403186721e4417a402f97e6177488b802f0b85001603380b880030014044800100a600c46b180491b3a11446e2803704ca33746e0863921961032024c0530062000404a8c770112358c2ec81ab174a001407e80670066101400f859325ee119c6e285e307a218fc9c98037054607148cc91f70091025600080310112358c00280951b3a02a42338dc48153007c2f581bc812b00040188089089e358a018c0890062001404a8b93047e2294403889f115602a46b6819900a606c400f8501000a02240188095172608fc44f88ab00a61fe447888a5100e02a46b687cf1ace0e6404580c31a7e0bdc1e4917c8187007c002805319ee11cc0448031012a2e4c11f87f911e22294403889f115602a46b687cf1ace177406186030d4e18aa061c01f000a014c67b8473011200c404a8b93047e229440885010d8e0ac41ce89050a36047c3958c2b068a032468640a98112007c3638053006e332400586391932355c371863f2452)))) (q (q (ReplayFast.packedGroup 6 0x3c9c8ce40ad80ba0a143148283264243043538493009600ac30f800d0c221b5c0288a15012a171c325870f233a08a40dc81690e6a169424c40978a1a02b202ec02b0c520a0c9a7809700ba01944ff9321001a0aac02f85351d4a271c2c280b583a609ac7c940ad8c5202b2032c02b269e017431480650a1a27fc056c4d5064610ba032c02b0582025c31480ad0a9e02d410981cb0382072430f86250cea025c0c880c31ca210dc0a880652949030e2488519236d02d630f862500560b0404b86290a6e04fc29d8b230abe136445b40ad80560b0402e809703364d3c31482830c3e02b429b84d7027e038413c853b020a032c50a40ad80560b0404b80ad222a25fa056c1e70aa102a62bf89c680bb025c006819103360f6417980b500ba051a04bc6290506025c4c48a6917720d7c48789cf06124fa45144097a69e04b43148283050a097c015800d015226244a78a69045e278c1cd8a2904d609c417b890f012e2852054c629050600ac01d812d04be00344c4894f14d230cc117839b0a8a150451482c104e205ec88083a325be02a41ec409b851a030c4e7802b0c3e026c2868285266a00343a886d70c2200140fd8ea50452271c0258a150456342c69f89a313fe06e435380510b8e1c3c39a84990a6a0b04882843f015a0ad4650400580660012063c02b0c3e17744ff8a1500961a9c1d291c8818700ac04d850d0a020a3499a800d0ea2031c06191330a6a3a941739335051a026c015800d0a02143406380c3050a14d4160878106160d3c108942681871d44142828d01861a3c2a1830b23b1030e04d87090bba1d44006809b0a02143406380c30c3e0a3406980d7243a0b9a06bc00d0bba0a3404d861f0ea2140428680c701a6030c4e380f90b0229aa069c50d0a02003403e8077034a0654990809526ba088c37b830b024a476c0958f8b0d0642d407140c78066019c47788e30626006c1859188818700ac14693351d49026e3a8809b0fde030c025862e818700ac04d828d018e1b0c8da80d30185031e30f87510bba1bd424d409b8136035c073409b85160a143a8854528ca4c8403b807d0a7605c4146861f001a177441888c3133e035c6688cc70ca20694063935d01360b2c09240e78c3e1d442ee87e309360bec3638ddb19a1035e14287510a8a4c8429d828d0d1e1ec43e0862f04c6030a069c7510d4649c4185828d050a13448ec852f0bfd033e6688abd054e096c96c40c995124cb42a040c780ce504a061cb0f0fc600ac217800d0ea217742d883cd0f3202ec75240b9807e271a05bc2f12401028671c81e11bf5024e1a0834b051d01be799846d1ce500060008204807f00fc384806e80ff13e4774406f807e1bf421c83cd0aa100fe01f80a100de0f34198406fa3560f3405080b900fe02dc037928303f600f408680930fc64eac21940b9814201fc01f806f22ee46ac2f38dc30096181c32c866d237a3f1a05bd273078a4b140fd40b180b60a5a050c0b100de01fc05040b1807e01bc0fc87e30162012c16286a9023a02cc18f8197055502ce1488b6f053102c60159114813b063c1814095847607d46028213034d01fe1e691ab250601fc12e82d50386428c13782cf22a61e7c3f18bc480ff00fc1e6928324b24a6c2a8806f06620ca488f814102a647b416882cf199a1e7c137826d06da1f8ca5885bb0f0218d201fc3cd007e02540fd403f8006025403783cd06c601fc04a83cd021a0d8c03780b1007e027404991ca81630d8c1bc83cd00060dec04a806f22ee07e48d593b1250602942a284070a221dbc86a8de3258a1b8c1a182d0813b00fc26090fd2721025e2ce94c4812b07e40ab8abc81270f5410b939080ff1f8c9d5818a80df02541e68093265e01fc11e9193298e01bc07b80b1016601cc0fc80971a5a00343d1810d24b2085c3c38698812f472c3848c8724b205dc8454095879a024c03f823d232601bc07e81f9012a0634384873c812b000c3f086fd06ce062a049c07f079a01bc0f2854b047a03dc21d815700e61a82048c37b277501fe0488cb500de07e403f4091847a01d41e6949680f305d403c406f847a01bc08483cd214501be03780d501664c24048934b05e2102a048d177001a0342037c23d021602c4940806f143d022e2f182028113047429d40538abe08448e2809100fa4a3a026c933009a014c4af9177138e15ec2b5895312ae1db43c240538af216042b48953138e255c0e08426809b1c541af81630fae08cc4a6808900a620ac43989190462062472c833d126a18dc02680210d7213ec2e486e910262442029c94d0112257c2b389570eda0ccc396823311122374143925f00960eac249805329961f8c32c865b05621e7c357849d0d8617fa044c0890ad2255a044c35f0af2254c04480010e2a0d7c0b183d70fae08cc3af877912960ebc6c3888f1ca620344b0870b1112221c41588e903121a1c36e40898b02271c0e0855f182e12fc4aa842d26021e3451888cc80a7167c4ad8dc32136076447640499d9e1a34768403780a6012401b87510ce1014e3aa803680931a7401b85e308e618f4a444037990e003402486a3006e01b40f140498c52012c09c40378fd200f400682d50006105c3ae80bb275e1c7c9a880b912ea49e404982970a6208e200fc4550c9e002430086a7003e28542ef934f18be1e6485f9343001e) (q (ReplayFast.packedGroup 6 0x38247c48461004206143c48f8109521a9c7ad857702ca171c28d834b0bfd021600680190c52012c004806d082e0014312802b0c3e230c03784e9010a16b42e986551c1a38247b28f8308c200840c281131f021a9c02883a50b8e04d440e8821117621fc87984c70a8e15cc2b385131652456c09485ff05823dc40b785f3141502160368417010a00c47b240858c3e18a402580850d4e01443168625118600240368417000a1a140188e0d1f0600840c28113026a207441088bb11fa195c3c785711ee20a741858f5a810b1184036841700623e02037c6250c52230c036800500560e64317899f236a1fbc06480ce806300241108841104a00b431286291186012c03680050c3e1a14230803120ce392480b86a70732061402884e90266019631680c2806300241108839117600b4025806d0056187c34284ef022600c433986a700a218b406185488063044c277812d00da00140188549014215cc185829d1c4d018e0068019807e02ea004c00900da105c015800d1dc63e1c68b846d00c63a02004c06d082e0014312802b0c3e01943f7800900ba0a9c18e9115191e00647269075009645bc41f8903062a4114905906d0a06008e08f808280330a9c011846d00323afa030c7890f1e411a011c03b062a323c00686850096388c44a8e450046095441f890300c218b431885c320ca0ec40ce40618f1e07da004c02b00da019416087ef000a18943428dfb1e661ad401185d300de0d2400482551e4e453479488391df618b42e08845001607dc778877d0f1201840ee804680cb01b40158065012e3ccc036800500ca025c6fd802300560d24314804b082e189430f868508c23cb435382ab01ee170c0288577065e021207bc62d086e3e640fb409780da105c314800d00ba5194619854480cb001403689db082e18a40158a1513fe01bc155800900ca519404b846f0a864454647851304aa20e453587f916c210642fd8faf0f123ec2073c2c1102d02ae19683c1086501de016807681070e74215845d21fe146c2ab406da69e0014015800d071e42fc909917326861e642749115010601b405540b7801a02ae4af857d0b1215c44ac89c702d6255a041d093010637b46f48def226a377a041c0ab08da398a036c06d0d3e1a9c8b984e924264d3c002838f21261e64312802b0c3e020c11280b701d239aa05bc0e90bae095441f89030d0a39e43c481f70b2e18b40738e6c810701b4015879922e613a4909934f000a0e3c849934307e618a434280b71d1603a476c8ed5003e174c0188ec30442020c885883905062114747800b1d222b3c9858cec816f026c05b81130d6e03a474487890b9e143c49585730992243205bc0e91d09026e03b80e9121220fc4818ed300fb1e2449585b303ed01de4848841104a20e445d85af09ea15d487c406da6861e640158fe9001a445403b809b00d901de909917326861e6485f800f002201dc0159115000a01f404dc7ef0d6901f6015800d12de01f46d491590d2501f65718d1080ef00ac7f491b5001a445400286250c52187c33a82c121ca1fc4036807718222cb4599407792fe4a9c21b82c90b86084c36a848f266e14ac054930b10e23ab417f84890c46278a036c9731822250c2bf858912ed0016015806d236a0a141468629001a001434781d106aa150c10c80b6800b0034002828d00fa026c145833100ee18a4146807d139e00ac173806d269e3e7a03ec00d00ee00ac03691b5050a0a34314807d2702075402a8e0f0a8602de899912080fb01dc036809b050a0a3414586290056187c8da800d00961ad43f887ef0a863e5416692b121be059c15d4077a64e01b41468195034a4c8403e802b0c5200340c082631f3d01b6006800500da067c03b807d01ee0b2c05b40f78c3e00ac31286a70d3e01b403e807701360a2c0cf946f051a0a1419780ff06620e4c29880f7021e4c9c0bf85c3264218a407c85ff039e171c09840ff832a069403b807d001a07440eb817305d61ee4225801b045606da07cc61f0c4a170c31489fb0bfe126c1e740b78d3e1a9c036809b0516067ca37832f051a0cc4990807700fa0a1431286290056187c00686110d1e0e4c2988229016e03de19785c3003610cc14f8d3481eb01542f9406d850a0a3407b868f001a4c9c314802b00da03d4487921d139e0f2453589c71d4a160407c40f5801a01b4142828d01ee1a3c31482e701e903de0069327051a18a40158543226601b48ea40f580560a349938ea481cf0cbc2e140e3921e1ac2070c00d000901861c786250c5200ac30f800d050a0a0c8b580e1236a1ad43f887ef0a8a150c4b780e322aa0e8c15d806104363c9c36440e39bc6456c08a869081c318a4153838f0c4a00ac30f86a70197012c00682ab226616947ca80cb202609ac1368c1d1e4e17bc220915b04361704109821907be146c1b240cba2660bb47ca40c38b1207da049c0c30d4e18a402582830056187c50a809300a2171c06580d7801a09ac394854322663e52065c0cb0555034e4c48a69145238c453240938056285406186a70c52012c02e827f0c4a0a0c142861f065a0cbc2e185c715fe024c065d13305ce3a92061c0ad00ba0a14314862505061a9c025827f0056187c50a91150186395c15840c3812a285499090c10096003406181690b4a032c5ca83bc8197074c977853a8187) (ReplayFast.packedGroup 6 0x145e282cd058d00667648f0b1e2a00ac7888521003100ae7648f0b005a0384015402d9d923c2c1bb802b88d239ba00cc45f088e39bc1218f0e802f01a4344400b86b2487400582e7000a06cc1ac921d05ed002e0058359000a16ec2e085bf27ad002e005802b007e3272005c005005600341ac8cdf0d3a0a243a1871f005a1fa401f80310bce430c31f80170a660aac06f829716d2002c00c4017800a00ac006835919be1a7414487e9005a1c7c3a180310bce317c38e803700a60a5c0288017037609e40a58d6a80a700347b5805189c60cea018c29906623dac055402d82ae0d64002802b0fd24874006802d0a2a46549d7918f0e361c7c38c86450166179c9ea80310c7e2df40e983b50ada0b4a018d11f1ad500b61ac8005064a00341488561053100ae00283592909009630185db277d008e047922680430014149401f8236015c07a401980aa1242005c005001a02c411c4009809a2522003c2b116461852002c6290056187c002806d000e00240058019054e097c4ff87ab142a012c35380ad0126014416085c701ae034a00cc00b001201b4015801913fe01841cc401980120c14005800700da105c312802b0c3e031c00c831706e642844e6842907090066274800d007e119c3a98b311d11002e003801900160a0c03684170056382404c8d3f06e60bda005c01f0056002c036841700423ba47b680051c220614003807f094218a402582a70012189430f800d08b638247cb86a71656014c7c68f9b26e2044c270401f800e006623386290016012c00486250056187c0068019003e3d1446187e300a5007e035800680170024036800500ba0e52004c00700da105c015801f00160024233845b1c123e341708f96801310140058629005600140368417000e007c0258c8f0c4a187c233845b08d238247d08f971c223a2427b86a7004a025c1fb80090059002e015800500da105c003801f191e1fbc160802308ce11a47048fa11c223a2479384f7004a3d641fb889111322114408800b26e23d4c0bf8030804700ac03682c10fde001c20b86250c3e119c7048f8d0046107a018c6290d6a01b420b80050c4a00ac30f8283019500b62e188990b8e204488d8afe8047147c8d480150bdd007e00f802188ce001a00fc007003e13dc3a9401f803200ac0368417000e1894314861f008e012c02e94650ea613a42758545211a1fbc01140199b1a001a004c5770a8a190c29d400780320024002806d000e0ffc09684170c4a00ac30f8685003e4454647918708da02dc7408ebf044213ec04d8789107e09644818086803f187c025806d000e00ac4ff86a700a218b400c8009000a0ffc20b868508da3a042e981f70efa1e3c01883171d5100660038009025a01b4002802b1c9a3af407481df017202da003c00900da105c015800d000e3e1c00c8c8f20ea088427d8841104a093400480070056003400c911500da105c647907509f63e1c03b906d044220e44228841104a007c0028e4d0c5205fc01086a70fde41ac6f180f112e50086015806d000a39340c2901b05063ebc0bf9075082e3e1c314804b025a189430f85770b86008457f82b10b8e192483181db1f9d0086015806d000a3934314861f0a4e039c82c800b04d23f3c19982ee803f00ac03680051c9a105c7c386290096189430f801f02fe06142a085452036146c28c851d0fde0a0c82c83db05623ebc00585c30c923f3a00fd3410266043c25787ef01050066015806d000a001c72684171f0e012c004800d003e406c0c28021003201ba010c4e90a021f0c089906c803f0024015806d082e001c7c3802d009601f418284e90a023fb44f2906d263620e442088bb104a0a742b98136800f012c010800700fa140430f8007003e0024016804b004201f427485d304422104412806d0c4a1a1404286f7026e01942e14085860a279203ec06f00c30c5c217401f800e00841418629009601b420b80050056187c3428e0d1c123d3c23080991a7e3e04353801f00a23df43258f550016212443183e32499014e4618501007e30d4041400780420a0c314804b001204b40368417000a1894015861f222a323c00394151c1a38247c48f4f08c21e247c086a7003e3df402985771635014e34285c3239218b47aa8657220e002a003c06d0042012c004812d0c4a187c00384e90e62014c3f78abc80a713a400693ab0105001e0108053005601b420b8c8f00121e2403085890a92044417f800680a70024015806d082e323c110883f120600b401082830d0a07dc2d986310c661ba48328d0b1fa10086004812d00da105c0158685010a323c0108f65203a25743c4802d044207dc41f85b3100500860068085000a01b41538009082e18a401080e300a6505405a4053810a0024096802d00a6160c0368731082e189430f868503ee18b40b2832c80a70024342800500da02140158417191e088441f890300fa061442088250042445409686250c3e02845e884b50266044c07881cf20ce41bc442878912f616944dc8b2300a501f6016807c804300ac0368417010a323c00282a70096002409686250c3e1a142748511004200b4110883f1206028403ec07d1c9d0286110883f12062104412802d025a061435981330b12021e0fb85b30c5a1ba40b28086804301b4096851109d200ac20b8c8f000a1894314861f1c1a))) (q (ReplayFast.packedGroup 6 0x31e497088df144e199c1d983af01e6271c51280a7116500ce3d794ad130a22cc019909e803f0064024804d00060084034836306e6007c029d2e11b0e289a026c363146601844c9404986e600f600c803d06f6343a01ec0650032490c1ac837906c6000c11b801b0052013401e83ab10b2295c2538e1f11da30ec46e825f00d2246414986110c6d00f600c80550492097c958909a8053014c4a4401b9ad2265200cc04b246e2db412f80190c3201cc0258b6d00520a040c686d70032006c01f89c700da0034732898914d2019438481af14bd00a600c801b007e271c036804b16da097c91b802300e637ac173898914d21e6c0b192f1075621d48e5882d0536297a00cc04b004648dc00d8019260601cc19b804929420eac0354019803600fc0258b6d04de09b491380d5246e008c039824b0a6600a44c48a5f00f61a5c00c4029807e2db41379227007a00a40c6403da44e092c71783f1183a00b414c40298bfa1be200dc1fd009648dc5b6825f00361864014801b00962db4136825f244e48dc039824b229e38bc535879b08220eac58b8497096100a600d80a3009648dc2388b6d04da097c91380d5004601cc006801d00f60a045338a4b14d61e6c30c8e5d07560ebc58b824b01fa28f43fd82a500dd006e05180670a66019c0258b6d04de489c014801b090a063200dc02900962db4136922700ee38bc60e807f053200f403e80d500360cac93c822311ce156c03c407d80ee012c0148e2f244e01fc03e4077847a0124981804b246e01cc03b402d805a4afc150407f8eae00b43a3919080fb0fc414c4077866e2c5ca504049801a0d5a014d30300da012c5b692370046003415b827d050201fc03e80fb06ae00740b180e500ee02bc72e804906b600a45c282da80fb01fc039804b16da0a0403d801d04fa019c0368163260609b491380d5246e008c00693b301d614fc03b807d1cb901fe039804b16da0a0403d827d00d2019c0368163260609b406a9237001a124c080807700fa292c3ee94ce80fb187403481630fb6061c096870306620cb4294935d024216aa03bc069001a2a4452b839702c1019e981804b16da09bc136922701aa48dc039806706f601dc11e8153075252c420092790d5a0aa40a481090a5a01a43788493232a1f3419b94ce80ef0354033837b2606012c5b6826d244e48dc0118073138e0e34037824b00ee01f400e8101066e397203ec06700e61024025930301aa489c5b6826d00ce01cc1c6806f040e0dec137802300fa004c03f8299063e4c949b690f680ff0dec259827f160200b41e7407d80e60e341bd804b02b6265c02182990c4e001e0038a1480df046420090b10205019e52f930300962db4137826d244e48dc0118073003201bc4e3812f066e019a03bc00d18fe2a42037c04b16da09b406a9237004608f465a94c70656297c9818073001a0cdc9298ca70e621d544d84019a60601cc006827d003a01ec1408a67066e005c72e812f020203f400c89c70ff60e4416f406d809648dc514406b8dfa1074048406786f6005a032c7d90faa295a030c3730096000c0028021057a1fbc3f1849921be082c10c8061089207ca030ca5520a2216202ec04b001a001415e87ef14ca00341bc800306b201344c4805593ba0922029ca2705b228d2028c0052461013e09681df0c11011e1bd83630e5500e637d816c805f00bc59286ed140100de4e381df002d001e3ab8747000d00ce01992a88063176c510402d8eee0a82015c5cd0559007e2be89928033007c99a8018803f1b5c00f8ec90032005c62f928b09fe00b4015817f231a39f42368f6c805b3a842369030805700e49938c5f052201640408101251613fc274801f00320a4402c9333002e271c87d80772271007e00b802d01fa007c9fa9213091605fc92984e9242e171401c8ec900ce065429a92c100360aac2f9810f08f64d047b384551ed9006600c8e37005600b69fa83308057006471b8ec920724fd401c845520524c9c94593290b72442c8a6914301fa122c04c92f7003e0fa423d83ef216e08ec09092ac8033006462f8f6e8033006481b92131d4e00ac22b90288057484c753846d20721a8c1ee4019802e00648108c91048a239441c868501ca1fe40be4019962640a400c8c8708aa40e200cc4571d4d005e00b8c5f008d005e0158e6f005a00ac73780311dbe00ac73780171e2a352c41c87f92276004422b80191e1d005e0158e6f002e3c4401b8f170d46011c22b83dd1e1d011e015802d1cdd00de015846d1cdd00c62368f16803300646fb80171e222c4c5d58aef1e1900b62348f0a805700ac78580171e2200b42278f0f043e4e4c31f8f0d08de00c45ee8f14806300646fb80171e223ae4171869b0d0a03940a1402d80563c2c2338f168057005c78892131e2a494c98c8c87008e13fc015401788b63c2c01685e5002d00b62308f16802f005c737845b242e3c2a00bc0171bee0064016401788b63c2c00b8c5f1dbd005e22d8f0b002e175c0774017802e3c5422d8f0b01da11347868f0f090200b62328f16802f116c7858611002d00ae36b86111e2e00ac6fb932901fa4fd42dc806725821154787914d08f642a4298848a80573c4c023802b1e1a2c4c016402b8bee013c01587f9041e23cc77b846f1e4e00b622a8f0e805723c43e74019809600642ed801d050a) (q (ReplayFast.packedGroup 6 0x3a946c8863f006219840058ea50062364432682a70d3a1a94595800d05ee243c89180a914c9003631f826f226e26942e1919901b60ec42ad400b9d4a364431f864d0016023c00e807500f63adc2da800f095a466417b8073001a37ac878940f2102179c2a18fc90521003e005864d1d4a364431f807500f63adc2da8101055644cc35f808f00e60bdc01192990f76281428e928e80173a946c8800f001604ec326400b8c9a12ac75286a50d461a146c8863f08ee11e411584430016004c2f3827d0c1e08544d091130111004e2348e7d1d360be4751400b9d4a19346c884ab0d461a1423b9011203217dc752800b002e3a640138d910c7e08ac22180150026025401f808b03fe199428885e71bc63d94396802a802b002c01b400f84562eaa001c20d0006006c1b9800e8007000c00a85db0399005600185e3031a023c00f4003800600b4017866300520c141be86130cc24e741a88bc50fca3d7c0128023049601cc15881f906c609d4291851b245a005400f8d2709fa0a4a016c0a5005245ec33187e5178a00b2017c66300521f9452240298cc62f143f2802912424aac016c5a70416133a014c6630fca19842318317273a085c1b980a5031a3b241408315008e149c28d873109b50096002802e804302ec9a8805f12a100566b0858c8027029c027400b833e002c00981ed2575004e0cf8013006a0112009c50300160c24191831f0052004c9c08059052200142ed80710e8e18843c983010daa0232009c00b063e00a49c0805905220014292400b8016012c010400b833e4aec00a8325051609740cf800b002600a402d88b9280a198c01c8325051609745b793cf0fca009200acb6f0026002c05f8029006a067c14893811ed601142ed83a100e2143492c832902aa383c8f687250a85004e0cf85610052273c002819f00260a42005c19f2576055c01f802900b2002c1928291000a194a005c157007e00a40cf800b0a8a2b4494686628017050402b8015005200fc56b819f04820c640e081e50cc6090400586691b2100a614681cc8043067c0109380804b1ec40cf85450a063ed49c040218f024ed4961401f85020dcc64d82f68033006417b401b86e6023c0684011800a0474a1e4007800e0044003800516de0a42003c663003600fc6e18007009600844588c35028a4dd4135826f2332133c00f843d0806009485d81cc804b2c0437e84948043370c02580070c82198410b8b3d0e0e06cc0e68031276a0db200fcdc30096001c09e8379214a22c4959864104da529404f809c8037370c02580070bce006c09e8bc51161006e2f38bc50027012c00183250082004c00d8dc31162051408f937b26da07c200dc01b0026053c02585e7061a000c1928041278e007c332863d05ee0b3c8cc88b103e6084c0a2811f070a158c20184f104c2402200fc11d0806364200dc04b0bce0c94020863f0036199431f803f023a1f8c92c837121b5006e31f804b1b86133c9ba865f233222c410980d904de454c222811f0abd004e02585e7061a000c19280130c7e006c6e193750cbe4a6413784df05cd006e31f804b0bce0014a0b82e71e92181c3324013829e179c1868003064a010400d800b000a004c32c90d1070a007c0d9915f114606e48828f8f0e65007e005814f076a3e3c62f8ea9089e3aaa00dc14f0096000c19280410036370c2679375253222c40f9821304fe00a41738145023e271c1ad93af149e158c2b78a5280271c9ca0b82e68023001414c400782b2001a007c03d1b85001e00381a100260d6400f8011001e04b41b194b106f6271c0108611000a343c00d802900ca346c87382268043001c00780112962004c0258041006a0a4c12f8021057a1f8c3f7949a8043001c1bd83630026007c6878029003e0044007812d294a52c400d82290735004e0038035063a0632003c03500820a6402580430076004c00880070042041c69386810b46033450a839d284d008601a804105320a3c3018005003e012c021803b0022370c0108627005a0a848cc86db221e2852010c03500820a64002801f051e370c135802904be18446878065124e053400d4007806a010414c8005003e001c6e1828f008600ec0088021029a1512010c005009600b415091990db612ec4ff4007806a010414c828f0c06012c021803b0022003c0398767003209e42a28ad106a6189c3ab8025000d007e00f80732642491c92b87e70cc612f4021803b13fd007e020803506e60a6414780050c06007c0109117003e00841b99133008600ec2a185450a0634e44ff8a1508ee0e8a010d14b06d5007e01a804106e60a641478603009600440078279003e4be4105802d059d007e1b99133001e004414a400994d20124002868506b2006415b804b06e60d8c00182bd046e1f3400483ab0042007c4c9890b130d0086519890b144d007e42c891d14aa0b740298e3119a6217a004ca6506c6012400490df04be007c7188a28803f097c024836300ba260a004c0490096001400c82bd0fc61ebc1b983630042013400f80088043084c12f82c3074e52d401080331466290c52a40339c62289c51283af1b0d00865b88a94803f0124025800500320af43f1800306c60084034804d003e28e49708998803f0064024804d0006008403480dd0432082c060804b000a0af43f187af06e608dc1b1801f0066) (ReplayFast.packedGroup 3 0x2003400c40018002003479b4001801a0bdc002800100060de41bd86ab00a2124c0044001800a003417b81b30cee0004008943d038e018c13192330015000600682f70cee001472586cb149629ac64e87d3001e090400083ab075e28f40df93250532001c01092ca8003001400682f7036628a402f898902c60cdc120894f220629740628a4b046a19dc36583d307ce22244458873000206b426980131722097c3cd93050a5a2982009c0050d0a0f04992900d200e001c7b182450179003e5358589138d00361b99133204a0f2c349400b8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39935 : (runProg 6 (evenMask 217) (s39935,get4 s39935 0) p39935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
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
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h46 h84 h86 h88 h90 h100 h102 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s39935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,Z7631,(R u1 Z3 1)⟩,⟨(R u15 Z730 15),Z5177,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6098,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2623 113),Z6741,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3602,Z7800,(R Z189 u100 100)⟩,⟨(R u84 Z1004 84),(R (R Z5401 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2015,Z6226,Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6907,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z397,Z3816,Z397,Z397⟩,⟨(R u90 Z1316 90),Z5749,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2165 108),Z6442,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3006 90),Z7097,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z567,(R (R Z4937 u22 22) u86 86),Z567,Z567⟩,⟨(R u84 Z1438 84),Z5966,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2364 46),Z6576,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u46 Z3183 46),Z7250,(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,Z7659,(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R (R Z5325 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6123,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u84 Z2682 84),Z6791,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3647,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5441,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u38 Z2044 38),Z6260,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2896,Z6976,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1332 90),(R (R Z5776 u36 36) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2224 108),Z6470,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3056 127),Z7121,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4984,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1494,Z6000,Z1494,Z1494⟩,⟨(R Z2479 u44 44),Z6619,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3227 u110 110),Z7292,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7691,(R u65 Z69 65)⟩,⟨(R u79 Z788 79),(R (R Z5358 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6147,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2733 113),Z6838,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3703,Z300,Z300⟩,⟨Z1155,Z5604,Z1155,Z1155⟩,⟨Z2086,Z6298,Z2086,Z2086⟩,⟨(R u49 Z2932 49),Z7006,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4758 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1371,Z5843,Z1371,Z1371⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6522,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3099,Z7156,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5075 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),Z6039,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),Z6663,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z7421,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,Z7745,(R u65 Z128 65)⟩,⟨Z935,(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),Z935,Z935⟩,⟨(R u46 (R u38 Z1938 38) 46),Z6194,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6867,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z5667 u36 36) u100 100),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R Z2131 u97 97),Z6339,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2986,Z7042,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z517 15),Z4831,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1413,Z5890,Z1413,Z1413⟩,⟨(R Z2345 u110 110),Z6546,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3126 63),Z7226,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u46 Z690 46),Z5120,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6068,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),Z6716,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3291 127),Z7578,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z7635,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z5188,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,Z6103,Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6748,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,Z7830,(R u1 Z200 1)⟩,⟨(R u84 Z1011 84),(R (R Z5406 u22 22) u86 86),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2024,Z6231,Z2024,Z2024⟩,⟨(R u24 Z2866 24),Z6915,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z403 u88 88),Z3830,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1320 90),(R (R Z5762 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2176 108),Z6450,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u90 Z3010 90),Z7107,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1454,Z5971,Z1454,Z1454⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6590,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u46 Z3194 46),Z7256,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,Z7666,(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u84 Z2691 84),Z6815,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u38 Z251 38),Z3663,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1065,Z5462,Z1065,Z1065⟩,⟨(R Z2055 u36 36),Z6266,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2907 u88 88),Z6982,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1336 90),(R (R Z5780 u36 36) u100 100),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u108 Z2271 108),Z6487,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3063 127),Z7128,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z611 108),Z5005,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1499,Z6019,Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6624,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z7343,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z7698,Z88⟩,⟨(R u79 Z792 79),(R (R Z5362 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6162,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u113 Z2744 113),Z6842,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3719,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1174,(R (R Z5613 u36 36) u100 100),Z1174,Z1174⟩,⟨(R Z2108 u33 33),Z6311,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2947 113),Z7013,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4786 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1381,Z5853,Z1381,Z1381⟩,⟨(R u46 Z2300 46),Z6528,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u108 Z3107 108),Z7170,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5080 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1539 90),Z6050,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),Z7432,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z141,Z3557,Z7751,Z141⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6199,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z2806,Z6883,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z365 24),Z3767,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5707,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2136,Z6347,Z2136,Z2136⟩,⟨(R Z2990 u26 26),Z7051,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4861 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1425 84),Z5915,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2351 46),Z6560,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3151 127),Z7231,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,(R (R Z5138 u36 36) u100 100),Z705,Z705⟩,⟨(R Z1653 u88 88),Z6074,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2575 113),Z6725,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),Z7591,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7643,(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R (R Z5316 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6108,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2647,Z6762,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3632,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R Z5412 u22 22) u86 86),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2029,Z6246,Z2029,Z2029⟩,⟨(R u24 Z2875 24),Z6945,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R (R Z5768 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2187 u110 110),Z6458,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3023 63),Z7111,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4947 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1478,Z5990,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6596,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z7270,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7676,(R u1 Z45 1)⟩,⟨(R u15 Z764 15),(R (R Z5347 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1880 38),Z6135,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2706 49),Z6821,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3684,Z275,Z275⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5472 u36 36) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2076,Z6282,Z2076,Z2076⟩,⟨(R Z2911 u88 88),Z6990,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z480 u26 26),Z3886,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1340 90),(R (R Z5784 u36 36) u100 100),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u108 Z2278 108),Z6495,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3082,Z7134,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5015 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z6026,Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6630,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z7361,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3517,Z7716,(R u1 Z102 1)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z5367 u22 22) u86 86),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1930 38),Z6168,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2756 38),Z6848,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3742,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),Z5637,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2113,Z6316,Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z7020,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4791 u22 22) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1389,Z5865,Z1389,Z1389⟩,⟨Z2321,Z6535,Z2321,Z2321⟩,⟨(R u108 Z3111 108),Z7185,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z676,(R (R Z5084 u22 22) u86 86),Z676,Z676⟩,⟨Z1553,Z6056,Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z6704,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z7452,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3572,Z7766,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z951 84),(R (R Z5392 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1998,Z6206,Z1998,Z1998⟩,⟨(R u127 Z2834 127),Z6890,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3793,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1267 90),(R (R Z5713 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2144,Z6412,Z2144,Z2144⟩,⟨(R u90 Z2995 90),Z7058,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4865 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1430,Z5954,Z1430,Z1430⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6566,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u127 Z3162 127),Z7238,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z714,(R (R Z5150 u36 36) u100 100),Z714,Z714⟩,⟨(R Z1657 u88 88),Z6079,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2594,Z6731,Z2594,Z2594⟩,⟨(R u127 Z3299 127),Z7604,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z7649,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R (R Z5321 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z6118,Z1809,Z1809⟩,⟨(R (R Z2670 u20 20) u36 36),Z6778,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R (R Z5416 u22 22) u86 86),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u38 Z2034 38),Z6255,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2880,Z6972,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1328 90),(R (R Z5772 u36 36) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2217 108),Z6463,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3045 127),Z7117,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z602,(R (R Z4951 u22 22) u86 86),Z602,Z602⟩,⟨Z1490,Z5995,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6603,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,Z7277,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7687,(R u65 Z65 65)⟩,⟨(R u15 Z768 15),(R (R Z5351 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z6140,Z1912,Z1912⟩,⟨(R u49 Z2719 49),Z6829,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3696,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),Z5597,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2080 u102 102),Z6288,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u49 Z2921 49),Z6994,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4741 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1356,Z5823,Z1356,Z1356⟩,⟨(R u108 Z2287 108),Z6500,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3094 u44 44),Z7144,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z643,Z5041,Z643,Z643⟩,⟨(R (R Z1525 u22 22) u26 26),Z6032,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),Z6648,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z7380,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z7739,(R u65 Z117 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5371 u22 22) u86 86),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1934 38),Z6182,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2781,Z6860,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3756,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1202 24),Z5656,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2121,Z6323,Z2121,Z2121⟩,⟨Z2966,Z7036,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4795 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1394,Z5870,Z1394,Z1394⟩,⟨Z2341,Z6540,Z2341,Z2341⟩,⟨(R u108 Z3116 108),Z7200,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z683,Z5090,Z683,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6063,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6711,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3271 63),Z7471,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z178,Z3589,Z7774,Z178⟩,⟨(R Z969 u81 81),(R (R Z5397 u22 22) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2006,Z6221,Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z6899,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,⟨Z1274,Z5736,Z1274,Z1274⟩,⟨(R u46 Z2154 46),Z6419,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3002,Z7071,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4905 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5959,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u46 Z2360 46),Z6571,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3166 127),Z7246,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5154 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1758,Z6092,Z1758,Z1758⟩,⟨(R u49 Z2598 49),Z6737,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z7617,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z7632,(R u1 Z4 1)⟩,⟨(R u15 Z737 15),Z5178,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6099,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2624 113),Z6745,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z194,Z3604,Z7801,Z194⟩,⟨(R u84 Z1005 84),(R (R Z5402 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2016,Z6227,Z2016,Z2016⟩,⟨Z2855,Z6909,Z2855,Z2855⟩⟩,⟨⟨(R Z400 u88 88),Z3823,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1317 90),Z5751,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2166 108),Z6443,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3007 90),Z7101,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z576,(R (R Z4939 u22 22) u86 86),Z576,Z576⟩,⟨(R u84 Z1440 84),Z5967,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6578,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨Z3184,Z7251,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7660,(R u1 Z38 1)⟩,⟨(R u79 Z757 79),(R (R Z5326 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6124,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2684,Z6792,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5443,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u38 Z2045 38),Z6262,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2897,Z6979,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),(R (R Z5777 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2225 108),Z6482,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3057 127),Z7125,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z608,Z4986,Z608,Z608⟩,⟨Z1495,Z6003,Z1495,Z1495⟩,⟨(R u108 Z2497 108),Z6620,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R Z3228 u110 110),Z7305,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7694,(R u65 Z70 65)⟩,⟨(R u79 Z789 79),(R (R Z5359 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6148,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),Z6839,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3704,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,Z5607,Z1167,Z1167⟩,⟨(R Z2104 u33 33),Z6302,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2940 113),Z7008,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z492,Z4764,Z492,Z492⟩,⟨Z1375,Z5846,Z1375,Z1375⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6523,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3100 108),Z7157,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5076 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),Z6040,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6666,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3258 127),Z7422,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,Z7746,(R u65 Z129 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6195,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6872,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨Z1235,Z5693,Z1235,Z1235⟩,⟨(R Z2133 u97 97),Z6342,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2987 u26 26),Z7043,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4849 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5891,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2347,Z6547,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z7227,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z5128 u36 36) u100 100),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1606,Z6070,Z1606,Z1606⟩,⟨(R u113 Z2572 113),Z6719,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),Z7586,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z7637,(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z5189,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z6104,Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z6751,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3618,Z7831,(R u1 Z201 1)⟩,⟨(R u84 Z1012 84),(R (R Z5407 u22 22) u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2025,Z6234,Z2025,Z2025⟩,⟨Z2871,Z6916,Z2871,Z2871⟩⟩,⟨⟨(R Z404 u88 88),Z3832,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1321 90),(R (R Z5763 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2177 108),Z6454,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u90 Z3011 90),Z7108,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4944 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1456,Z5978,Z1456,Z1456⟩,⟨(R u46 Z2371 46),Z6591,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨Z3195,Z7262,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,Z7670,(R u1 Z42 1)⟩,⟨(R u15 Z761 15),(R (R Z5344 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1873 38),Z6131,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2694 u100 100),Z6816,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u38 Z256 38),Z3665,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1069,Z5463,Z1069,Z1069⟩,⟨Z2064,Z6267,Z2064,Z2064⟩,⟨(R Z2908 u88 88),Z6984,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨(R u90 Z1337 90),(R (R Z5781 u36 36) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 Z2272 108),Z6488,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3068,Z7129,Z3068,Z3068⟩⟩,⟨⟨Z612,Z5007,Z612,Z612⟩,⟨Z1500,Z6022,Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6626,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),Z7346,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,Z7703,(R u1 Z89 1)⟩,⟨(R u79 Z793 79),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1927 38),Z6163,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2745 113),Z6845,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3722,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1176 u88 88),Z5629,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2109 u33 33),Z6312,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2952 113),Z7014,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z498,(R (R Z4787 u22 22) u86 86),Z498,Z498⟩,⟨Z1382,Z5855,Z1382,Z1382⟩,⟨Z2312,Z6530,Z2312,Z2312⟩,⟨Z3108,Z7171,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5081 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,Z6051,Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6671,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z7434,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3559,Z7752,(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u38 Z1943 38),Z6200,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2814 63),Z6884,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3771,Z366,Z366⟩,⟨(R u90 Z1262 90),(R (R Z5710 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u46 Z2141 46),Z6402,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z2991 u26 26),Z7052,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4862 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1427,Z5918,Z1427,Z1427⟩,⟨(R u46 Z2352 46),Z6562,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3152 127),Z7235,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,Z5141,Z708,Z708⟩,⟨(R Z1654 u88 88),Z6075,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2576 113),Z6728,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3296 127),Z7594,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z7644,(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6110,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2652,Z6763,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5413 u22 22) u86 86),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2030,Z6248,Z2030,Z2030⟩,⟨(R u24 Z2877 24),Z6961,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3849,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1325 90),(R (R Z5769 u36 36) u100 100),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2189,Z6459,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z7112,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z599,(R (R Z4948 u22 22) u86 86),Z599,Z599⟩,⟨Z1479,Z5991,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6598,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,Z7271,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7677,(R u65 Z62 65)⟩,⟨(R u15 Z765 15),(R (R Z5348 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1887,Z6136,Z1887,Z1887⟩,⟨(R u49 Z2707 49),Z6822,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3688,Z284,Z284⟩,⟨(R (R Z1074 u81 81) u86 86),Z5587,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6283,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2912,Z6991,Z2912,Z2912⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4735 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1341,(R (R Z5785 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u108 Z2280 108),Z6496,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3086,Z7135,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5016 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z6027,Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6631,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z7363,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,Z7730,(R u1 Z104 1)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R Z5368 u22 22) u86 86),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1931 38),Z6170,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),Z6854,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3745,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1190 24),Z5638,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2115,Z6318,Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z7025,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4792 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1390,Z5867,Z1390,Z1390⟩,⟨Z2338,Z6536,Z2338,Z2338⟩,⟨Z3112,Z7186,Z3112,Z3112⟩⟩,⟨⟨Z677,(R (R Z5085 u22 22) u86 86),Z677,Z677⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6058,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6706,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3268 63),Z7458,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z172,Z3575,Z7767,Z172⟩,⟨(R u84 Z952 84),(R (R Z5393 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2001,Z6207,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6891,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z375,Z3794,Z375,Z375⟩,⟨(R u90 Z1268 90),(R (R Z5714 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2145,Z6414,Z2145,Z2145⟩,⟨Z2997,Z7067,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z550 79),Z4894,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5955,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6567,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u127 Z3163 127),Z7240,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R (R Z5151 u36 36) u100 100),Z718,Z718⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6733,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3300 127),Z7610,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3397,Z7650,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z752 79),(R (R Z5322 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1810,Z6119,Z1810,Z1810⟩,⟨(R (R Z2671 u20 20) u36 36),Z6783,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z5417 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2038,Z6256,Z2038,Z2038⟩,⟨Z2886,Z6973,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1329 90),(R (R Z5773 u36 36) u100 100),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2218 108),Z6464,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3049 127),Z7118,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4953,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1491,Z5996,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6604,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u110 110),Z7281,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7688,(R u65 Z66 65)⟩,⟨(R u79 Z785 79),(R (R Z5352 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1913,Z6143,Z1913,Z1913⟩,⟨(R u113 Z2727 113),Z6831,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3697,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1133 24),(R (R Z5598 u36 36) u100 100),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2081 u100 100),Z6290,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2927 49),Z6998,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z486,Z4747,Z486,Z486⟩,⟨Z1364,Z5824,Z1364,Z1364⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6503,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3095 u44 44),Z7150,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z5042,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6034,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2527 113),Z6650,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z7381,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z7740,(R u65 Z118 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z5372 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6186,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z2790,Z6861,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z341 79),Z3758,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z5659,(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2122,Z6326,Z2122,Z2122⟩,⟨Z2968,Z7037,Z2968,Z2968⟩⟩,⟨⟨Z507,(R (R Z4796 u22 22) u86 86),Z507,Z507⟩,⟨Z1400,Z5871,Z1400,Z1400⟩,⟨(R Z2342 u110 110),Z6542,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u108 Z3117 108),Z7217,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u46 Z684 46),Z5091,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6064,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),Z6712,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3272 63),Z7472,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3591,Z7775,(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R (R Z5398 u22 22) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2007,Z6222,Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z6900,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,Z3811,Z390,Z390⟩,⟨Z1280,Z5737,Z1280,Z1280⟩,⟨(R u46 Z2155 46),Z6422,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3003,Z7072,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),Z4910,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5961,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u46 Z2361 46),Z6572,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3175,Z7247,Z3175,Z3175⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5156 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6094,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2610 49),Z6738,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,Z7620,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7633,(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z5183,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z6100,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6746,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,Z7816,(R u1 Z195 1)⟩,⟨(R u84 Z1006 84),(R (R Z5404 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2019,Z6228,Z2019,Z2019⟩,⟨Z2859,Z6911,Z2859,Z2859⟩⟩,⟨⟨Z401,Z3828,Z401,Z401⟩,⟨(R u90 Z1318 90),Z5752,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨Z3008,Z7104,Z3008,Z3008⟩⟩,⟨⟨Z579,(R (R Z4940 u22 22) u86 86),Z579,Z579⟩,⟨Z1447,Z5968,Z1447,Z1447⟩,⟨(R u46 (R u38 Z2366 38) 46),Z6579,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨Z3186,Z7254,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,Z7664,(R u1 Z39 1)⟩,⟨Z758,(R (R Z5340 u22 22) u86 86),Z758,Z758⟩,⟨(R (R Z1815 u97 97) u100 100),Z6126,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u84 Z2686 84),Z6807,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z244,Z3651,Z244,Z244⟩,⟨Z1063,Z5447,Z1063,Z1063⟩,⟨(R u38 Z2046 38),Z6263,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2899,Z6980,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1334 90),(R (R Z5778 u36 36) u100 100),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2241,Z6483,Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z7126,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4987,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1496,Z6007,Z1496,Z1496⟩,⟨(R u108 Z2498 108),Z6622,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R Z3229 u110 110),Z7331,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7695,(R u65 Z71 65)⟩,⟨(R u79 Z790 79),(R (R Z5360 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1923 u97 97),Z6158,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2739 113),Z6840,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3706,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1168,(R (R Z5610 u36 36) u100 100),Z1168,Z1168⟩,⟨(R Z2105 u33 33),Z6306,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2943 113),Z7009,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4767,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1376,Z5848,Z1376,Z1376⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6526,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3101,Z7161,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5077 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,Z6042,Z1536,Z1536⟩,⟨Z2541,Z6667,Z2541,Z2541⟩,⟨(R u127 Z3259 127),Z7427,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,Z7747,(R u65 Z130 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u38 Z1940 38),Z6196,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6881,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨(R (R Z1256 u17 17) u26 26),Z5701,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R Z2134 u97 97),Z6343,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2988 u26 26),Z7047,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4855,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1423 90),Z5903,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u46 Z2349 46),Z6558,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u63 Z3128 63),Z7228,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,Z5134,Z702,Z702⟩,⟨(R u24 Z1617 24),Z6071,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2573 113),Z6720,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),Z7587,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3355,Z7640,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z745 79),(R (R Z5314 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6106,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2636 113),Z6754,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3619,Z7842,(R u1 Z211 1)⟩,⟨(R u84 Z1016 84),(R (R Z5408 u22 22) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2027,Z6242,Z2027,Z2027⟩,⟨(R u24 Z2872 24),Z6929,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z405 u88 88),Z3842,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1322 90),(R (R Z5764 u36 36) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2178 108),Z6455,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3012,Z7109,Z3012,Z3012⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4945 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1466,Z5982,Z1466,Z1466⟩,⟨Z2401,Z6594,Z2401,Z2401⟩,⟨(R u46 Z3196 46),Z7263,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,Z7671,(R u1 Z43 1)⟩,⟨(R u15 Z762 15),(R (R Z5345 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1874 38),Z6132,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2700,Z6817,Z2700,Z2700⟩⟩,⟨⟨(R u38 Z262 38),Z3670,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5466 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2065,Z6270,Z2065,Z2065⟩,⟨(R Z2909 u88 88),Z6985,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R u90 Z1338 90),(R (R Z5782 u36 36) u100 100),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2274 108),Z6490,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,Z7130,Z3071,Z3071⟩⟩,⟨⟨Z618,Z5008,Z618,Z618⟩,⟨Z1503,Z6023,Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6627,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z7352,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7710,(R u1 Z91 1)⟩,⟨(R u79 Z794 79),(R (R Z5365 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1928 38),Z6164,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2750,Z6846,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z318 15),Z3724,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),Z5632,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2110,Z6314,Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z7015,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4788 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1387,Z5856,Z1387,Z1387⟩,⟨Z2313,Z6532,Z2313,Z2313⟩,⟨(R u108 Z3109 108),Z7172,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z669,(R (R Z5082 u22 22) u86 86),Z669,Z669⟩,⟨(R u90 Z1545 90),Z6054,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2545 49),Z6702,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,Z7443,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3560,Z7757,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z949 84),(R (R Z5390 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u46 (R u38 Z1944 38) 46),Z6202,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R u63 Z2824 63),Z6888,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3773,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1264 90),(R (R Z5711 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u46 Z2142 46),Z6410,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z2992,Z7055,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4863 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1428 84),Z5931,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6563,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u127 Z3153 127),Z7236,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z709,Z5144,Z709,Z709⟩,⟨Z1655,Z6076,Z1655,Z1655⟩,⟨(R u113 Z2577 113),Z6729,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3297 127),Z7595,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3376,Z7645,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R (R Z5319 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1791 u33 33),Z6111,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2658,Z6769,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1020 84),(R (R Z5414 u22 22) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u38 Z2032 38),Z6250,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u24 Z2878 24),Z6969,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1326 90),(R (R Z5770 u36 36) u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2212 u44 44),Z6460,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),Z7115,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4949 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1481,Z5992,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6599,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z7275,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7685,(R u65 Z63 65)⟩,⟨(R u15 Z766 15),(R (R Z5349 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1897 u33 33),Z6138,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2717 49),Z6827,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3691,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1075 u81 81),Z5591,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6286,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u49 Z2917 49),Z6992,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4738,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1343,(R (R Z5787 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u108 Z2281 108),Z6498,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3092 u44 44),Z7136,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5017 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6030,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6643,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3251 127),Z7374,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z7731,(R u65 Z115 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5369 u22 22) u86 86),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u46 (R u38 Z1932 38) 46),Z6172,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u38 Z2770 38),Z6855,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3747,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1191 24),Z5648,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2116,Z6319,Z2116,Z2116⟩,⟨Z2961,Z7026,Z2961,Z2961⟩⟩,⟨⟨Z503,(R (R Z4793 u22 22) u86 86),Z503,Z503⟩,⟨Z1392,Z5868,Z1392,Z1392⟩,⟨Z2339,Z6538,Z2339,Z2339⟩,⟨(R u108 Z3113 108),Z7192,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u46 Z678 46),(R (R Z5086 u22 22) u86 86),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6060,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6707,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),Z7459,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3578,Z7768,(R u84 Z173 84)⟩,⟨(R u84 Z953 84),(R (R Z5395 u22 22) u86 86),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2002,Z6210,Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6893,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z380,Z3799,Z380,Z380⟩,⟨(R u90 Z1271 90),(R (R Z5715 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2146,Z6416,Z2146,Z2146⟩,⟨(R u90 Z2998 90),Z7069,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4897,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1432 90),Z5957,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u46 Z2358 46),Z6568,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3164 127),Z7241,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5152 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u38 Z1730 38),Z6090,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2596 49),Z6735,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3316,Z7611,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z7651,Z35⟩,⟨(R u79 Z753 79),(R (R Z5323 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1811,Z6120,Z1811,Z1811⟩,⟨Z2678,Z6785,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5432,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2039,Z6258,Z2039,Z2039⟩,⟨Z2888,Z6974,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1330 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2219 108),Z6466,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3050 127),Z7119,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z605,Z4955,Z605,Z605⟩,⟨Z1492,Z5998,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6607,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,Z7290,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7689,(R u65 Z67 65)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6144,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2731 113),Z6832,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3699,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1141,Z5601,Z1141,Z1141⟩,⟨(R (R Z2082 u100 100) u102 102),Z6291,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u49 Z2929 49),Z6999,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4752 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1366,Z5828,Z1366,Z1366⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6504,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3096 u44 44),Z7151,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z5052,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1527 90),Z6035,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2530 113),Z6651,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z7397,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7741,(R u65 Z126 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u38 Z1936 38),Z6187,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2800 u102 102),Z6862,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z5661,(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨Z2125,Z6327,Z2125,Z2125⟩,⟨Z2976,Z7040,Z2976,Z2976⟩⟩,⟨⟨Z512,(R (R Z4797 u22 22) u86 86),Z512,Z512⟩,⟨Z1401,Z5879,Z1401,Z1401⟩,⟨(R Z2343 u110 110),Z6543,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3119,Z7224,Z3119,Z3119⟩⟩,⟨⟨Z688,Z5095,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6066,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6713,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z7488,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3595,Z7779,(R u84 Z181 84)⟩,⟨(R u84 Z999 84),(R (R Z5399 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2009,Z6223,Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z6905,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z392,Z3813,Z392,Z392⟩,⟨(R Z1287 u81 81),Z5738,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2156,Z6426,Z2156,Z2156⟩,⟨(R u90 Z3004 90),Z7081,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z562,Z4917,Z562,Z562⟩,⟨(R u90 Z1436 90),Z5962,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6574,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨Z3177,Z7248,Z3177,Z3177⟩⟩,⟨⟨(R Z723 u110 110),Z5173,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6095,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z6739,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,Z7622,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7634,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z5186,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z6102,Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3614,Z7817,(R u1 Z199 1)⟩,⟨(R u84 Z1010 84),(R (R Z5405 u22 22) u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2022,Z6230,Z2022,Z2022⟩,⟨Z2865,Z6914,Z2865,Z2865⟩⟩,⟨⟨(R Z402 u88 88),Z3829,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1319 90),(R (R Z5761 u36 36) u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2172,Z6446,Z2172,Z2172⟩,⟨(R u90 Z3009 90),Z7106,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4941 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1452,Z5970,Z1452,Z1452⟩,⟨(R u46 Z2367 46),Z6580,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u46 Z3187 46),Z7255,(R u46 Z3187 46),(R u46 Z3187 46)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,Z7665,(R u1 Z40 1)⟩,⟨(R u15 Z759 15),(R (R Z5341 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1817 u97 97),Z6128,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u84 Z2688 84),Z6808,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨Z1064,Z5457,Z1064,Z1064⟩,⟨Z2050,Z6264,Z2050,Z2050⟩,⟨Z2902,Z6981,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1335 90),(R (R Z5779 u36 36) u100 100),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2269 108),Z6486,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3062 127),Z7127,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5002 u36 36) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1497,Z6018,Z1497,Z1497⟩,⟨(R Z2504 u110 110),Z6623,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3233 63),Z7336,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z7696,Z87⟩,⟨(R u79 Z791 79),(R (R Z5361 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1925 38),Z6159,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2743 113),Z6841,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3716,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1171,(R (R Z5612 u36 36) u100 100),Z1171,Z1171⟩,⟨(R Z2107 u33 33),Z6310,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2946 113),Z7010,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z496,(R (R Z4784 u22 22) u86 86),Z496,Z496⟩,⟨Z1377,Z5849,Z1377,Z1377⟩,⟨Z2295,Z6527,Z2295,Z2295⟩,⟨(R u108 Z3105 108),Z7162,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1538 90),Z6043,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2542 49),Z6668,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),Z7431,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z139,Z3555,Z7748,Z139⟩,⟨(R (R Z940 u17 17) u20 20),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6198,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6882,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u24 Z359 24),Z3765,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5704,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2135 u97 97),Z6346,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2989 u26 26),Z7050,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4860 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1424 90),Z5907,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6559,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u63 Z3140 63),Z7230,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z5137,Z703,Z703⟩,⟨Z1629,Z6072,Z1629,Z1629⟩,⟨(R u113 Z2574 113),Z6721,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3294 127),Z7589,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7642,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),(R (R Z5315 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6107,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2645,Z6756,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3620,Z7852,(R u1 Z212 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5410 u22 22) u86 86),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2028,Z6244,Z2028,Z2028⟩,⟨(R u24 Z2874 24),Z6931,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨(R u90 Z1323 90),(R (R Z5765 u36 36) u100 100),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2182,Z6456,Z2182,Z2182⟩,⟨Z3018,Z7110,Z3018,Z3018⟩⟩,⟨⟨Z593,(R (R Z4946 u22 22) u86 86),Z593,Z593⟩,⟨Z1470,Z5986,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6595,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u46 Z3197 46),Z7269,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3443,Z7672,(R u1 Z44 1)⟩,⟨(R u15 Z763 15),(R (R Z5346 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1879 38),Z6134,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2705 49),Z6819,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3680,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5467 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2066,Z6272,Z2066,Z2066⟩,⟨(R Z2910 u88 88),Z6989,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,⟨(R u90 Z1339 90),(R (R Z5783 u36 36) u100 100),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u108 Z2275 108),Z6494,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3073,Z7131,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z619 15),Z5011,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1504,Z6025,Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6628,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z7360,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7715,(R u1 Z92 1)⟩,⟨Z864,(R (R Z5366 u22 22) u86 86),Z864,Z864⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6166,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z2753,Z6847,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z5636,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2112,Z6315,Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z7019,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z500,(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),Z500,Z500⟩,⟨Z1388,Z5864,Z1388,Z1388⟩,⟨Z2315,Z6534,Z2315,Z2315⟩,⟨Z3110,Z7178,Z3110,Z3110⟩⟩,⟨⟨Z671,(R (R Z5083 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1550 u86 86),Z6055,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2546 49),Z6703,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),Z7451,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3561,Z7758,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R (R Z5391 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z6203,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6889,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z370 24),Z3774,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u90 Z1265 90),(R (R Z5712 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u46 Z2143 46),Z6411,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2994,Z7057,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4864 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1429 84),Z5951,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2355 46),Z6564,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u127 Z3154 127),Z7237,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,(R (R Z5149 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1656 u88 88),Z6078,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2593,Z6730,Z2593,Z2593⟩,⟨(R u127 Z3298 127),Z7596,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z7646,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z5320 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z6112,Z1808,Z1808⟩,⟨(R Z2669 u20 20),Z6777,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z5415 u22 22) u86 86),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u38 Z2033 38),Z6254,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u24 Z2879 24),Z6970,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1327 90),(R (R Z5771 u36 36) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2214 u44 44),Z6462,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),Z7116,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4950 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1482,Z5994,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6600,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3218,Z7276,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7686,(R u65 Z64 65)⟩,⟨(R u15 Z767 15),(R (R Z5350 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z6139,Z1911,Z1911⟩,⟨(R u49 Z2718 49),Z6828,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3694,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,Z5596,Z1129,Z1129⟩,⟨(R (R Z2079 u100 100) u102 102),Z6287,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2920 49),Z6993,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4740,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1355,Z5819,Z1355,Z1355⟩,⟨(R u108 Z2284 108),Z6499,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3093,Z7143,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5018 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6031,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),Z6647,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z7375,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,Z7732,(R u65 Z116 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5370 u22 22) u86 86),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6174,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R Z2775 u22 22),Z6856,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3749,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1192 24),(R (R Z5653 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2119,Z6322,Z2119,Z2119⟩,⟨Z2965,Z7034,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4794 u22 22) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1393,Z5869,Z1393,Z1393⟩,⟨Z2340,Z6539,Z2340,Z2340⟩,⟨(R u108 Z3114 108),Z7199,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z682,(R (R Z5087 u22 22) u86 86),Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6062,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6710,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3270 63),Z7465,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3579,Z7773,(R u84 Z175 84)⟩,⟨Z960,(R (R Z5396 u22 22) u86 86),Z960,Z960⟩,⟨Z2004,Z6211,Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6894,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z383,Z3800,Z383,Z383⟩,⟨Z1273,(R (R Z5716 u36 36) u100 100),Z1273,Z1273⟩,⟨(R u46 Z2153 46),Z6418,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u90 Z3001 90),Z7070,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4900,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1433 90),Z5958,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u46 (R u38 Z2359 38) 46),Z6570,(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u127 Z3165 127),Z7245,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5153 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6091,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z7615,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3413,Z7653,(R u1 Z36 1)⟩,⟨(R u79 Z754 79),(R (R Z5324 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6122,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u84 Z2680 84),Z6790,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3645,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5436,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2040,Z6259,Z2040,Z2040⟩,⟨Z2891,Z6975,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1331 90),(R (R Z5775 u36 36) u100 100),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2223 108),Z6467,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3051 127),Z7120,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4980,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1493,Z5999,Z1493,Z1493⟩,⟨Z2454,Z6618,Z2454,Z2454⟩,⟨(R Z3226 u110 110),Z7291,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z7690,(R u65 Z68 65)⟩,⟨(R u79 Z787 79),(R (R Z5356 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6146,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2732 113),Z6837,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3701,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1142,Z5603,Z1142,Z1142⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z7000,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z489,Z4757,Z489,Z489⟩,⟨Z1369,Z5835,Z1369,Z1369⟩,⟨(R u108 Z2291 108),Z6510,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3097 u44 44),Z7155,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5073 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1530,Z6038,Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z6662,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z7413,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,Z7742,(R u65 Z127 65)⟩,⟨Z917,(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),Z917,Z917⟩,⟨(R u38 Z1937 38),Z6190,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2801 u86 86),Z6866,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),Z5662,(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R Z2130 u97 97),Z6338,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2977,Z7041,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4798 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,Z5883,Z1404,Z1404⟩,⟨(R Z2344 u110 110),Z6544,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3124,Z7225,Z3124,Z3124⟩⟩,⟨⟨(R u46 Z689 46),Z5116,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6714,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),Z7577,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3601,Z7780,(R u84 Z184 84)⟩,⟨(R u84 Z1000 84),(R (R Z5400 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2010,Z6225,Z2010,Z2010⟩,⟨(R u127 Z2850 127),Z6906,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z394,Z3814,Z394,Z394⟩,⟨(R u90 Z1315 90),Z5748,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2164 108),Z6438,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3005,Z7096,Z3005,Z3005⟩⟩,⟨⟨Z565,Z4920,Z565,Z565⟩,⟨(R u84 Z1437 84),Z5963,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6575,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3182,Z7249,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z727 15),Z5174,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6096,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6740,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,Z7630,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39935 ok39935)
