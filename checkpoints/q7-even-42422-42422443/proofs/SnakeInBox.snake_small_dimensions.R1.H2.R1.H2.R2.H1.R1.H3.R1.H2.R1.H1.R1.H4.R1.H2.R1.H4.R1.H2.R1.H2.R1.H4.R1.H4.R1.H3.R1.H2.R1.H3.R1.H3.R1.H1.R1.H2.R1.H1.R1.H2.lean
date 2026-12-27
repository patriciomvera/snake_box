import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 57349) (lf 57349)) (node (lf 303139) (lf 7600842270470639566876) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 860290892853379092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 846774590507466788) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (node (lf 12685058227) (lf 16644472952) (lf 12685058227) (lf 12685058227)) (node (lf 53332287348809) (lf 15838576703) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259417176) (lf 129749620588582) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3422740499) (lf 1135017068199903304) (lf 3422740499) (lf 3422740499)) (node (lf 103916399665309) (lf 1008905284255219758) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843423) (lf 972888576092618760) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 115461874925636) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 13422362648) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 7896125307828606435400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 972854491500707852) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391773) (lf 134148204068956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 7527136358968959959068) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 860285396771553322) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 13288128548) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000833945388945089052676) (lf 136347495456792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503480342) (lf 131953878499386) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622509769) (lf 9395339272) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255135803) (lf 107764085456946) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893651) (lf 864770297587499024) (lf 1677893651) (lf 1677893651)) (node (lf 1581247) (lf 1080973873812209736) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 129749620588552) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 1062957271447568452) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186381) (lf 123157382692888) (lf 103914386186381) (lf 103914386186381)) (node (lf 118760746303684) (lf 9298276018015710412876) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250155) (lf 972858889278373908) (lf 16846250155) (lf 16846250155)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 8043708243428550230044) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852466245) (lf 13154902084) (lf 7852466245) (lf 7852466245)) (node (lf 139104933028021) (lf 11408850982) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 918820095354028164) (lf 12215148598) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33539064487963) (lf 123158724870216) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407855771) (lf 311304) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 882808887232200764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175955) (lf 123154966773776) (lf 3691175955) (lf 3691175955)) (node (lf 680003) (lf 7084387493895012302902) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1098955282677268492) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 118760812511306) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 1116998268757737496) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 1564767) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091621) (lf 882786897804951572) (lf 139104396091621) (lf 139104396091621)) (lf 3424567))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (node (lf 131954281660560) (lf 105564793733166) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415303) (lf 111063493050442) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 108857825738790) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 105565197197376) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029098) (lf 123159664394326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 103361072824328) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 129754989428796) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 9298077826646756917264) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 9298059838636526469184) (lf 1630279) (lf 1630279)) (node (lf 134156258156740) (lf 107761535320076) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326221) (lf 15838576732) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 1117024657037197336) (lf 2214830097) (lf 2214830097)) (node (lf 12249124504285601153092) (lf 860268902083624972) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194319) (lf 9002956945263654748180) (lf 16175194319) (lf 16175194319)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3408207) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 918833290499686428) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 14966489108) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 972880879511109668) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460787) (lf 109963377180726) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106505241) (lf 16376389748) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130777) (lf 97867943788586) (lf 16712130777) (lf 16712130777))) (node (node (lf 10134659219) (lf 1135020366734786638) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472885) (lf 900822192135667770) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 14496235528) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 129755526299716) (lf 1958111) (lf 1958111))) (node (node (lf 18143888187405) (lf 14630469656) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 8265105225299742343240) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 1098955282677727244) (lf 7449976939) (lf 7449976939)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 9298023790048298139676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5973368901) (lf 105014769713194) (lf 5973368901) (lf 5973368901)) (node (lf 16309182643) (lf 753700) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474236461060) (lf 837759151358033948) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12953510069) (lf 112163071557696) (lf 12953510069) (lf 12953510069)) (node (lf 1117015867454570696) (lf 909808493555515400) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599003) (lf 111062620389426) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626117) (lf 85771570872336) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581121) (lf 1080976072835465292) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 666609713080860684) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 13288308806) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 963870381587218456) (lf 103914386137229) (lf 103914386137229)) (node (lf 14497161412) (lf 9298167932724164952142) (lf 14497161412) (lf 14497161412)) (node (lf 68727060930667) (lf 7969759133148945661972) (lf 68727060930667) (lf 68727060930667)) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 8265105201110486532124) (lf 11745452175) (lf 11745452175)) (node (lf 6241689621) (lf 107764958167108) (lf 6241689621) (lf 6241689621)) (node (lf 9298276040563618513076) (lf 12616957990) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154255887) (lf 12885450816) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 113263388508236) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868826) (lf 972870983906312200) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658419772) (lf 108864268189756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 864790094165835792) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 7896125297933001785398) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 76971988271116) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 1008916274136809496) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 105012755791880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 891794096254402580) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11289920815357227327522) (lf 136351119769646) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211661586583) (lf 14093639762) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 14093533222) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 1008906383028650038) (lf 18143082815497) (lf 18143082815497)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 13153894408) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609204256956) (lf 9002983988851651575868) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3959644179) (lf 10469212184) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 9150512907644345892928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 882782499758440460) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 134156257230956) (lf 3490065) (lf 3490065))) (node (node (lf 4362346521) (lf 100066027552796) (lf 4362346521) (lf 4362346521)) (node (lf 130305886871749) (lf 846753702135431180) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 9002983966861419020308) (lf 16040911055) (lf 16040911055)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 1008905283047260188) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 105015977410596) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 1098981670956531748) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 10939924496) (lf 13624369291) (lf 13624369291)) (node (lf 16443154581) (lf 131953610063926) (lf 16443154581) (lf 16443154581)) (node (lf 6510288921) (lf 1062968272133914712) (lf 6510288921) (lf 6510288921)) (node (lf 17249018073) (lf 111062083518506) (lf 17249018073) (lf 17249018073))) (node (node (lf 12013723795) (lf 1080983768276009050) (lf 12013723795) (lf 12013723795)) (node (lf 1135012671898730676) (lf 963875885453852736) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976450662432) (lf 16375513096) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067577) (lf 945863680867319876) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 16912449560) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166964745) (lf 9298086866831360507980) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 9932406804) (lf 7181262891) (lf 7181262891)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 129205167022219) (lf 8265042150715703230492) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852499027) (lf 12819251250) (lf 7852499027) (lf 7852499027)) (node (lf 8121131123) (lf 115454895603748) (lf 8121131123) (lf 8121131123))) (node (node (lf 86321394720901) (lf 981874339434151964) (lf 86321394720901) (lf 86321394720901)) (node (lf 2039991) (lf 123158187999296) (lf 2039991) (lf 2039991)) (node (lf 1117015867454570696) (lf 81370034634760) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250203) (lf 11946229810) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 12080775184) (lf 98966046916740) (lf 98966046916740)) (node (lf 11806492703664705601568) (lf 1008923976355545174) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 7748299120674179547148) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 945864779573641286) (lf 17248952545) (lf 17248952545))) (node (node (lf 846764701413228684) (lf 1116994970222805016) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99739700883462732043010058) (lf 9298167939321234718810) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408036) (lf 103364025614356) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 1581231) (lf 9298140883638609985564) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 13289119814) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 891820483057057830) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956875) (lf 13825761358) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648923) (lf 131955086458956) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817037) (lf 972875381952888840) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245805) (lf 8707755018878469062716) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13745439023113) (lf 1008905282241953808) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 8265006138411358617658) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 6936777489418304241676) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 14093713490) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 1117004865827602456) (lf 1564827) (lf 1564827)) (node (lf 42336231399437) (lf 111063492804616) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399366860) (lf 118757188632596) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3350935))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 12886376512) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571222) (lf 14967046232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 15838576678) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956877) (lf 1135009371618508858) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311901) (lf 131956428636256) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241755165) (lf 107759119400968) (lf 6241755165) (lf 6241755165)) (node (lf 1007735) (lf 1098981670956892220) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 1008892084880637976) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 8265123235300205346880) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 115458116829196) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1098993765584699474) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 112160655638556) (lf 6510092321) (lf 6510092321)) (node (lf 129756131049668) (lf 12818939916) (lf 129756131049668) (lf 129756131049668)) (node (lf 1974385) (lf 1098959680724336660) (lf 1974385) (lf 1974385)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8855256896282189807644) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410953375891) (lf 778276) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 107758314094628) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 548888) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239992635415) (lf 109963645616186) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1099008064269221996) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615707) (lf 11409358890) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1135039058432458864) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 918844287226576968) (lf 532543) (lf 532543)) (node (lf 1153045214564909216) (lf 118754235842568) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 8707836088069808390212) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 112162266251288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 8855446073854818779212) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 1098959680723779604) (lf 15906726059) (lf 15906726059)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 8043699236229295472668) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852417045) (lf 12617244732) (lf 7852417045) (lf 7852417045)) (node (lf 139104933028083) (lf 134148203970596) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 11678277678) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2040001) (lf 112163608428616) (lf 2040001) (lf 2040001)) (node (lf 67626206978123) (lf 103358119837704) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084845) (lf 7453367414664683094076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 109960827043856) (lf 1677910035) (lf 1677910035)) (node (lf 2105537) (lf 1135026964945403994) (lf 2105537) (lf 2105537)) (node (lf 1990891) (lf 846753699786424332) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1098987168514932806) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 963875879145439256) (lf 270351) (lf 270351)) (node (lf 129206509478091) (lf 9298276029010826690656) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314358860) (lf 107762072190996) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3522863))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 16174817455) (lf 9150666010240467468316) (lf 16174817455) (lf 16174817455)) (node (lf 103367511432038939215052822) (lf 13556768842) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 107759119400998) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 102816351084699) (lf 123159127523406) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369947) (lf 891816085010481160) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719037) (lf 115461338054716) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330573015638421454868) (lf 9298059812248247402512) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 918844288368394372) (lf 9298276008120105762874) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 7453331359479384997900) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 14496366680) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 1008923970718318616) (lf 1564815) (lf 1564815)) (node (lf 59929625468997) (lf 12818546696) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960495) (lf 134150351650836) (lf 7449960495) (lf 7449960495)) (lf 3473729))) (node (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 14362771542) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510288983) (lf 1826908) (lf 6510288983) (lf 6510288983)) (node (lf 66528306077785) (lf 118754235842598) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1543675923) (lf 1135012670153392192) (lf 1543675923) (lf 1543675923)) (node (lf 1423205656265465884) (lf 138554572243056) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 794719) (lf 972886377069330440) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 8707755023276515573828) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1474584) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 9150593972437638709312) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 129751768203276) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473689) (lf 1062968266563846232) (lf 3473689) (lf 3473689))) (node (node (lf 12953329809) (lf 123155772080156) (lf 12953329809) (lf 12953329809)) (node (lf 1062962225558880396) (lf 105012756545548) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577380161132323242088) (lf 311332) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 319523) (lf 9150368772665060474908) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 882810540257738772) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 11945787428) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 12148170901) (lf 16912908412) (lf 12148170901) (lf 12148170901)) (node (lf 66526963769431) (lf 15838576735) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710125199448) (lf 134148203970598) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 3422773267) (lf 1080976071694614604) (lf 3422773267) (lf 3422773267)) (node (lf 139100906021045) (lf 9150449847353957941294) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827035) (lf 1062960569982205960) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 118760409858116) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 13690830872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466154191170060422) (lf 8043699260418551283784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044872) (lf 972854492306014220) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490077) (lf 1099008059235991656) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 8265006121918684200988) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 882810541734133802) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 13556596772) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797105876965343236) (lf 10469269532) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388631) (lf 136351925076026) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930391) (lf 76972793364488) (lf 136904298930391) (lf 136904298930391)) (node (lf 114248065300118170422165562) (lf 882803390479368242) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1946361877) (lf 1008885487810838544) (lf 1946361877) (lf 1946361877)) (node (lf 1564859) (lf 1135017069340753992) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 134148203970568) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 1098986069003403332) (lf 8657838145) (lf 8657838145))) (node (node (lf 88521223348365) (lf 131953475846168) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490503876) (lf 8265123242996786741326) (lf 13490503876) (lf 13490503876)) (node (lf 15772246187) (lf 1062930883167961108) (lf 15772246187) (lf 15772246187)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 8265069172313467502620) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973254165) (lf 13154115652) (lf 5973254165) (lf 5973254165)) (node (lf 136905641205941) (lf 11945787430) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 918820095555379332) (lf 12483584058) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 67624059232307) (lf 131954818023496) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407790235) (lf 6979633160) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329235005) (lf 882808888037507132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 131951059927056) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 846753699786440716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 13556744266) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 1135012667535654936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8043708269824413548682) (lf 115461539487826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057823949) (lf 9002893894868871446548) (lf 132507057823949) (lf 132507057823949)) (lf 3473719))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466419) (lf 109962840309806) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1098989372571549770) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 1062958370958917670) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 117659825102934) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 131955757547606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 1062952873400696840) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606975676) (lf 134153036005436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946378259) (lf 8265123208911926280208) (lf 1946378259) (lf 1946378259)) (node (lf 47834058006599) (lf 8043699256020504772672) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 7748515293456293724172) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 16375513180) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 1135039055815114776) (lf 4362346525) (lf 4362346525)) (node (lf 12249052438445024641036) (lf 105012755988492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194287) (lf 972858889547218964) (lf 16175194287) (lf 16175194287)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 927840489754443804) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 972882532805312532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255348851) (lf 103360267517988) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 112162400469046) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882073) (lf 115461539463250) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283609) (lf 103365502009386) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10403094675) (lf 1008923970718318659) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472861) (lf 1008908583192756282) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450695256) (lf 753672) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958079) (lf 134153572876356) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 15033171992) (lf 33537319477269) (lf 33537319477269)) (node (lf 57729259987013) (lf 9150548940839411433544) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255283307) (lf 1098955282677825548) (lf 8255283307) (lf 8255283307)) (lf 3473695))) (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 7527172387765978988572) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852466259) (lf 1062954526829281322) (lf 7852466259) (lf 7852466259)) (node (lf 9224480056519836713138) (lf 852004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720907) (lf 864780749122306076) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499317) (lf 113262583201856) (lf 1499317) (lf 1499317)) (node (lf 123159866687688) (lf 9932275720) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980598971) (lf 115460666966066) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 7084252365015470014480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1441187619047702560) (lf 1135019268364009548) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925349) (lf 666609713215078412) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 13288407110) (lf 17249050817) (lf 17249050817))) (node (node (lf 6936696433977169445004) (lf 1116992771199516696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 97866467393556) (lf 62129722712141) (lf 62129722712141)) (lf 3244331))) (node (node (node (lf 107762072780933) (lf 3228009) (lf 107762072780933) (lf 107762072780933)) (node (lf 16040452267) (lf 9298122869240100470812) (lf 16040452267) (lf 16040452267)) (node (lf 7852498965) (lf 1062957277017636932) (lf 7852498965) (lf 7852498965)) (node (lf 1135043461982863540) (lf 972880879511109670) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5301739535) (lf 13423108168) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 117661435084876) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967331803290) (lf 1062942977795899400) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658288700) (lf 7969885255928744820796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 900818891184865296) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 9298077847537477845046) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1062926485121449996) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 972888577166475338) (lf 3482023) (lf 3482023))) (node (node (lf 1564833) (lf 1117002666804314136) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 105013292728328) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 111060607123476) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506491))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11289920813158002606098) (lf 138550143057966) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116066455) (lf 14966997074) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 14496235558) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 864793393975787578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738222026781) (lf 131956025983066) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555702301) (lf 945863679390810120) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056891) (lf 103361073086524) (lf 1056891) (lf 1056891))) (node (node (lf 3959644171) (lf 98966515712024) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821732469624815622) (lf 9298086860234290741312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 9002893890470824935436) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 972892974407680082) (lf 3522833) (lf 3522833))) (node (node (lf 6509830169) (lf 102265050841116) (lf 6509830169) (lf 6509830169)) (node (lf 112713566560397) (lf 882810539720867852) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 81370840530964) (lf 16040911023) (lf 16040911023)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 1315106069256880132) (lf 1080962877085319196) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107619411) (lf 107764957872164) (lf 6107619411) (lf 6107619411)) (node (lf 8255332435) (lf 13153894436) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 864770297789153296) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460757) (lf 136351656640566) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901705) (lf 129755190755420) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315284696) (lf 9002920928561263624234) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161207443) (lf 1135026963804553306) (lf 14161207443) (lf 14161207443)) (node (lf 1135012671898730652) (lf 1008911881727639616) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140752589668568) (lf 115454895603720) (lf 140752589668568) (lf 140752589668568)) (node (lf 8658067569) (lf 9002956971651933814852) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 864786790262095896) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259986953) (lf 9150548943038434689100) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 945837291111481364) (lf 16040960235) (lf 16040960235)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 8855337961075482624028) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241804309) (lf 11946156082) (lf 6241804309) (lf 6241804309)) (node (lf 8389599349) (lf 1098993765584617508) (lf 8389599349) (lf 8389599349))) (node (node (lf 112709673787525) (lf 1008895937198424092) (lf 112709673787525) (lf 112709673787525)) (node (lf 1581237) (lf 131954281152576) (lf 1581237) (lf 1581237)) (node (lf 136354476007624) (lf 81370839941128) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846250171) (lf 129754318340146) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 100065222246416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1441222253865320480) (lf 1080981570393604182) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990887) (lf 7969660049559096819724) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 972886378143219782) (lf 17248952513) (lf 17248952513))) (node (node (lf 846763051944411276) (lf 1135009369000722456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291179273090748661770) (lf 9298276025712291807322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 7969840197942238478356) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3440943))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 1433745) (lf 8855446047466539712540) (lf 1433745) (lf 1433745)) (node (lf 65426915254343) (lf 13288333382) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 13153894438) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 14362632278) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393267) (lf 136353133035596) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057755) (lf 97863514603528) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 111063291478076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 18143619751945) (lf 8265006115321614434320) (lf 18143619751945) (lf 18143619751945)) (node (lf 112713432342661) (lf 9150449853951027707962) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 97865930522636) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 129756465823826) (lf 3227913) (lf 3227913))) (node (node (lf 1826971) (lf 1008919572671741976) (lf 1826971) (lf 1826971)) (node (lf 59929625469003) (lf 1564680) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 9932865556) (lf 1957999) (lf 1957999)) (lf 3375425))) (node (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 133603213631667) (lf 13423247432) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 753727) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 16375513126) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 900825489529700416) (lf 10805715085) (lf 10805715085)) (node (lf 1423172670715281436) (lf 136354475212896) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8389369885) (lf 1062957271447273480) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 108864805060676) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 1080949679992307736) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 9150566950839874437184) (lf 127008023060679) (lf 127008023060679)) (node (lf 135255904018630) (lf 118756651761676) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375385) (lf 1098993765584797778) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 113260167282716) (lf 10805813393) (lf 10805813393)) (node (lf 112713499443340) (lf 9396019212) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856946281) (lf 9003074038853966594068) (lf 62129856946281) (lf 62129856946281)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 8264979100320919928860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 133605092909203) (lf 12818645028) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 107759119400996) (lf 16846332147) (lf 16846332147))) (node (node (lf 42332338626571) (lf 1597464) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633258023) (lf 112162668904506) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 666609712007053320) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615675) (lf 129753781469226) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 702640708586242064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 927851486481334344) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1062968266563715080) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 9002983993249698086980) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 113261777895448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745161) (lf 9150593979034708475980) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 882786895388786708) (lf 16040943819) (lf 16040943819)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 8265060165114212745244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241853509) (lf 105015977771068) (lf 6241853509) (lf 6241853509)) (node (lf 136905641320629) (lf 129749620686884) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7526974222789667537028) (lf 1474595) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136352328237236) (lf 113263120072776) (lf 136352328237236) (lf 136352328237236)) (node (lf 104576584825608357357961242) (lf 107756703219720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 107764756545596) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1677910023) (lf 113259361976336) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 1080987067951743072) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 882782497342259212) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1062958370959196230) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 981890277923356696) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 105014769737770) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091627) (lf 7748515297854340235284) (lf 139104396091627) (lf 139104396091627)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1581201) (lf 9298275991627431346204) (lf 1581201) (lf 1581201)) (node (lf 119311441748167) (lf 945866985240674378) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896951) (lf 1062957271447273510) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 16644333688) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109995) (lf 131955220676686) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 12616957960) (lf 6241869853) (lf 6241869853)) (node (lf 141304224653501) (lf 118759872987196) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573011789929414664) (lf 8043699229632225706000) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 103363488743436) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 129756868477016) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 1117010363385823256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 12818645000) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 7969939277134040809492) (lf 7449731119) (lf 7449731119)) (lf 3506497))) (node (node (node (lf 5033287691) (lf 3244411) (lf 5033287691) (lf 5033287691)) (node (lf 8929043885775664726162) (lf 14631207002) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401673) (lf 852031) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950943320) (lf 1062968266563715110) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1812111379) (lf 918844286085726280) (lf 1812111379) (lf 1812111379)) (node (lf 106115557187765) (lf 138555109113976) (lf 106115557187765) (lf 106115557187765)) (node (lf 778331) (lf 108857825738760) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 9002902928456405270596) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 12214255640) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 9298167925027583557696) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 134149814779916) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 1098997064119681112) (lf 3490073) (lf 3490073))) (node (node (lf 15100813457) (lf 131951865233436) (lf 15100813457) (lf 15100813457)) (node (lf 129756131000460) (lf 1098983321835044876) (lf 129756131000460) (lf 129756131000460)) (node (lf 1657386792662171752) (lf 118753161691172) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244363))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 352291) (lf 864790094971142172) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 12819005460) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 882808885621522468) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 16443154611) (lf 102266795671606) (lf 16443154611) (lf 16443154611)) (node (lf 53332287348761) (lf 16376127604) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554777) (lf 134148204068902) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570256915) (lf 981897979403911246) (lf 5570256915) (lf 5570256915)) (node (lf 139100906021021) (lf 864791196093382710) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 1098989367538040840) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 13154091076) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 13825064984) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 8265060189303468556360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028488) (lf 9002983962463372509196) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3522845))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318601250) (lf 8855301932278463594524) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 12819185706) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 14093533220) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474236461066) (lf 10940022812) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16577388723) (lf 138550948364346) (lf 16577388723) (lf 16577388723)) (node (lf 136903762043081) (lf 81366276538376) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599027) (lf 108863597101106) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 1116971880478343184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564855) (lf 981896881033134156) (lf 1564855) (lf 1564855)) (node (lf 876611) (lf 129749620686856) (lf 876611) (lf 876611)) (node (lf 17249050873) (lf 111063962566726) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638229) (lf 138550545711128) (lf 103914654638229) (lf 103914654638229)) (node (lf 118760746303684) (lf 9298140911126400680014) (lf 118760746303684) (lf 118760746303684)) (node (lf 9224444023324234301610) (lf 1098959680723795988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 9150512887853136592924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852466197) (lf 972885284470063172) (lf 7852466197) (lf 7852466197)) (node (lf 139104664461493) (lf 1062947375842476070) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 12482797626) (lf 1171471) (lf 1171471)) (node (lf 33539064422427) (lf 136352864600136) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021967331868874) (lf 909820588183601160) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68726792364093) (lf 8707746011679214305340) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 136349106503696) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 8855301946572114755638) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9395552268) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 13556842570) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 918844280247222296) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 12818571356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 108861583835156) (lf 139104396091597) (lf 139104396091597)) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225878437907) (lf 123156980039726) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804250415255) (lf 14093533247) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130743) (lf 1098987168514752550) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 123157383241824) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 136353804124246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402717) (lf 1098981670956531720) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606910140) (lf 945859282015502396) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3959660571) (lf 9298140877041540218896) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 8265060184905422045248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 7969876222341210996748) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 15838576744) (lf 3440913) (lf 3440913))) (node (node (lf 6509830173) (lf 95667980976156) (lf 6509830173) (lf 6509830173)) (node (lf 12249124496039062568972) (lf 860280996711710732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943823) (lf 972858890352525332) (lf 16040943823) (lf 16040943823)) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3490127) (lf 548875) (lf 548875)) (node (lf 160531180961796) (lf 963869286773473308) (lf 160531180961796) (lf 160531180961796)) (node (lf 1071978770998050958) (lf 105013293318164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 103361072824356) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 12685058197) (lf 117659958689846) (lf 12685058197) (lf 12685058197)) (node (lf 6510288969) (lf 1062964973599031378) (lf 6510288969) (lf 6510288969)) (node (lf 17249018101) (lf 107763548586026) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013707411) (lf 1080981569252753494) (lf 12013707411) (lf 12013707411)) (node (lf 139100905971869) (lf 900825490670551104) (lf 139100905971869) (lf 139100905971869)) (node (lf 106390194929471084095537184) (lf 851976) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 7969939303522319876164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 16107044888) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 81366410887188) (lf 7315742795) (lf 7315742795)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3342685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 7600959364060951412764) (lf 129205167055019) (lf 129205167055019)) (node (lf 5973368853) (lf 882810542271004722) (lf 5973368853) (lf 5973368853)) (node (lf 2007157) (lf 15838576676) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787531) (lf 900809546141335580) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711606453) (lf 117660629778496) (lf 16711606453) (lf 16711606453)) (node (lf 136354476007638) (lf 945837291111350280) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315739) (lf 118759201898546) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 7379400270195359711248) (lf 85771907383428) (lf 85771907383428)) (node (lf 1441222253865320508) (lf 963883582035247182) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1990885) (lf 7231790286609372577804) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 129755660517446) (lf 17249018097) (lf 17249018097))) (node (node (lf 720662262378037388) (lf 864793387331960856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 50033081294923) (lf 9150593984532266614870) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 8707664924895688933396) (lf 68727060930637) (lf 68727060930637)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 8265123215508996046876) (lf 16040452239) (lf 16040452239)) (node (lf 7852302357) (lf 1098986074036666436) (lf 7852302357) (lf 7852302357)) (node (lf 1117027414004498612) (lf 1062952873400696870) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3154239499) (lf 13423370312) (lf 3154239499) (lf 3154239499)) (node (lf 94905178124558541550665754) (lf 119860458373196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 909824986230177800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 891816086486958140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 918833289694380048) (lf 14429905047) (lf 14429905047)) (node (lf 5167980613) (lf 9298122883533751631926) (lf 5167980613) (lf 5167980613)) (node (lf 7047258149) (lf 1098955282677284876) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 118761349382226) (lf 3383707) (lf 3383707))) (node (node (lf 1269911) (lf 963882476215304216) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 12818087944) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416012) (lf 909808495569223700) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3244349))) (node (node (node (lf 9740205143287027277830) (lf 3375481) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11289920815357025861650) (lf 12215287862) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061571270) (lf 14497079384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 753702) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784716) (lf 927843788759089210) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723839311931) (lf 136354072559706) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 972885277557686280) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 1098981670956793916) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 837755296490422296) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 8265105220901695832128) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 108861046964236) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 9002984000946279481426) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 105563585773596) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871693) (lf 909832137485139980) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040714415) (lf 1098959680724238356) (lf 16040714415) (lf 16040714415)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 8043600157037493141532) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020456222074355730) (lf 516132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 945863679390810148) (lf 8255332403) (lf 8255332403))) (node (node (lf 7453250302387237781643) (lf 286744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 138550679928886) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973286937) (lf 134153237332060) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 118758665027626) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 1117015860944044099) (lf 12013756563) (lf 12013756563)) (node (lf 1135012671898681500) (lf 1080969475765698624) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 123709958062240) (lf 1098993765584617480) (lf 123709958062240) (lf 123709958062240)) (node (lf 8658067553) (lf 972885277826285636) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 105565196386328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57730333745221) (lf 8265123241897275113548) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 972858889278357524) (lf 16846266603) (lf 16846266603)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 9298059818845317169180) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852417093) (lf 105015306584114) (lf 7852417093) (lf 7852417093)) (node (lf 8121131109) (lf 118753430536228) (lf 8121131109) (lf 8121131109))) (node (node (lf 112710479126669) (lf 1080953531236483100) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711688373) (lf 136352327729216) (lf 16711688373) (lf 16711688373)) (node (lf 1794139) (lf 1062930883167813640) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 134152364916786) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703364) (lf 102264245534736) (lf 98966516703364) (lf 98966516703364)) (node (lf 1581245) (lf 1135024765922148438) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 666609717644263436) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 8707836089169320017990) (lf 17248821441) (lf 17248821441))) (node (node (lf 846764701413179532) (lf 900825483422728216) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99740291233316286277107722) (lf 9150666047623862812768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 9002857866071852417044) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 1974447) (lf 9150593952646429409308) (lf 1974447) (lf 1974447)) (node (lf 103366625961301253300994070) (lf 108858027245638) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147507) (lf 945863679390810150) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 14631067738) (lf 11745239183) (lf 11745239183)) (node (lf 103916399583387) (lf 138552156323916) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555816989) (lf 1062947375842476040) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180221) (lf 909830485801779260) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 48929945329673) (lf 8855301925681393827856) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840311429) (lf 9298023806540972556346) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 801717705660317708) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 134154512400466) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 1117005965339246616) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 778248) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 9932963860) (lf 7584211023) (lf 7584211023)) (lf 3408193))) (node (node (node (lf 1812045835) (lf 3539321) (lf 1812045835) (lf 1812045835)) (node (lf 133603213598867) (lf 13691682892) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 1564764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 1098993765584617510) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87970662170764) (lf 1008911880586788928) (lf 87970662170764) (lf 87970662170764)) (node (lf 1423205656265465914) (lf 138553498501216) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725718491165) (lf 1098986069003108360) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 7969885260326791331908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1134992876326060056) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 9298140903429819285568) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 9395994636) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 118754235875416) (lf 3408153) (lf 3408153))) (node (node (lf 12953329821) (lf 117658213859356) (lf 12953329821) (lf 12953329821)) (node (lf 1062962225558880396) (lf 945860934504169484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 70926084186217) (lf 103358119854116) (lf 70926084186217) (lf 70926084186217)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9150422815860589019164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 134153237332004) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 1062957271447273508) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 105564055535640) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 113262180548666) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769369) (lf 76968229961736) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255332411) (lf 134151828045866) (lf 8255332411) (lf 8255332411))) (node (node (lf 1220629) (lf 9663873040) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 963880283500363848) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1098997064119549960) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 107759119597636) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 117659824472088) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 9298167931624653324364) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 9932423188) (lf 16040943787) (lf 16040943787)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 7852499033) (lf 909834889686761540) (lf 7852499033) (lf 7852499033)) (node (lf 139104664576181) (lf 134148204068900) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918813498284261508) (lf 1474723) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 117661166649416) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 294920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 7748515319844572790844) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3691192343) (lf 117657408552976) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 1135030263480287328) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9395535884) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1098987168515031110) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 1008911876090232856) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 105015306608690) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057873101) (lf 7969876226739257507860) (lf 132507057873101) (lf 132507057873101)) (lf 3227955))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 1974465) (lf 12081020974) (lf 1974465) (lf 1974465)) (node (lf 135804250415315) (lf 972888583004946506) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 1098986069003108390) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 16644595832) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109979) (lf 136353267253326) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605901) (lf 972880879511109640) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527037) (lf 12617220156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330573015638421454856) (lf 8265060158517142978576) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 846753702739410956) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 134154915053656) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1080987063388209176) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 129755190755336) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 945837291782946836) (lf 16175194347) (lf 16175194347)) (lf 3522881))) (node (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (node (lf 8929061900174174208146) (lf 15033860192) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901719) (lf 1564776) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710259515480) (lf 1098997064119549990) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3422724115) (lf 981894680869027912) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187741) (lf 864790096179101742) (lf 106115557187741) (lf 106115557187741)) (node (lf 778327) (lf 1062958370958917640) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 111063828348996) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 12482723864) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489772093634) (lf 9150666030031676768320) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044900) (lf 7969939272735994298380) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522841) (lf 9003074076237361938520) (lf 3522841) (lf 3522841))) (node (node (lf 15101075617) (lf 136349911810076) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 105013292859412) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 134148203528228) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 417827) (lf 900818891990171676) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 9932890132) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 12616957988) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995733) (lf 105565330604086) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882121) (lf 16375513183) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130805) (lf 1099008059235991590) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570453523) (lf 1008919572671742019) (lf 5570453523) (lf 5570453523)) (node (lf 106115557138589) (lf 1008906384169500726) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827023) (lf 14093533192) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 13154189380) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 14362001432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 76972794019852) (lf 1925227) (lf 1925227)) (lf 3359007))) (node (node (node (lf 1597579) (lf 3178845) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 9150449837458353291292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241853523) (lf 11409285162) (lf 6241853523) (lf 6241853523)) (node (lf 16846315699) (lf 14496235556) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474035109892) (lf 10469531676) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1107989974220161174) (lf 109964048269376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930377) (lf 882786895388639240) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980599019) (lf 8707755013380910923826) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626131) (lf 1134986279256260624) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564847) (lf 1008918478797406284) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 134148204068872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 118760544075846) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638221) (lf 864791188308672536) (lf 103914654638221) (lf 103914654638221)) (node (lf 14497161414) (lf 9150593980134220103758) (lf 14497161414) (lf 14497161414)) (node (lf 1941613) (lf 93468420816916) (lf 1941613) (lf 1941613)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 8043744272225569259548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852499013) (lf 107764958068804) (lf 7852499013) (lf 7852499013)) (node (lf 1135043461982863588) (lf 882808885621522470) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973579) (lf 12886237248) (lf 1140973579) (lf 1140973579)) (node (lf 67624059232299) (lf 138551887888456) (lf 67624059232299) (lf 67624059232299)) (node (lf 999919527894007962) (lf 11408850952) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792889672658419804) (lf 9002893916859104002108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 9150449851752004452406) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 972854491231862796) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 129755928952906) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 963880277192015896) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 12818645087) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127590605) (lf 7969885233938512265236) (lf 139104127590605) (lf 139104127590605)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11289668611578869858322) (lf 131953073193006) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804116164807) (lf 14094426194) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 13556596774) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 963870386754863158) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227823600260169882) (lf 138552827412566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 891820483057057800) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703804) (lf 972880880585080892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6107144219) (lf 9298167898639304491024) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 9298077853035035983936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 882782498953134092) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 16375513192) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 12080873500) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285601153036) (lf 860285394758287372) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 8707836061681529323540) (lf 16040943791) (lf 16040943791)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 160535408844834) (lf 981883685282988060) (lf 160535408844834) (lf 160535408844834)) (node (lf 1071978770998018190) (lf 1098983322371915796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 1062952873400696868) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 1335363) (lf 11476885643) (lf 11476885643)) (node (lf 16443220149) (lf 123157516910646) (lf 16443220149) (lf 16443220149)) (node (lf 8120967257) (lf 118760074346584) (lf 8120967257) (lf 8120967257)) (node (lf 16712114393) (lf 882798992432857130) (lf 16712114393) (lf 16712114393))) (node (node (lf 14161191059) (lf 1008926174237950042) (lf 14161191059) (lf 14161191059)) (node (lf 864795044787683484) (lf 918839889180065856) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450695200) (lf 15838576648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 945863680062013508) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 16643981336) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745223) (lf 9298167929425630068808) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 882786895388770324) (lf 7315742763) (lf 7315742763)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 8043681221830785957916) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241804357) (lf 909832140035276850) (lf 6241804357) (lf 6241804357)) (node (lf 68727597867123) (lf 16375513124) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112710479093899) (lf 927831143905607708) (lf 112710479093899) (lf 112710479093899)) (node (lf 1581239) (lf 119859653066816) (lf 1581239) (lf 1581239)) (node (lf 136354006221000) (lf 972858889278226440) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 11946131506) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966516703378) (lf 95667175669776) (lf 98966516703378) (lf 98966516703378)) (node (lf 11806492703664705601568) (lf 1135020367875637326) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 81373255860236) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 134153707094086) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413228692) (lf 1008908577555300376) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99740291233317385855918146) (lf 9150593986731289870426) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630988) (lf 7231970434992514236436) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 9150566931048665137180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544200349672228290580) (lf 909835989198389318) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1135041812513980596) (lf 1098981670956531750) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301985295) (lf 13691543628) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648939) (lf 123158993305676) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321755) (lf 11945787400) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792886373586534460) (lf 891816087292264508) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870385950048390) (lf 963869285968166928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 8265123229802647207990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 93467883945996) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 14093615186) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 1008918473160097816) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 105014769303560) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598604) (lf 115458653700116) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277117))) (node (node (node (lf 9740205143287027277828) (lf 3424633) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816485367955) (lf 12483723322) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191327264458147414166) (lf 14496292952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 852006) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 981886984287633466) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860061) (lf 138553095848026) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369933) (lf 107758314094600) (lf 8389369933) (lf 8389369933)) (node (lf 1056879) (lf 1062952873401057340) (lf 1056879) (lf 1056879))) (node (node (lf 85232590957988797898440714) (lf 864776894657298456) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127007486189767) (lf 9150548936441364922432) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 111060070252556) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 115455700992082) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 109961632350236) (lf 6509830161) (lf 6509830161)) (node (lf 130305886822541) (lf 9395757068) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 1062930883168501780) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 8264961085922410414108) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361377491) (lf 1564708) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 972885277557686308) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 1335320) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 105565599039546) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 134153237332072) (lf 8120901657) (lf 8120901657)) (node (lf 8389615731) (lf 11409260586) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161240211) (lf 1117024659922944112) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1135012671294242880) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 118753430536200) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067521) (lf 972885278631592004) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 109963242962968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166948361) (lf 9298140910026889052236) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 81370034765844) (lf 15906726091) (lf 15906726091)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 7896125283639350624284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5570600981) (lf 12819333180) (lf 5570600981) (lf 5570600981)) (node (lf 13724936103172250681444) (lf 1062968266563715108) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 112710479093893) (lf 1134996726765027356) (lf 112710479093893) (lf 112710479093893)) (node (lf 2039989) (lf 138551351017536) (lf 2039989) (lf 2039989)) (node (lf 51133398278219) (lf 1098959680723648520) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 7305793462074738245692) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 1581217) (lf 1008926175378800730) (lf 1581217) (lf 1581217)) (node (lf 1892515) (lf 9002677717688710758412) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 108858631225414) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 270359) (lf 927847081589604376) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 9298240000213807661152) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788191944845590604) (lf 7305793440084505690132) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3506479))) (node (node (node (lf 4764852231) (lf 3260781) (lf 4764852231) (lf 4764852231)) (node (lf 12953444497) (lf 9298167905236374257692) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215151126) (lf 13557555274) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 972885277557686310) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 15033720928) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393259) (lf 117661569302606) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869901) (lf 882808885621522440) (lf 6241869901) (lf 6241869901)) (node (lf 141304224719085) (lf 8707773033276978577468) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054144109948558278664) (lf 9298023783451228373008) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1026932878649893058) (lf 9298167921729048674362) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 7231970430594467725324) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 14496268376) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 1135020364117164056) (lf 1564823) (lf 1564823)) (node (lf 59928551710733) (lf 115461539381256) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 129752305074196) (lf 7584210991) (lf 7584210991)) (lf 3440961))) (node (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 13825900622) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 778332) (lf 1777753) (lf 1777753)) (node (lf 70926621122665) (lf 118753430536230) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 1080969471201927232) (lf 1204243) (lf 1204243)) (node (lf 1423205656064114716) (lf 136355548954736) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 105181121531399715726917660) (lf 13288128520) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105595) (lf 891820484533469252) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 11677319192) (lf 14698127515) (lf 14698127515)) (node (lf 127007083520135) (lf 8855446067257749012544) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 9396092940) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424537) (lf 1098997064119582808) (lf 3424537) (lf 3424537))) (node (node (lf 15100813469) (lf 119857237147676) (lf 15100813469) (lf 15100813469)) (node (lf 129756131049612) (lf 105012756447244) (lf 129756131049612) (lf 129756131049612)) (node (lf 13577380161132323242088) (lf 107756703236132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 7379562406379015110684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 1564710) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 1098986069003108388) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 131952334995480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512784544503578646) (lf 123157785346106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 882782497342062600) (lf 66526426767385) (lf 66526426767385)) (node (lf 8255266875) (lf 8707709977384637136946) (lf 8255266875) (lf 8255266875))) (node (node (lf 15944596496403) (lf 98965710372880) (lf 15944596496403) (lf 15944596496403)) (node (lf 516143) (lf 1008916279774150728) (lf 516143) (lf 516143)) (node (lf 876647) (lf 6980075528) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 1098986069003305028) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386186389) (lf 119858847760408) (lf 103914386186389) (lf 103914386186389)) (node (lf 118760746303684) (lf 9150666036628746534988) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250187) (lf 945837291111497748) (lf 16846250187) (lf 16846250187)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241853461) (lf 13153894463) (lf 6241853461) (lf 6241853461)) (node (lf 139104933028069) (lf 1099008059235991588) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918820095555379338) (lf 1474627) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33539064487979) (lf 119860189937736) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 118753161674760) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 7969876248729490063420) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 119856431841296) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 1135039059573309552) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 972854491231846412) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 115462277578826) (lf 3219847) (lf 3219847))) (node (node (lf 516123) (lf 1080969471201902616) (lf 516123) (lf 516123)) (node (lf 120410282221707) (lf 107764958093380) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127639757) (lf 882786896999645204) (lf 139104127639757) (lf 139104127639757)) (lf 3359031))) (node (node (node (lf 108861718642823) (lf 3441009) (lf 108861718642823) (lf 108861718642823)) (node (lf 1974417) (lf 102266258800686) (lf 1974417) (lf 1974417)) (node (lf 119311441748119) (lf 111063492952138) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130803) (lf 13288128550) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 16912769148) (lf 13892706439) (lf 13892706439)) (node (lf 7010609527555859234970) (lf 138552290541646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398229021) (lf 103360267517960) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975724) (lf 12617318460) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330573015638421438472) (lf 9150503874056812068880) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1026932878448541828) (lf 9150485886046581620800) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 8707709956493916209164) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 852060) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 1117015860944044056) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 134153237331976) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 945837292588253204) (lf 16175194343) (lf 16175194343)) (lf 3547567))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (node (lf 8929061901273685835922) (lf 16107602032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401625) (lf 852063) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164312) (lf 6980075558) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5570207763) (lf 1008916274136809539) (lf 5570207763) (lf 5570207763)) (node (lf 139101174472891) (lf 900818893198131246) (lf 139101174472891) (lf 139101174472891)) (node (lf 778319) (lf 13556596744) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 909834883848290372) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 12885426200) (lf 14698111115) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 9298276011418640646208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960349040712) (lf 9002956940865608237068) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277083) (lf 129749620686940) (lf 3277083) (lf 3277083))) (node (node (lf 1008911880453062800) (lf 138548935098396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12322920488879339946054) (lf 860280997248581652) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200723048) (lf 11408850980) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p34415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145a837c34920dd4176104905c9faf14147eb50038416400a852c0491f65428e0ac8da5906a1dde4388776903b20ec40e47c190e21f026cfcd9f1b494286124808b046d427e2dd85c10a8542760bf8134a137082c35586a504fd426606e80d90059425e27c87230a19376e6ed842b088a11046dd4ddb9bb610e421a8dbc9bb7376c2268f0c9cab1aa43714421869210826cfd0971b3e113472a5097887210d46cd509589ce41e2849c1e305d605940cc509188723c3a847c44d08723c4240fc71b09fa4234209881f1042221c43f8831102e41440db84568f0b1c6c24784e72106079441e81990fbe1e1283cc1f120f142360b686a1082612ea845c6ab05c1392e8348e151b1e10cc70c451189f214426d0cda11c9606346a35089892e123c23e89d8a10f177c2ee8542a10b20d4437c87110dd420e27c81e509ce1432840cdc31e3610b4789507f9bda3c7c21b8f70a0fb1be437f86de884318a4210507b954627f273ac5050cd60dcc2394da59b4a39d421b8e5c88430464210507989f21c8c286900d06612a8e55a82eb154541de0228fc885c70c8c17147af8fa21eba83ac10f084541ce2828501095941c613f802d045605f4172506f8a06141420e426b840e09aa576cae508262bb2836c349021e1082835c6ab05c541a68348d93085e365a834c449086e38c2803c727200d419e1a484209f8301ac426c84d0eab20bc3aa47b19f821ec2832c0c9048d1d262b586110536149c10f87491089418e0f9830520bd0b9619182e4a0c30c8c35582e4a0bf05d40d8505d8b46024c11c505b8a961602799c5eb0bce150a78bc20500ee08a228cc7310a313bd67998f1707263bd2799c399071a3cca5c4c49f17114166245848509122e3282bc3230c36187c1735055840a020411447e7905e1f9a3b7c82f0edd1dc63e88770a0a7344c691843519dd4146247850c881b140406b840c90831cd428b47ab8e561b923b3c1ef0e3e13e42eb831f01920af44188837110e218c3c387b1110a1d9c430904f048e03b407785fd0bfe08842b4805300ee00c42c7854704521eb43d5882f10d61d0c42087a1001e149c10f81410cb6070c37a81610d2a0b92827c5d7063e0324122432f8e2e0cba826c4f90e3e143a825c035042141262a786c10b6d411e2a9858f040a01dc7f58227208b3ee43c85043a0421c94386503d8e6a40f2820c081044d1eee43b87baa07f2b3c2d68af4a07b14040fe8518a077035c07a50398232109214fc31d053d40de3a887e2a0170c648055035806e0d3a819c34500b603841c24f879f0e3c0a818c089078540be0bb8173078540b628285d1005a05c40ed502b8fa640a644387b0a04f072c0ec80f4a04b20cc3c0c87f0f01408e38f84f90baa100c2ff8fc1100d408635386a50a85407e26a8acc8187166c2f740bf817e004c061501d81120f1280cd01d1e12406477e501da03a0f441e78d78a03b3d1c1ee8d6ea0371aa4372501987ae0f3c6b046e98a0e0384374501781120f1a80acce91a1e0f746505013a0263c241ed8d78a0270f641ef8d60a02335d47b083dd1e09403e27c81f12016143c806c7db107320ec41c500b83e20cca804c3230d66401e2ee870ca00b140c19186b50e19400e314811904f506d630c85430cc219320d9c1b3038a06d2109c54d042540062b6805906d53ffe1088ffd80d221e63c9875190f21d427fdc6ab0e193fe639386de9fef08447fac51d1fe721543ca4ff1902a221c3b94fef8d7e0f7c2db4fed8e761f827f5c201007608527f4c58d0b653f9e2c785b29fcb02e40ce81a303b53f8e1a785b71fc31f9442ac86b10a91d163f387451fbf1e641084fdd831e029a3fbc7f710ee1e427edc6270d6a09f27ecc55704293f5e337814d08e13f563cb876d90b61db27e9c18f07be02a27e8c6811f9f1dec41d8872826b1aa4264412f826a00540974fc9810e02e22dcc5010a3116d61a38fc88a3b16e428e85b49f9b3ef40954fcb8b1a0f4c2db4fc98b46024c1e24fc78a3e15fa7e2c12b00463ef407980b89f7b042c08481da8f3b3ef43ce46e98bda10321acc34306b11b9e37386f70dd13f0e02e802c9f2f082c1458f968f4b141c20647498e921e927dac7a30fe720bc3f947a79f6a1e9a7e0c88710b91fae43b87f686bf0d0c1af473b8e761faa7dfc7eb1f7b21dc4234fbb87de38b27d9c3431f653ee643b87a69023008c09947418e822042424c56706d11cfe39f88488fdb1cfc3f6435d86860d723fec7fd0f593ede3fb8fb590ee21423cfc8790f3d3ece2af835e9f63043409947fd8e8a1ff27d7c7190cf93eb643b879c8f7b1ef47d5c86b0f553ea62b485809f4f043c0994fa5906e3e8e43187668ba3051c0a5802c8b9b174429585cc9f4305240a2802c9f3f1aa40bb84c88e9b0324077433186320cc23a5c5d70e3e13ec06481ef0a1e20c441b874d0e96207c3b38861097a03b41eb85fc8ca30a0c086827a8c971944296864a9f3b1244247847913b53e6e55784cf15613e661ec8d0a9f2f043430f827a9f2b071c0e681b09f2705cc0bb83c69d730f7475c4f918392073c0d84cf987160e641ca8cf8842308041084f8f8dfa1bdc0ba82e29f0b011c7c24f8d808a04ca7c5c42908763772694cf891f1600c401a8d289f173e24652803b19353e260198039007e32727c3c3dd07b236027c2c3eb06bd) (ReplayFast.packedGroup 6 0x65a8aac1f72229066e198819b22a71e0c3ed5151819603b28a7c5ad2021453640a88310a21452e3118670a05b02c4816514982e205cc0165147827a05728a2c1770361450e72a81af22831874836513f9f461e22404c821101144f60ba9060a277157c326474b82da1a843a551398df21bfc37251378ec2216289ac7290d561b92899c6670e1944c61d6912f8bb61002896c6230e1944ae2ed8244a25307d482f51278b02449639f8792a2471f6c41c8510a24300f4053511f8d660b9288ec6ff08e1446e39c87910421404606485d720214466178832ea16b42d407651178e0a093a88ac7310a2d444e2cc8234a223157c1ae46cd8e2e0cc4366910f90b61f52886c72921c5442e03280ee8eb71cfc3ad510983e602d481d50c983e2432285fd0bf0bf9441e0f78065093614446d2815ca1a3175c868510587561002881c04706b1434639090d0a2031ca441250ff8eee1d920dec1bd21e143a628290e8a1fb3e9428844bd8d420eb425e50fb819e100a266c6b5099943e60918158a1ef19740a18458a1eb032c20183930bfd43ce06490f18662433407650ef8d5e05e413a82e6a1a34344876d0c10bf9435e2d6871309ea059c34c83ad0d9a435c25e50eb8302132a874c66f0e19439e2f18606a1cb15741ab50e383ee145a870c1770995437e2ea8400a1bb10e478050db839e03d286cc16709c21a6425e50d78fa2220a86ac553214e434e7f985b6904b07ec28b477d876e1ba2377c1810d6a132a300c1570efa20922fdc6010dde17ea868c1e3219f1c8419850cd8ed21f6a865c723066143263918331201a143a863c8610bfd431604480c0a04b066c812850ea1871aa426550c18fba219a3c0c7810ee942fe85b8510a17b1dec3ed50bb882612ea85cc50f216f20e4432500fa01e03ba85ac8070ec542ce2ed8246a1631a6425d50af87a2384a846c85b1065420685490719f4a03ba832c0b503591ebe3d7878ca0a31d1c4185041870a0e8a81ac08b01261e923c5c7430f15404e0e18842a02303b42fe900f8ed6219a803c5e10c0d3ffe1b684729fdf032c0774fe58e2a13b42864fe3823218a413e4fd98d96153c366476786461d9a7e9c20b20e13f160228fc4911b01147f2488b86763f8a3a5c4d10e95207e32b881e8e93080c3a44889806a3ffa443cddb2101221638d905090ff00e47e9487d8a9e3fba43dc319201d21de809901090e313ec846486b8d4e401a434c31f20c921062808840865f0c641974863867640d2424c591208120ee19e8848905f00fc7ec48238aae0842109c2010425099e1038266841b0804106433386320cca122c31f048908961028224845308141144227840a089a3efc1ed0e99143e27c850e86cb0cf41b2436b867a0daa150c31d0541087e101821e843b080c10e421b8406086a123c31f048d0ece19f83b2841f0804107426d840e09b2134c20704d10cb618c832c86570c64195434f86760d3a1b3c33d06cd0da619e8368882b0d0420a44bd89f612f2200c4ff08011e1e3ef87868fbb1f7c3ee47c78fbe1f1a3dcc7df0f711df63ef877c8ed71f7c3b541c39076070a3c1c83b0f05201641d8804901b20ec40647d19076208a3b4c83b0ed11dee41d877a801f1f44007479b8fa21e6a3b0c7d10ec11d5e3e887568e8720bc3a1482b905e20aa3afc82f0ebd218643188609017218c40547b590c61ed240cc8711031216e43f887c904321fc410481390fe204a401c87f10051e3e443878e8e8f221c3a34815910e2052403c887100d1f2644387c88f7f221c3df416f90b605ba422c85b10d120a642d88288f9f216c3e746a390d61a8a3fdc86b0ff51f3643587cc8ebb21ac3ae452790ee149a39cc8770e711bd644686f49087222c37a483f91121bd23c7c8850de91a8e43d86a28a4f20fc293478d908a149a3c5c8430a4d070e3c681c28f131e2c0e147878f1e070a3bfc78903851d1e3c381c282df1dfc0b7400f8e8e003a3a1c743001d1cf639e800e8e731ce400750ad87f60f1a10ac2010a9e0852855c04906bd0b3618d82cc897713ec25d445789fa115a22ac4fd08a9116627e845887ff13fc1ff440389fe100a1d8c33f07610ed619f83b4875f0cfc1d7450d89f21432285c4f90a153e2e2218f8aa1430824850509d8a06427284bc1f1212d422e191908a826b140c09a45198a021462835c32320d5418e05a9062a0eb0d2483a50a983de4132805c723201541562c89054a05f0d1c8175031868e40c281cc6292071405e1a39016a14f154c7f54fdb84163f6a80ec3472039400619e9000849f0c9c1274233841208ca11bc209046d08d610482349f0b0d1c7c2435b86860d6a262c50309890d5e1a1835687930d1c1e443c3868e0f0a1e0c3470781194610586508817141c20544098a0e1022207c507081d0a9e19282a6883b0d2420e42e786460b9a170c32305c10b7e19182de8473082411c4277841609da13dc20b04f510961a48424883f0d2420f4383868a0e0a23ac50508e911ce282847288e31414238427f841609fa13cc20b04f109f6105827c8477082411d4385868a0e121c0c34507010df61a2837c86ff0d141bf43c5868e0f121e3c347078d108e1a4842288db1414236446f8a0a11ba266c5030999132628184c8898f140c26344cb8a06132a7c9c3471f25145628085148a27140428945178a02)) (q (ReplayFast.packedGroup 6 0xc8c18b80fd0892110c94b82bf04ce09b414c829b0a4614843048225045208fc03e8bc5056e26c461486bd1856048c17981e906661f5c3ed877710de070c0ae867d178e0e642c04c2b86460c8409282f1135930a617b8123136526c635b82f70246062c5e089b0978b30a415b8bc50c8d30a62ad8c92978b1adc17b812303162f144d84bff98624afc5ff8437089a11242218c290ab2010c191832118ba30ac2c683cf04221e5442a85b714de318e1768a7098534a4c6144c2b993232346488c2b0c3a1a3c961926298bb30a4930926318c6317429585390d1e1932961c52b0c994b06347864a97ff48745ff52bf86464af615f8a6e90eb1f7443a52bb857619cc2c052b98e3a4ade33e8875256b1f7419949b1983e0c8c18b83210532070c3ed89ad13624ace38e8332954b0bc455252b1821e04b2957c52b255b14e432352ab9f5a0872954c015004602f2953c01b017902ee00a802301754a9600a92a380460302950c323064a187c1428278a5370c8c192929aa4df14b4937526386460c9c931529f98ce10d4642529d80a601aa94ac323064a4a5494dc28323114a660f3871920214a56602929518814a5e90e8c24a52b48ac21b8c66a49b0fb4926529386460c9c2cc9262a523163c43e528f896e0ed2928d25124294a367f985b2a48f16cc9238858a51701a4426857ea097154c82552038e161bf4901528997ca49845f652878ace15fa942c75f2429495e01f925717954a0e30e9066a5031b14924527f871a314293ec043006e2f3293dc1a9018149e629c823a989314c42e74c1b8eaa49b2609cc1b0a9a152c6094c1b9892156460d505b8f821dfa40dc39920b5202e405881aa4ef041c39c52758a5214c42e55273827e470c7e7cfcf02b149c62cb901ca4df14e42e7526d80aa01aa324c5390c9149ae01e834f0fd24852934c011003a04c2933c6dd0c9d4996892857c8b5716ac2935263810e08ea85ac077014520ee01b83930f321f9c43183dd079e159c1c980550f221e643c9873b0eaa1cfc41d806b00d215fc0f380cb0be642d2930c323064e497e2d180930475497601a8212a4b744942bf52598b1e149a92bc03500662ff292ad06724a700541af51a38f7e468a928cc75031e3012893c54d224e084a64bc557192d493e3a18798a49b165c80b524b8aba0d7a924c55304223fcc7e552478f360842922c5b3248721643cd820ea483454c0cc523f80f248f63cc875f014d0d962b38364a47702042c883b4a47301e4053523785de2a5a91ac7c50ef60562919c7972463211431b522f87de0d7a916c61d0c8d48ae191832524530464314827ea44f011c1af522590aa16c2911c20d2443483c051521f87de0d6a90ec323064e482290dc323064e444a90cc61f04f1485e89b80a6a42b01dc0535213857e48462c78f16a41f1d743ca520d864a0c84905c68f057548260438232a40f19cc15d52058726159c02a836aa407181c900c327064209828ffc45b20d947f60878130a3f71b7418851f98c3a41d28fbc5d70bf9474e24591d2a3eb2c341768b08a1e31c840f690f0a3e71f7437a51f18a660e048f7c41b08e944b6313912ca3db00fc106512f819e44ba8c6c1ef0196463428851eb816a47a60f981b0a3cf01ac43cc87904213f0e0ed81131f8547960c086b50991423638a908ca3c70344069802ca3c31ca428b50cda19a0cca8efc1fd1081477633682a6875b13441d68f42a3b707dc2dc51d983f616e28ebc7dd201545460f79150a3ab07bc28851d3827e195c22b51d18f361e328e7c2630c5a0a523e3c7c7107941662ea85fca07f40fc57842a1827a19641504b899712277c4e4848713b12e2682c8b89175947365798ac1093e262a8e3c48f091a272a8e2d1c5238d472e8e58aef09aa27fa8e5c4d309da27da8e2c49b238947260a68474a38f471c5c5849d138d471e24184851395471624c848113b5470e32b867ca38304f409f8a8c8227045c08981daa37f16b457d4a5189d213ac2688a50969304f409f8b48a37b05d418081aaa3770c8c0ba81daa37305d417251b783e602d406980f4877b05dc1de84caa36b01948a35161846e17948b051b38bda03842075181828646028d8c1a51f7946be0248130a35b021c8d5516ba2d60d3a8d5c599046d44f6182913ca19707c486551a982ea41aa8d3c1f720bd46960f6904f0e4240a48d1c7d3066546860e790a105c9467e0f08713013a453a8cecfa501d9466e0a1865d03861f1414f513fa27e03b2828c4f9090a04fc8288510a31f463c0bd8276a333156c324519780a6087a8cac06502b9463e801918f04f1464e2d082389fb709f47ed86290991464637f86690cde41b4264518f8c4e13228c6c4012317202c41b518589ca07ac8c25189821a09da8c3c14d08e54616248908d8a1a4234365518382ea06ba8c0c65d053d45fe1df817f099545e61db91788f031e040ca517d8f0e203a8bdc1430cba404a8bcc6f70df645de26581cf0f4945d63bb877e8f17014c2b4878aa2e7011405c5171839e132a8b7c16905991fa63b087e8a2db08a402987ad8e861eb28b5c58122d31cfc3f151679f2203d2774cee91b66113475f51658eee458e3eb8332a2c3168c3d2515f824634ba8aec52b0a721932875c2370466168c875515b84be17328acc819106942d685a8400a2af1c0430341978246) (q (ReplayFast.packedGroup 6 0x7b481552c3890e4b0a951c711254520ee2a8883aa30b1c548c251b583ce46d2879c1ed21e5207e241881e93bf42244ef519d83de46728a6c48322993fee1918ffaa263033c89844bd82da12f2442c4f9110948362ac936c981f010c60751ef8cce47ba88cc29124193e7e0f19118908307e44204849840a2122417c201105d140e2818f9ea6db010c1a748f18ace15a472f48a9a6da22a447882eb116d22a617682f111514db647588f905de22aa9b5c20b041237f61888df7862a05d41734d8d9bfa36342268df6a613152c98450c5808e0fac862536980ee163c11353678a8214fc2e8802d06ea11ca9b2c1f322cd461e3379186a6c7187c142864ca547123c95153618cb20a7a9afc17709914d760fb8514882f1ab420b535b80ba0dfa9acc1cd038e06b220bc177082e13228f8c01d028e47c29abc59b07914d5638587050a0a052c239935380b6076a815c32b205621a29a8c13103594d2e0f980d303b5339e223844d1bd521e6673887926960e4c783487990f233a2673d35110f2339a9a8d34b1de54d3e797838b1ecd4d362b4821ca6970e641c68f2a90f334341c58cf680cf21e40335349a25a09f2283c50701ae076a9a3c1e902b14d160f181ed03d2246a99cc48326713e76502812313292eb620984db1bb9277e7ce89df1f3a11fc5d650f58baa032c3ed87d90ed2203443090f501dd4d0e2f28542a2f30edc8bc8517038a072426587010f494676064919d215121ee391887aa683032c2ea8402a67f021c11c533d8df61c0436f533b8e4a1a4a99cc71b23854cde20f852d24a54cd6307826aa29b1c6c0f5914d23a54cce14783350dba0c52998c55f244d4c962ad859926494cbe8e1932d902a21b2822c201105e4114424532b874612aa644c44b19114ca63f98798a64f496c10853258dba17223f2c7e5264721542d7532185064b6298fcfad0e9d4c76141810d263701140985319810e08da933c55b24cd41ce3479072a62f00d402991e6a5974c5c96589a0a62f120c24e899ca62b156c326521f8aba011c90f5313808e0d7292cc2050a8e4962988c159217a0cc2987c023002604b2986c05311114c2e1278260a6130e644315307851a04ba982c5690afd4c0e19a828d06294c062cc8238a5ff07c43918333201a425a3f4c7e9069d4bf62188c88a2fb45f420050fd819607bc87e80eea5f7043413e52f98b32172285bd0b70bf94bde2a68feaa5eb0afc82a52f38c3e0434145827ca5e321bc41f436980b215b41b4522f808e157491752ef8a5a0d7a976d0850d01015e02b8738989314a462452eb964e282426a8b24a5d30fbc85252e78aba42aa972c33506254b8e04985a307914b8630f827ca5bf006c05c52dd8a560d7a96dc2a705754b660868130a5af1b9414786dea257033c89552d587aa063c51b52d38a5642aa968c75d0ea5431e8638332a59f42dc2ff50c7a18e1f62966c87900dd4b2e2458b30a593141428192c6a0df187483752c7821e107a81cc34920714b1619a82ba837b165c1e0419b89ea02740f0871305e206f40cd52c38cae04fc38e83330fae1ddc40c886f02ba11641c98680a57f1ad40c082e4a57b0bc417789aca54713e42728633110a421433e5297860641aa7fdc7271ff545a68b4857ea527044c83350db838a436a947c72f1049498e02c821ca4c301e41ea928ea3f714e411c4fdf8ebe3f7a7fbc6bf1fed47260248c9119553c5e3828606993f16642e74c998b32172a64ac5970789324621c8d10991f168c1e34c8d856e12ca62ec4331ec5041603c83d7014501d61a0810500ea1ce2626c56900a6087261ec0790b1a30f2625c567072601541b44c478ad2465a622c5670726160261ec3d7076530b62c78211208a3c5a615c3dd069d30a633791c88f9b084417b87cd0f29308e18291a6981f00ec01a8c9e9817041c1368beb0421300e02292a302652ffe3cf8792977f1c8c28749b18e3a0cc443a867c918b0c8c190828f23f505be0b788c518062efc4d84bf78aae183c108826b17d71eec3c849b1988a26c4626844b188d2efe601843f188d2316462816e950b1a3c52fc28f0c9527ae3a387d2918b231460684470876303c60589b1864a0c843d648c5864a0c842248443089a325464787ad851e482a290c1e30335099e2ac8043042105be0b78c368477156c327416f82de2fac5f0844917ed086660f820306460c9c10c82170f1a1ce42c3818b80e208ea0b7cc17252a14840b79295185a0c8c90e92bd184505be601803f185a2efc14a89eb0f5a312c2a982110f221e643cb87951f721eec3b7885517fe1f3c07e8c1f062e0afc2c7818b04da099c11282290d7a1aec3088299048208fc03e88431856070c0ef816e8f5b03f401f8c1f04060c8c19283272526308c15f89b1118a2a1452f8c3d042e02043d6905493d7300c19181cb03a21adc6148c4b2526308c62381af057e06444f54c29807e2efc2a982110f221e5c3ca8fb90f761f3c42a818b17ff48746114bc782aa01aa0c5c0fd183e0c5c15f858f044a08a413682f505ee099c2d88241047e01f430886150e42062c14c90128a432ffc14a8c310a4230125e2c00b04d926c62ad83ed05e7165c2e7416f857e1f3c17981e90e2e0ccc3ed87d303861e3c081807d0d3205ba290c0430ab208443c9873f0f2e1f3c3cc876f0f221eec7dc862d183e) (ReplayFast.packedGroup 6 0x56e24f815a80b3016410f415b80ca056a73ace750a854f6e38e93daa94321d48e1492b83d2077c495549f83e21442a4ec38108e92d465a8802ca937046421153b98cb24ee2a4cc1c50a2d525e1bd805ea8c3125ca3054959e063d6c1e78f40a9270dc402f5491a24a083aa47c38b250d4f6e3888b7aa7631c2c3848705054e076c9d88b518e161c2408893da8a6b0d1429a4a2394462d441778b7aa91b116c1d1548b8ade0e12a44c36d0959521e30f827a8a6b0d1c29a80d708152dde38d871d16ed4ee638e93b8a90b034c02f54839a123c9c1c98f58a90307c40f281eb12dd51fea3f83950736335aa3fcec3072e33824e5cee71d7e0e6466e49c7938e11f44e5547d9a123c0c1cc8f58a8ef461c5c454198ade0df20a4c14900bd47162949476971347145c4434986925062a3dc9bd03be288aa3ccf031e9a10bc7ab453b821a14ea9f1cb7716ba15ec9f154778a5617ba29dc53b23c513d627a84e1172914fe2a893848a7714fc13d45358a6a14eaa3ac59b07891b3e0f186cea8e73cdc1c68f1ca8e3021404181daa8df011c05c546d80b60e0277ac65706c63bd422c546b8b3a08daa34c08f03b5519e0ce80c0a8cb09f415354638022006c0605461892212545c6545f829a507c153545d808a516e060802302595166388849d09d21432a2bc497288151562e2933ca8a704dc153545189d2134c592544f9ab219faa26c59d04694d8640e87daa1f31c440ef8497024618cca1f488583be43e23e2c7010df61b8a3c2d0a30376048c3c2477ba6c21f143df88390ef621b44428159089619f2a25c20b054d5126248848d1301511e46688cb0a85511600f8380865f078c178832f10ea3b5aa21c5330a7217ba0ccc1df03320cc2a20c12303d20bc4279832f03331f5c3ed87770f060662a1fc13d0cb23f3aa1ec9e705d629ba9e4c17d046d1dfe9e4877ea8770acc53f54398e021c141399433a8660a9aa0bd417131e12445795437827a428a29dc53b0bdd50d625391d8a8670734173543183d64a8aa17c5930b9150b62ce9318833306640ac542b8b26172a7fec0351ffa49729a1c5e9268550a613882e2a84f27ec1788af89daf1c44319867c9d8b11ec4c34d5f9dae357c76246cf89e21c6431985ad05e21b3c887d10f06615096a128ac5092a263aa12c49709262602a11c57b01495086022812c86930d241a2846ca83f082c1a486290a85226e44b889b0a85237646d88dd0a85428e24881eb0246428c841541d88f6124c572541ba7fe25e2a0cc5d108e5505e24b848f13151a0e30e864c8cff1a0c376867ea82b138c2728ad49013022c11b44bd897a2024898541385e227e2a08c1eb254618cc37891849f9f3f3c33e540f8e361442a06c09d13dd502e011801d01c514662508518a8133a641cc8e8ca80f07f48f054058a4e1d3a0a1c14308ad500e24c85f6a803048c50953ff8246279a3bac7110eea1dec42d88730d921bc433e45f78af617da9fecca11aee0e646b053fb8fe6498a9fcc71509ca14329fbc41308ad4fd627682f120f1371e6de8dc7071637929a8c02302e64d429a7d34f1e151d4609e93608e7b1d4439e53f3899613140bd9066a7e313ac5cf53ef8cae11629f6c71f0a214fae09e81588a171c7c285478183be1e040ac4ef58382100a67ccef519f14fa665e8e13073238aa9f3c567224d4f967de814ea7c72de42fb8b42a7c315ec5a353df893612745af4a8d8cb22a32966c03525994f761b685eea2eb45d40ac53db822a076a9d9c0d7010a022428393b308151ae635c878ea7b306040bc8422a7af00d492e839300aa3ff2955d2ab0f214f566878f6507263cb29e9c49b23a93cee6928f21071a3cea9e8c3050dc91d160218744a44b48943ca52638ada498a9e7c11527614f3698f8c4ca797044c21147458e8a48323fbc03b1fbe42d21dac03b1fbe000a0dbc7f70769057e01f821082b7057c0db815a833306ec0cc53c98f824d829e3c30101814ea604293a8a5db1c6c97653c5a76e27842488bb4a78727042488b78a78306041734fd18cb23f448da53bf80a64e129dec569189a1e763ce857ea777129c15d53b9866221d434053b7892e123c4ee53b58cb24a8a67ccd1919f233b29d9c05d08c60e0a9d8c2d104f9471e24891c6a75f37046738df0a75b196409e9012a7571c6c0f5849d0a214b7e00892dea753068405c53a7879e218a9c6c04527191fce3d187f320014e961eb8400a74707c49c853a1810a068406045f78e3217da9cfc03319754e560f49394a73b2a0c2d68a74a737428c28853998b5a2ada9cbc36308b14e5624e9390a727043413d4ef987260e6477c53918e46448c865538f909a01a29c6c1a902564e2e01180b8a29b453453c538982261092976c49925da14429c3c75f020902a634784b2814b196434040038152000c0525385806e01a481bd03710c54e0e8428510a5e34bc434045f78cb217dc3408d5990de217a6abcd59079e355a6afc3d11abd4e0604380bca6ff2b5454d82ed15514df6088827aa6f70b948dc817d01814de60298c4d26ef4c7c034537583e606aa9b9c60f01fa09b28b4d169069d4dc600580a6a6df03f499a536d90da19f2033c03500cd49162a992449817185c6055293a0de4a4a939c48b24e5466e27e919aa0a307ac82850ad8b3642b2445c55111154d9e3339366a057)))) (q (q (ReplayFast.packedGroup 6 0x126489154c3a25644bc40687b6a983181c130524f8e5e16e2876c72121da0cb2511d24f0419286e50d8a22903f133c40f549b8ab2526a9edc71b27b5473635591cc9257079c4954b778e322dda87dc5db21f547c633391f0a86b1cbca1a545f8d5243828f7c14723dd0ef635883bca3530c148d44fc3868a3f0a8bec4ff22f9143638d850ca44700ec9114ef388f212444c34a9b95522a6c4f8438fa8be3f5a1c4c3891de60e3c7834389872a0e247954ebf9d7e1d1470454bf9ae63d041e88f02a97b389c6b98e951b2a3d62a5dc8871bb6110c2148de0a97341741f954b7879a35baa44c4391ac537c67b984371be1364e6c994891b31364e21a844d1b2552d60f192b4a96707ec81d54ad824636c285bc71f216e142a3d7c5910f5e212285cc71f217217f295ad4ad169d219e39081e9256a219aa3fcc2909593b1624a8ec48bf317e455849cba8fe272a06ac0d501e9433ea5690cea9634714a1554af8c8212ca961c1e9258552b686094a4a95710b421f8f70a953111421e842b1bb927264e48ab2a13b427464a4d15888e10bc68a537780a64ddaa53c55d285515562aa8e3ca93715442a58e3a996f15342a985591e4132b6a4d8ca7195a10d465b549ba936113421b8d14a93733d421c8ceaa91310dc71954819c2a363c21c8e1ea8f7014c03354618c8a18f48435437a20621e2a04d409198d4b5e66d8edf07323aea0ccc19925ad5076029941ca847014c7fe541d8aa622225a8c20b16a1500e02a80531cc54fc6314949aa44701dc91153e3807e329a9efc55304214f2e01f9248a79301540298e5ea56f4f2455349c7a83a271a5abcb57256d4f264f782eb15314b5e38086fb25ad473618182e4973747345cd53c383d22d3a529d3c3092e294a95bd48128f5473624b89ce95370bac54d467f8e3a19fc19951c78226107a4e4c9c913f5459e00b8025018142fe9f6857b259d42260f980f4a10715ec2ff4b8b83f603d24e3c9c7092e11fc5c547098e161c249e54da99bba10d46df4d958a9a1fda5ccd1c723992d3e39083328e8b15643a24a53891e26f2512d1232015285e086812c92e351848e389bc91cf1c7c85f41998332097c129825b0b260adc1558971061a239c2e589c1816a26d686d91ea92e3164c880897114a644044da89c116fa2d1c5138b790e3e50da4dac5a70ba626d4a40871b142e42fc4df4a17936a1c6ca4085a70ba6285a4dad101156125c62d385d3144a25c44e093df16f125c64b889b4944b169c2e98a2513822df45138b790e3e077c85f4a258b4e174c4da85d3144a07ac38d8a17a17e285a512c5d327c5285e5a29437144926d64df89b5134e500c4de4971893a127c5ae419783be065a0ccc199061a07cc4b880b522cd25c612f81990b26172c473c7010df60c3432286e28bf3239c4fc41998bf2066412d94a704a6097c2c982b712e241ec50b8a5388ee0e9c9c189de942f4e8c5794a158ad2449a2fcc5f90332096ca538b5704be169c2e982b7142e1f6443091c714a527261758aa091cf0bac54f45f98332096ca538b5704be0adc50b87db10722e6457945358e3a196495b41998bf2096ca538b571392097c12985930556066423b83a7270642220ccc5930a6a25c411a871d06661f6c41c87d710de1ddc2e383cb01ca1c0437d819907520e9c1f783e90ade4e0c86d85ef0996239c371828d169e285484b4b4f93f2262c0918d331bd236a46ca86350fed239e316863d0cfa470c9a1865911cd06664b8871d06661f6c41c87d710de1ddc9e482e90332425c38e86730b261c04256938307460fbc1f490db0996285650a86590cfa2d3c8418968969f04f42258158833319cc2c98701095a4e0c1d183ef07d2436c26589f91316048c0cc934709b604f45a753c98e3a19cc38087c50c5a19f42568659151e425c50a93c921b6132c26483e929194f261f783ed0746116c2624a15a106133c50a53b7a7060e8a4b8c5930e021bec1818bbf050a1b8a2fcc71d04b6529c5ab83330ce6097c38e94a70b4e174c3ec88610bf20aac4b85093815a02cc7d049718fb620e412f871d04b6529c5ab851112e12efe84593c920d525c63eb886f2951066638e819912e129660e381d501e9272612f82b7294e096c2d385d316ae272452c8bbe97331c8c2884a598fb221845cc8a530e4617f49f88a58977f2d5c50b4b998fb61f6441c8861177e294ea528bb4942f0ccc3908af69393529c129825f0b26172c8e2855d056e294ca53825f0b26172c2d382ab04b62d5c38e942305d20cc43ec8861056e097c2e98a170bf34edc8e394610bf215ec4e44a1784be096c5ab94230e3a0ba419887d910c21f5c43785d3142e2e624d7c2eb12f925c641c87830a1a26bc8498970a84719143e24b998fb620e43eb886f0e3a1434a544a53874652241d44a178e3a285c9d18a530bf215ec2788b8494a713c45cc4a17a7461c7450b8a312846294aa54c71d151e2b04a118af0a94f1bec41254a58e4217f250cc123130125ce4b9875114312d5ea4081e903c625c250dcb5705da0bc450d4b5796ae0bac52b53dd8d32059c27084ba96b309fc14a483387ce200c4194a1d96b20bb41788a1c96b3296c1758b58a70715bc9ee53398e36120c9c19338a04b07bc812508d8c66123c272908ca04b0274275902490eb507467c467f90ea19faa51c49f2369) (ReplayFast.packedGroup 6 0x11346e855fb83f6493aafcc5930b2a1c321c7c3730cde0e3aafbc61d0c9d5006a0089a2abeb3d746e88f411c4e411474a55f39d760f6c6ad46498a561922af8c1191fad57be39791daa937051caf14ee98c3a108a65bccb7293638742a38e1a9b6b18e431f85429b5f3ba4af78daf088236d2af7c443088a3b1aaf6cdc3087a36fa6f9d5ed1bce11046f955ed888611347be4d7da41e35f421a8d84abd708dc11995e98b420b8aaf3c291025d57962b886630709569ead38d76abc7198c23855e18df20a9a938c3ed24e1577e03c80a2abbb035c06883c488370d141b981470835576e307826c883711c420d8542abb3152c2b49168ab47042cad14bc5857e2f1411455d783ca135428755d58e5e128c8ec540f83de503a405c657091604fc2ea80cb0802202c22b55d386da5592a06d40d1271574604985a3046d573ea928422ab9b54dc9024c1b98361e62ae5c3df1d5d5726273887aa0b704f482d8750a023078404e9010a42716dc3d39054a26714ac29c864ea20b484c7dc8791214d41663ed880d0baa032c88280cb0fb61f643b4886101da416404b85a707ed14162829132ab8f44b413f55c5829a19bc153446b88d60e12ae1cfbd02615706168827ea76707ec044840d0df61c2c2f493b323b156fe0f981aea9f31c643eb87d910de2184a7c8680ab7b0c7409e8786ab771c5c0b384e10a4150a63579428ab7314a4299864eab6f05dca2f901b035e06c4adac3ed2a9d51a6119808b28d156ce24d8510ab63175c967c71f259e5402ad4d5a91af556bea938b2aab5b07a48b2553b820e54eaad5c54d041d42be8578e22ab533c2c1ee8f68ab4f3c1c1ee8f64ab4b165c1e355a38dfe0b8a9f2d3e503b5568629e852f0b9d567e37f8474ab3b0fcca7583fa8aab152c2aa559b87ba38b2907c429088235fa04fc03b0422483c04f51bfa37e2bdaaccc209049d565e8a481aaab2b00e40c680a6a51b154c94690a6a70f4e1c3cc492383d207b449151d5893a1c6c8ea55938b1e16daac8d1372429563e10280770e7144962a6925d224a3112955d2ab04214036a80900d169d56360bb86ed83ee06ba375c4d910e112ee37686eb0826115c25d958b9042205aac4c3270bd61c32ac3c5c50c0d5616aac855f0a2a144c0e2872f245a132437b851282f705fc0bd557faafe181aac1c6dd0b9d1b2688786c8ab031ab41a384caaaff1cb43938646aad712cc256836d2ad555f60fd8514aaf70e74ab8556baad6103aabcc35f203155de0c086b505c555d60e58516aae7157c7c255718abe0d5aaaec5e906f2103a1a3c3470ab655727ffc6fb0df23ffa0bdc17b005955be0f9903aaadb102420587052ad7075423a51718812102c3809170899b060426655698e52526486146ad8d5a1ac42a155678bc21e92ab2c0d7081d558e024835caac3005c014812caabf1cbc289555d8b2e150a5d5c6030e192e8e27f84fb09fa13e45d5836d1745556e39491d8aab31ca428955578e5a181aaaac72d2aa7198c3495551803a04b2994d32906c9553e04480450179553604480bcaa97128481e43b189fe13ec1d85549803a419aaa3c73b06cd551604180890f490ebe27f84fb0b1a0eba1b2c4ff09fa0d921d8c0790761550e1f780be9ceb0d0c1a88e74aa831cec902553f8e62144aa9ec731200d105602a836682d3185c20a407d9f7201f411481690e7154ee30b826aaa7300c403455378fea40d63cd925c8f5f178481a91aa8eff08143d740f981f603e407e877eaa6b18e431f9342aa670c94332870c9fa3127c7e84c8f8126323aa98c30d0dcd54be39885e10a2e0724207552d802e009405e519385ae464aa95d12d04f154a659195278c662a02a92c6250c421c32a91c6670e1a189423a4e1588623852a90c4351c61547e223844d1b2d54762b4879caa37186c30c870caa3307b4a50c71d29420ccaa8bc6ab05cd545634c84d90d8d544e0938129213142ce06790b2944b1c8c51251d58fb620e48ea4ff1824611fc0ac8ff108ad28960f88a24aa23198432f8542aa1f0ccc0e087d70eee4652a86c1ed22ca46d2a85c72303de45940ac55098b324cfa866c1ed2199541e32b848b0d013ffe1b68fff03aa103a866d0cd01dd541609f86570e3a0ccc3eb8777103221bc9a391d3087219f29f7c13f09164fbaa81c4a106da0e9aa71c26101c217b4a71519583ce465285ed0bd169d540638f91d4a9ff1c9436f54fd86da46caa7dc097035553e637985fea9ef07cc0d654f58c724cea037c1ad012e05ba036c66308e50006037800100d953ce18091b8a9e31cbca77c4a70a2553b609480b7036553ae2cb83c8a9d30df4a0c94e78ae21c32a72c3f707e6217e2ae835c890f121c42f4f73885e111c7b954e38dd24174127544f8af6513c77a5117a22e0a9aa70c52906b9537e02d837ea9bb45548ef8260a9b707b4198508383da1c8487a83308f63175c2fe87b1048d3bd638c908290bf175438c857b0bfe217c43288191de953664378764a9af43340764fd5807e08447ea8124a9ab07b433f4ef5901a3bd2956c55b255a1722a69c61d083953463198ab69be337c479154458a6e5112a67c5d5219d53362ea90ec919b032c87848cb9196233401654cb8a5214c42e454c986fa0e0c02d87a498c729bc6318a82a98f01241ac54c58b2a172285fc719217d448e38e81f12016)) (q (ReplayFast.packedGroup 6 0x82cae288d304ba231c39190cb05621f4c3cf88da859b17c400b80250172224445288491a86027446785c5251a393214cc2c11122032446b84f903ca082c10488492116230c0b282230d6e08f446c82610e3e0abc81288c105320b3486a87b0859b0abc46088490e561c7c16085d7019213e410582092116230c18f85410a5e14f429b952d059a17f609e889a859b1c7c27c8747038621743e585fd059a169c34a86e485330b04064831f0416350c6a88299227d23a647488490582096c12e8891114a235c46c904f0bae1c7c3db902910722174aeb85fd11aa169c3d5c6a90f5523a610582091092422c47488c691f70b04476c23d04c123a6a238e8a9173097c48148b58fb60caa457c9eb06550a763e990290fb60c7c06481ed10d20a740e1489f83ee223e39785169093184446f8849118e1c5c19687d7117a0aac15b88c1112e236c0f484972a0d2126463820b0412212417882df02ea2292424c8b5118d1ea632994528f3f195c3c74611856622f22b5c1f522891006ae288e8858322e4160825311210b0616088b904a2231a160d587117223b416081ef0e46596486490cb272211dc47d88d0858322e420080cb05811006b2c88d0858322e4ac388af11da1754391831903de13e41058209111e22f42008e411d1237fc16082c30f3e070c89f901322fa219401d856b0c2258aca52479f85321dae15588c0880322bc45c958711da22f417688df065252b42ea82e90e46227cb2c820b004a14f410482bf1c86380c3cf88491d5210048c683c9101e1dac3d49151049e025c7c847a98df6395432094168f3f1ea47dc879f0f22498c107854d204524160148017026122be45c9587115e23b612a88d8915f1c8c0f796590416243486490cb272211dc47d88ed0056241426a84d3115e46a448448fb8fb620344669083299e41649a083df06c20e9c47d490d85d224344615587913e235aa96c2cb05320a6c8094919891e4fe2489d517061d24463939586921f0f4c1ef8d6e916f032c86648b19162243c26d88b29163139c26788b0916b0bb4461489f9172094c44f45218a4222d448c95bb12211486390952d116e244c0b38520aa5b2294add88d4a1eb07b439090f4a95b0ba448688c7288f229417588c2922f07b45a748a9ab8a12ba44fc89f11721cd4387952d04aa596446c88c7112207b4199905911a1227e45c952d04aa009400b90e3288e094405c889f115200ac297853d04aa1724012965907920fda486c20b04120b7c17081cf0e025662454d56111520c4c45294ad112d227e00b8025017259642a080290a7a4784aac961f03ba07140e484770942566483385d3026a0f241fb85a7118e4ad444f89172a0a2432b2ed0670269511eb2c94450a8214bc29e85372cba21e4a23565d802e14bc1ae552d9172233c12a952ca96b1754a5a565b83da533aa96c2532cb254b2abcc52f2af154b629e852f0b9654b401283c52af3005cabc565981c217b4acc558b8d4205b40f38719275921c6ac588708dd71974375562d89f6059c0f0962ca94b1754a52565789d64322015c1810055595610582090606422ab29c5e7049d4e5e38e90cc86c70d8c403881508061bcc9cb561b8032436c0589148aa0f196409e87770f8221bc0ac87510cfa52ee08e91cea65b0c2c3d550c785c60b7c787c5a126311a2ea83932d27dd1a16342868b0e191f9628f87e49bb70c140d74cf98ad215342c048878e0a1bec34943459bb6221ca5d834487130e2467c4ec39eaa185c75a488b8b1e00dc4454ce1888210ac78748cb887a10ec2138f128687356c76e818f1b6100ae10582090d6a0b9a013c721218d00860108cd707263b0a010c38d0716338200cc3430056008401380192c36232ab28d0db035543d687a8b4eac9f07a485e934690cf219cb194ddd88263772b26c71f27355436390950cac97138c43d56418cba5902b24c3631b891dee0f5871b0cb204f43bd4de9806e37a222bc2ff04c106ee2098457037642c2a18c6592861591e32c867c9dcb3b0421a8ee4ac8b1bfc371543f83ce50fa846c69b03e24232375d6412b161baab21c6f70a2d1cf639e806a9fa31c642bd8fd099f7358467d8d70ab3f567c2564885827a2212b20c41302853efe7df8c44ac7f02746b04cfb886a35ea677ccef19f60e2c68f539b83d64e6a6d2cda50a1951660f59458a0e307bc83851838602460ab1ec42d1e1d58ee2138dbaac730bc4add47bd8c2e1ef2b1bc717219958d61b190faac671c842ff563188ee57ba920d24129b558be34c87170d9558b604e913e83a7074c3864d659afa35923dec107057e09b43de905480f705d416f405780f6015a88dc201007601e488d562b8402154c2c691d1042158a601a92478aa6491a9d3c58d079e16ca81bc551274d37a681b806a80b315b402c43459bd210dc7b64343868a0d0c1d1562789a212f2a5dc477297558960f780ecac473d847829621879e3d0a85fc5d511cd126624c90beac3f129caac561d839a071c0d7561b868a0d0c43c56199ed63c5421a8f76ac2f374c21b8f4e9def0e4c77b56158bc21022b09c255046d58469708fe3022a04d2b07c171024e06bab06c6250839582e3199609892e50fab03c4a52aa9581688194c7035942e62d690b8a11b0bb484656038ab6172ab00c979093629caaffc70d097e573aafecf031eba) (q (ReplayFast.packedGroup 6 0x90c11e845711bd00ae44886b7030a090c45e82fb00550a7614e825d11b10a7614e8891118e235c46882c104860ba439190f321961f6c3b487df00621f4c814880d21924e8c2ed912f21f644ac85983d5072212e43b543918722090c17490cb0fba1c8c27c82c1063e1bd422990010fde1fec267923a8ed744bc87d912b21660e4491d87ff0ff21d5c3f6926d090a400214ec8d922ae0a7412182e90582009400b80b90ed6224445288d103c21e7ca0388c707ee0eac897880f0fba0caa3cfc0250ed614f41e2879e8ed7009429e85c5078a55a4160831f1122229446788d501921daa3cfc025002e02e4abc88ce8ed71e7cb16429d9122455c8eb825d0057090c189802b05820c7c46a88a511be234446384fb0d32059c7cf85db0e2e1f4c3c7829d0ed5475e12e83150485466e18388bca2af0b0411e94dca29f1cd4871406f83a2072c037506582ee4192779cef3131611fc570514980ba4d4a8a2d0230359450e37b91569bb705d46ed506583e6419285cd24d078e167c372509fa3ae20f284cc1f50e560c2c0bb91430a05424e06f802ca10f07040ae508183de4202236c46d230e199c13d505b80be00b2828c08528cd288e1008a22a01f11e49d14fb581de03b402a803100f201ac96880a68fe713a485c458583ce01948078ef48b0701248fe40598fe6016228dc5850a36160a5e3c033178d15be2b794e683173eb49a68739047a062a6dacfb524c521c64389640803300646da504380325602356c0190d5905ee00c817aa05b0064acb5025803240b2811c0192291408600c9510a01b0064a894fd3803254d25a8c01916a13e8600c94609e6700648494ea980324d0a74fc01923c53a2600c8f329c9b006484f4e018032421a6a8c0191fa5338600c9042836b00640da4be9803240824f5c0191f41174600c85d0805b006401645438032150a480d2cb150123f618488de91e71cb480348ad915a23f447996391201248e264959c921b180c30281d383a2074a484c4ad074d240e389914e91df10f467048eb8bae58ca474c1f1201923769b5824291b71c8ca4f446b8ae211aa460c1152b8122be01d88228aab15642aa485d83e2248a424c65f29e91ec600c823d058242623d4c31d275914ee105853a8f0b1c6c3c246a18c3a4a4a29bc31d2335100622294aa858b037ca4940a58e3a0292121c8af0f520b1412182c1063e1504297853d0a6e21742008849118e236446085d70e421ec446b84f921961f4c46d91eb02ee2354350878f117a196446e48db91b20b1420088c70f62235c86587db107207c446784e32099234e46390c911ad212629e852f10ba090c46d80b50b9621241059139054e5874014801711a5236e1218029002e06cc469c2ab0261100612d885c858b100412189c10a7a14bc46d85f10b96082c10488492116230c20080e504860b0418f910d11ae13e438f88e9058a0afc7218eb31c0608fc2a98ccf00a6019c98681eb20a256cc469883d2b8a56f446048e9841237fc45e853d0a5e236c2f885cb1d36154c72082431092443446b82c10bae100407285410a6e331c0298067261a07ac24c88dd856e237246dc8d9115f097c200489b81ae1e92200c7a91122226c20084fb02da07b416080c9063e082c45e82b7112e236c38e83330fb6070c09e813f118257144694401913622440f6884910ba1c9c1218541041600a445788d51caa140c31688bd119e0adc46d90672c964554a0b8535080122be42487270b8a406c46a489b918e097442ec20b0412212484588c31092090c47d872b03ea56dc160831f0a8214bc29e853705720abc44888d911aa237444d88c10192175c27d958a8f97443425647b18486443442442cd893a4eaca83883485330acc1304243914a0a6444882432202212214cc611059a231c14c816709f60b040f080c9063e22bc3cfc20b0f962304ae287b0859b1e7c3d482cd11821f2e09e88968f53212410582092116230a166c8c702ca0b34160829903c20324072824310920c7c0128017017223542fe85c5119e02745f488ae8f3f231c14c81e1041657143cf87b10f5213f446947b191a604fc44b479f9092082c104908b0a8200a43cf47a98582032418f88ae8f3f05840b2965d11dd17f6394901a859b0b0407288ec8533184414c82eb118d0b2e28b81c7054d0a6610582091092422c308944711d5090e47488d7053213e445281e504160824424908b11860594160831f117a511c15f82c7118e0ad444b88db0e36127415488c10cb2541c82d8243107d0a6646b84f9114a079410582091092422c461816511d20b0418f82991bea3804120823f0596236438f952d11820abc16642cb84160824424908b1186380416582c11bea08fc12085fd11821ec427c82c1063e082c39190cb0fb61f4c0e187a90f1d17f6160823f048213e418f87ca8533235c45281e504160824424908b1186059447482991c9213e4160831f0a8214bc29e8537047e1e7c460825b118e432c3ed85fd03851e7e160823f04b60b3610595c511a613e4160831f0a8214bc29e8537118e432c3ed81c3027e226a14cc8d7114a079410582091092422c461816511d20b041118025002e224405c82990be20b343cf8d51013a233c2e2928d1d3d1e7e16082411122032427c831f05961e7c46087cbaa5a1c8c3d8c25d118d1e7e27c82c1063e) (ReplayFast.packedGroup 6 0x19a2b38c53d0a5e1722ac0c01b2b0159be5b18384acdb0b5c11a566ba1e2419ab34c2e706250eee1dd87a4accf2d8c1c1432f8cb20cbab32d3f30839598e2a68fd4acc316ec39385c10daa597e334870cacbb2d8c1bf5659acb20e8a78ccd1b1e320e647bc565987521294a4556558e4a42caa3bc47728ed0eb65bd8b6716d60eb45ba4453a006114ab19d62d1c32112c70f562d8892113471c5609889236a2affcda9089a41faafcc5952bef1abc2a155df8a0a19ac2a14b6d86e615ca23cc479092211fc5b6531fa63e01aaaebc44b1ae9573e2ae8c9eab8f07ac49050efa1de0b9c359c6b30a8535fe21b844d1afd34de8788d318226419a696cd2d1a6e10d469855c3a3664b8aae0c443088a10fc78f55bb8ade0e02334c66d0cd2150aad9c6ad2b4305ec26549a98cb226a2accc59f0e19565e1478314ab17125c76b55898d0e1a3438655878ce21c32ac0c023029d359e6b58d2d0896359aabcd0730ca10b5616a808f2601554e16a81daaa6b1b5436d870caa670aeca95c6890d221c3279dc199285d3be601e916899fb3cec77c8cf3071633f275bc5cf0d4a150a66cccdb2a563b7a010c02119b23adaa95c3931d91549637186ff2a4715cc5f4551b8746118c1d455118d565442863c087218e08caa89c08501713b067608ebaaa231904a7ac7250dc153a60e78ecf839206ba66ccecf07323362760cedd079a3b4a75ecec11d8e10c475e54e78dae4362a6ec04707de02f2a67c46306fd45a62a59168a517014c2b4928aa95b43cc05e54ab821a00b2a52c0f301e2076aa4fc55f2bed524e0e781d5023551c65f486dea8d3174423a546782f61322a30c01d0849514e35684c4a8a304440a7523da47a0832a23c6c50d863da29d6c70309953f7e01d8fdf27594f962e8846ea75b00ecaef538780764e1c85341b78b1a06da9c8d07304f54e262cf83c8898313040e9536b8d8a1472909c58f24253ab67a68ead1d2a3b6c3de8f40a6a738b471486c51c0d4d2e35684caa69338a40c78d3c877f0efc263534382fa05e401652fd81220f1a968ce9f01e937de6fb82e0a13f427c9d552cba57e4fc2964c1f3203d4af63d8824e9f53073c8178f930bca103a6f0c5491f51370e0ce81da9b7711c40a381309b5336a46e18de1088e36ea6e1c42f0862370a6d4cda91bd94aee35582ff0dc54a9e04781daa53b2b0c55c85ad158d4a4e1e283c30b3e13227e6c1db20463f3291dc55b047644cc30c861b112e17228a4c553041d2d8e5b191488adf2d8c2b7489796c6225a342cb630d0948865b1952aa3c72d8cafc51d796c657fa8e3cb632b9d46ee5b193e4a3632d8cae1519f96c651a28cdcb632b8d455e5b19588a25b2d8c8e3512b96c6548a883cb63269143ce5b19470a1e32d8ca9250d996c6546a865cb6329d142ce5b195329f9b2d8c7e6508196c64d2a7fdcb631ff541ce5b1912c9f872d8c7e1506f96c646c280fcb632375044e5b18112911b2d8c446486b96c621aa670cb6319c140265b190089f7b2d8c7de4fc596c63f12386cb630e19076e5b181da9fb3048cb044fbf96c654949c44479937a11e44dc4a5196c645241c048fb94a223ea7dbc72f0946554a6dfd5d10ddd027e0c6809e9913429c01d92208adb15b42934c798f261cfc9434c718c2e09b2635c035224d30f6299864c98130f743a24bab806a4a725d3c02304712d8e5b18c788a6f033c29b4b978b0e4cfa5b1cb63172e109c8398c70972f2d8c8378c6a96c74bf463592c91912302251cc013004604c24b6c4e5099e2bba4adc96109a6256a47ecb6309a62d9a46bc8d7172a13645ce48fb91be28f42698a3891bf13542768b9691b303ac59548d7959a134c56a48d5a03e133c51c48d38a7214b42e548cf8c56150a461c011254d22f6211861d0d4a1b8a280c3230a021ca4355856e916b0d641ab80110a520e02455c4e910f51c5638a910691034af44b682ed12dd06ee44187d1110220640dd41438cba050a246c48d092a273a44bc605175522462de85c30a85190e2df85c7204118ee321863b0a851e0e24b8491174d18467df920488db09fc13d8281257d114e236814708dd06560c086b5257e0b8cae89003099903aea288b2709ba2cda015c891117a090c469830d114a114c12188d306120c3430888ab05d222d4b2a88c302ca090c184830d1156009400b80b9058200ac11e82610bc203ac04e8911119d03ae3b487830582032412182e9063e06540758bf30386054444b48ab83da078445548d388a6237a308c243117a23f446344539122184447d845311a6139446b48d391f6114c12182e911a5114e2f88453079600ac1fe824305d245548bc88c7114a23540f68717066258e427086990fb61f5436687d110b643647ec8c3c88a71adc01588cf08a636fc47d95a12a79114e12e8243058223648cf84529b7f231c12182e911ae13a48644c3d987a3edc7f448ed8d521b7a468c7592429203e92e87910f261fe67d6873f188e0a5c95d47edab8a0aea3efcde31f1636fa3cfc2b904c11dae19a82608973032484044578b5a4ad214ec135079100ae14e802b0486114e8cd88a4853b0b0414e85f111d900ae448845300560614972824288a70a7422988c704860c2445e445383c20b04064824305d21c8487894db013a234482c88ce872304f409f805880570b0414e802b0be2))))) (q (q (q (ReplayFast.packedGroup 6 0x4366a2190d88b37166cacc5759a7124d5c85957579bf21d1472957559ac20f5477e57539e161d1471743d19e0e0f447a2575199c254d4121574f8e0a226caf249cd939a2e12ba6c5a10b3a5622ba5cd731e820f547ab57499e9a3d7421c8dd0ae8f4ebc67384491f015bdeb7b8aa6ae8b1c94371565f864a597aba1cedd1aea06346e943d187a235da358c7252cf50f0ea3a83c507861ac4ac457419ca635141e88e66ae7f3c042188f0aa4f30b6493c827e87730ee41c24a3589ce139451a573d8dfe1bdc349573b95a6260c554909f159d5ce66e88d73031a3b6a7fac6c11fe95cde2178f6cae431c94b9056c38d1a5b0ab9ac52d0b915cce754840eae631c04207572f8dfe1c042b94f1d9e46112c78e572d8ab61b5c8f185caae270664a9a4fd983be3f620ddc4d90375015e19e8056ac171c44b05570183d25a02816c243205954160f495049fe3077c7f84f3b84be3ceab23c5532b25237e27588de9fcb1c74b2342718d5e09c25dbc719176d0efe0f28fe482ff05fc1df52bb8e564aea448d70111210b7631382dc88d70174235570184be00aab43c5c10b76097c0158542a2f713f48bd524183c2490288dc33f22355a062eb92b480fb081403e531183d24c42a82c47d2a0903e618e80f89fe304fc7f8438f871e461a3bfc33f0efd589e7008572ac1313c42778a56abdb5c4c55a55c1ae022ab27c3cf871eb53c5621d96089b7b36f4ae095ec9b7b3c5478d844b1b7941fe12f802b20fd5826220968096cf2dec2778b6494432d9c2768a209e273d0c6ba83d11e0926de21996091e25264e4dd89ad137a264cb1389b6abff04540ed427184e20b828f8cdd3089a3d8a773c8fb21913b2e13782de8d9b2c4c4d08b3d161607a417686cc9c1709dc8f882789c132e74a208a3a99bb3b9c7048cdd27ae3b2a364c7170d9129160b796989407280c87d8a4499bf382c66f5453a1e2514a848c5d108e141fe7009686883700a420d4ecda0fe57fc8488da8947b138c51e4e0b9dd6382c8928eccae57044c8e34a3d89ca139c51e4e4d89d213ac5144b819a163c141cc8f5e939b2e04240849b13992e065c089c48a0b17043938e4d17d21412b94d0f9150d577eaef870cae232a0cb888a70ae4f5c9c4c55703ae0625fab93c97f13224fd44b457258e4e1b92a09d413156149ee022927aae472b045128aa6ae434084b3d86d10e195c7e30e8294adbb5c5ca0891cb2db95c763608d10ae3702ac058802ca29b29f4540914d12f15c6655b84e91551441e1698281220d5c5ea0890792db95beeb7d897ea5930c549648310ae1b052c81256f3add65bccb86898aa89351244c5849515815c560f18332ae2727f41788afa954b0bac552571185e2279ab87ca2515e55c36b79970b89122b82b84c72712221714b83c7010dc95c168e08158ae072644176897ca827504c57a570193ea0bc457356ff824e04a401656fd8e3a1c5c57d49af935e25a2b7dc99105e225a2b7cc1f3016a03d2b7bcac705e227bab7ac3630ee55bceb7584810936261ab78c71d06595bbe4c7812313f95bb656793a315515bae4c08ac1090a2af2489c91306295ba63348572acd3217cb345343a0464d0a912d2250421403e5538ac1201e2af2b73d1e508424f029e5cdd11c4e3d6c7ab93cb1e815b9653e8a2514e15b8e55393a315815b860d094a4ac732b1c55389ef2c722afab15c60f067e58aab6fc607200e4d5ab6dd0db2db60fdab6ecaf513162bcca2b89f8aceb011cb3a56dbaba20b9aa08cab1156a25fca088ab685e70fa417956d989b22ba2b6bc54925155b561c98cbcab670dcc1ba95b2ada705ec26353ad83a24eb28ddd0232375586e121961b035d5b0e34396c285bb0b7408a827eada30b940bc939105c15b3e2ad8646ad9b0c944f5802d03b6045415356cb8ab65af2b64c02319295b1e05a96c5a1b653da932d26504255b062ad88c52d815b0e8f1863aacdf436c813903b2cdd5b06b4a9588ad7f3ef40964b9591aa2e5426d8a3a91ab138c46a547788ee0e9ca3b47af8f5e46ac00d8384ad7b436432356bb895a0ea2b5cc3db18e95ade3358572ad6b150c5b6c66b16d942be8578d3cad670c8c0ed428783520a1c18a56698dfa1c2c303479d8ad21e746234f178df23c5a143c2872cd14d0e9a18312ad6314a42998646ad5f20bc6eb56ad816600b2b55c31506260a049e056a99c4e05546c84b81890a2e02b53cb2725fe2c3ab52c60f1c5d533e2d0870c9d732a044cc849d164d355e75c8d569e6b2d8ca6781da9d730f5c75c4e379a363de471b93d71e695a8e11b96a18a560d5ab4fc531046d5a764408974ad37017c8115699a1b241cc14a56978b7617045f4965ead2b1b542ca85cead27281c2758b1ead232d6c5128b84a46b04f491a82a0ad1f012442f50dd9e1643746dc538d851a4e32b46c1a503b55a2e11682cf2d1319a415356878b4a150ab3cc3152cf20c4a9b3c08f047147be9b3841b23dd1a0638c8680976f1c6c3888bb6ad0b436432646b385ce1abc3595683819e45f2b40d5c11bd941460229050a78f021c9e39208acff0a04146811aabef0c8c3869009a01257dab3ec6af05cd554eaa9919eacf74084349567985020b9ab3bd1e30b9140960559024acdb1684b3653c18d6a4f0216ac2d50b3220240ed46498ab619242e45675a1e60302b39c5c70b7e) (ReplayFast.packedGroup 6 0x3864aef44d789ae28ac26d8b8289af135c2788a2eacfb0714b3e57f7850655da6d7c12f1b5d5a4e098810b0361329601b804119494fd633c8636a1b358ec58a4b299652253458788e9164d432658c8b0d163e5a4c8644e4da1b21932584cb09161a0bac50348d591aa2e52510ce4d14412c8e5918b0d163e4fd450357f5a0da4b1c299934aafe7116c21057f185625fb2bf7cc63135b26b44db57ed8fda12b2bf5c37700595fa6b4482baafcf073c0e481aaafcb073416882a6992b023464a4d59947204c44f5810d054d1a066ac8680a8fb51f4bf28395073633a2bf2cf07072e3432bf1cedf19b6381c8928ec89087175c4215093880a0e8a581d5070fad264e43d8b03093a264a06dc0db21255f867b38f0b07323442580ca2516765a0458057df850618aab22c6f92c895f769a292b4a13b42740de437986f25adab64c41d20ce5b249f957db988231b41cb839517b55f66819824eafaf32b45d38c471b3d5f56ae290c11fad2cd658b894f966a54144d2491f923e2524a82894eafa7367c5d38cad2846364abe8c1cb20595f3e04a85d0af7f0a549658344ae6f3d141cc8cfe886b3c1c7a884351ecd43766568ba707324372b0cc67914294a7e94f8c40ac1b15a49554a0194024ad2a90c47d092e26729b0cf571eba111c7814f739e3e5f32328cbe90dc5189e8c486510c4e46e2788c9eb054d3846ad78e109d9b116cbc54e338d5258325a6d4f92785292e2aa85570a9a3c8a514d5052a0e2d324baca2914b625d4a828a4a9c2338443a28ec69c331c047664e159c3238cc70a4f0d894e128c1bf4eeda1e241b2772d36127dd23be7b98ee49197232c4774e159c2a387a772cf1108623c8a70cce392a42386268acee51dd933ae68a8ceb086233d2465c8cb2c32111c786561991965cdc78d4f71899e139459c4f1faf7e2c942678b268bf717ec5a749b99fae277a4d6d2bf27e226b2477d61911de3c7c2148f70935b0b8416f862527b1269e4d389ad137621c44dc4b95972a135c2788a4caf9b3d3c7b184351e095f2e0758b3caf9307ac85f57c782ee131abe2d0db02695d9e0889390ae7f5dbcbb3973eaf8710c478057c185064b2c4db57bf89c6135c59b50c1a1824fc2bdec1b320be4bea860d2bf1fc538ce223842f1c6517ee86085faaf77002caca57b98dfe1c1438395dea5fb165c97e53afa75e09ea786c4311e194b2e9659228ae3f15bc2a1519ba7e25c7c211508f83ce582a7f0cadf15560bb454e4df1817e04a46efc1a3295916ce7f085b2974f37c48478ddf086a370216dc5a105b62e9c8cd5489955228945674d7f8e4e450c3704d2d9a5a35fca448d6a9f83298487d8aaa882f014c2b48fc0877b0ef420b8542af6f48a435a93f0ac7f0d34b1f52a789ce4bfa045c08b254d5ed612495d0af6731043a28c16af634e2c7c64ff38a3a3fcc8a45323a6461e529c5c01527155ebe4049552899b4f04ae884ccaf5b503455c57ab894e0ea2bd4caa9130627c456a945715a55e9e2309776af4b3d4c21b8dd68e2b04f438a4c11983e30ec50a8c10af470dbc1bc84aaa2b343dc8ac93f8af432adcbcfca2515e9037e0a580dea463116ca0c4857a462215abcec58f248d525e657844d1a39037e06f94969b6b36d41b454cfa43a533c99f579b926e28944a05799811a0f1a7f0cfe1069d5e5ea7386d10ade5a1abcac6ab061d5e4e12a95d0a2632aac5309131155d5e464f6809d126d5e3e2b995f68fcb0d3c3f29168923707bc0f2891a8cf721b433d4baf89c22eba5cdc74520d127465cd8491091e27427e0cfc10afd5e361af8015238d5e2e878841c9fef154c7fb569d9eb635cc1ef8f56944f2a0424784971341286e0718fbc9367286c440849d14392206440969d13860bac4d94a1d943a289abc4c473138d03560fd80d4af0f044413d5785a0ce4792117c22f049d5e0e6848e271eb650747355781835202fabbfcc992856093abbed25d17ff2ffc626577b8bda0384127577981124e22bbbc70d0ade19c2aa8c0112aa15dd60e49652a2e75084987810b021252948b95773822209fabb8c1a918053f160788fc484775cd411d563d810e51ae125946a8903120424d899cac77175c4734f8b822a0b9278ac11104f92dfe5a7833316ee2ed2513ca2716a60bbc5bf4be3983e2f8c0218a1517f11f7e7c587df087e58ea3efcf8b2c7a1f7a6decf151b795d565128ab2ae6b14e4b9a51f5970a4bfc5ad4e09a3ea2c8a4e7ce09139d1b2631986c8a903181c80394749b27364ca4054b78a9a4c9e2b493269e273c4ca5b9754aedf3c143a28e2896d310fc21e8dd896072da45818b73097a2d4abb6c9f902ca2a7abb5c4a500d95a96b528e02aed3155c7c157678e8a389421a8e2e9403175c2ea8a008f7b3d3c74b8f430f7a3aba504cb0f14120bc4595576585460b440ed4d638856358abb1c1111aa1289e50e8a26aec31b5c368965ea91717b4a45575f991e1ba2a5bc3db296d5d7612181a92ac143be0bc90eeabff069c0d081da82230444aff575bae5a1732766cb6d17d136a644885df0ae526de7668da9089626daba3c72f0e52192a332c6650d252cce2ad91e30da217224a8c951123e12144a749a39676268c2428b32ad232c7c5128b0c89831304b9549cd939a5a42b59d4870c3e4ebe08a81112d6609e278ed3af2e8e3c72accc1c51245)) (q (ReplayFast.packedGroup 6 0x43a46f691631dc55d0e13097d9074543a60fb90e32c3a06bc37c817102ea519248dc1bd12365d0c1f7839d235e160c256812f1f2a042c23a8c2903621bfc382870703ea54ca7ecd59d06de0e8a5dbca1307e513b654189e709da29f25d9d77b04c120460098810975f51ac3864a13a0ba024cae891e529d600b41b891b289ab2ebc27684d51765246e23b81bd0b4e5d0c1f7839d07d206cc5db87c508120d0c5088a131416246c85f4bb7837a5d0c1f781b3095a1574a1794c521d20abc5408bb71fb13e2e13d8f8b04f143a639b82bb064a43a27ecca81150625e44f38a6d2a4e3f62ba1c4ad0b4e11dc1d1836d1d714ede12893b686870d0cba1529f8b7e2efa816c10908e926be0fb902c87cb505c75641bd935e4b9c1d483e5056606f425092750b9a308c4d7910d261e5694aa892e720821ba413041bd87ca0acc0de89af25ce0e8c46989af23fe4b9c23b83871be25cfc27897cc9be327b44fc89fb11d224a20dec3e5135e12b42e692e711a60e1c1d1951b23fe0db428181bd2e7e3c4c94f8df0ad3716645df9112a39b25fc512898a96fb2a1c5128a8e935f17344d7872916fa0f9415588d32eae157464c835f16b260b48e649afaeae15742e58597193250ac5be83e50556173446983872d360acc130823d049e073cc0591cd2bea41ec2fc849d135e25fababc3a916fb0f94155927511a617345be8729094219c4bab855d06be172c5ac832323c50b6e16d870caeaf234c1f2927516fa12842e68c23083a0acc1c38261047a0e8c88680bf1aa206f41c2804d149610d4c0887911f5a4d34ba097569aa35d7cbbd4b7d87ca35445be569ba27a60726a8c55d193250ac15982ab0b9a234c130824f039e4734c0e4b7dad36486c1f2829505660aac46985cd04c209245be83a3304e02fc0ff804b022209fc84d8d5105b22d8ac13c5b507ca0a542e6945f2f934fc44db4b7d96fa0982bbfc98b2a0e2a3ab4dc3e50566173413083a30f8a49d4bec95c988b626daa7ec0e104c1289ebec826087cb289c1f2812ea02329c453e95c913cd289e5408a2707ca169c1288a7f0e3224c453a8a5d2022279a48dc1eb1235418613d8279022a4182513c2bb11a6289c2ae835f002a17341f280bf21b2308c21187291502172c19291e30cde281448f982714e9289e1f288d30b9a436451382baa87b50f45384a2798462ca45134c238e523952513ca81144e571420e4a27817e289a594c729136e1b8c35493f0944f34b41a284a11067281448f809d14e92016126826087cb308c1f283e7808a4aa409843e598464aa404b88d30b9a169c54083e50e56395491783870846292c6c98cad174e367c01a82110ad24c5c98687910f263eb439f8c4d253215fa1f2c5cd221a308c9178c2307ca09842e691a92a124aa446983e7100a108c0bb81ae900b5fb41a243e783921f1412743e598464aa404b88d30b9a169c13d827d064a44f435591ad1932092c12482510aba0a8c152901f0e1a07740fb870f15022ca451389b727e2517c1d5883316262cec5bf92b50fb61bcc40292b907ca111c1f3483389c620cc28850d9a9fa2a02611c5cd184607d439595b70b9a1cac0fa83212c8a06c48f192fd0b9615747898a74984706cc2e68261064e43643948c231f221f14b2291e3147208e412750d984c217347c887c52efe093c2ae90d916fa0ea2a7ec97914fa427c5384b0196022ad44748af2a1b316d4789973a9d7325e453f8a7d2f9229da5dacf911f2a5a6c0d84b299d722ca25bed4fd09592c065da8a2516f92bf65808afd21b22c4abdcc6f92f7125260f78948b05f473413f50538aba0ea2708d5f905c933ae675905294132824708582d838a16e213bc11104ed2e7604e8d2f1a8a35ec69e8ca1024618d498b44f589ea2e72c15c4a72bdd60a6c118ded950204bc8b18b35140a13cc1788f9d1bd9609e04e98259a5e35ec21c8d70b0473b74c10cee308623b62c0fc40908161bec5d8581d86be2d6600a804916b1606e95892cb0529602e6d88edb19b60554c05581987263ca2a29c36f0bd210220b9c17301294eb629993ad28a5605e19282a523c5283e50792eab017381c66d8ee330163922507c4d109d6283a6e7cc5d089610c46e758159db63b7c33c8ee2b0273d8c33c8f5ea65f4f3c0d644598916195c09f932f08b16046c08820f1a7a00e46c85811841a603a1a1cfa90685603e6c88e25087238bac06cc5d1e9e411621c8dd2941b3d0c7148e971ec641146e94a05941a25aca828a0498bb376462e8f549bc7378c7bb84391ed55fd696381772fe9602e2ab9316b01319a46ac4f4d8cce36ea70fca1d2fc5386e7ab8f5d08623d32454c8a90575292e52585551c3e152470d5807854a0b4c38640db81b6103aa90d521150160161918276b0074c3c9589090877700b406d83baa29715c48a55233a466083abf3d3c52fce294ac00c1c90b7159761908a2a8a0f141cb2e57ff96c63c3293fcc4124fe2f4ab49d69303655ff66dc8dd5073232aa8b1ca812a4e2cd2514ca2922c53bee77d90011cb92ec60e4851682930524b664b9d973a137c5d857fb9f223e5402f57e5abf25f9413982e69f5306440c98d2e9d9f103c7d48eceafcf217495a50c9a01a5f9a584cb0921913666a8f8d98aff307d48164baf975e2ee2166c1eb059946ee73e8c471a392e0e09491ba9457) (q (ReplayFast.packedGroup 6 0x97415595c7051a4594250893b282a561aafed7052c11459608e84772bfa5bf4b0481e922ca5c12b04c991131e24744c386332a3157f608e897f126e079cafaca8712fe2ad4b058ab6ab8f49bcb6782ab07520e8c12a825d2b8e116c93796cf136d571e62487af24de12b48aa95c72d56573620e89b6ab8f5f0414a4a2194962882accc1ef2b8d561ea9692ff150e25fc55a93db059954b6558885d15622bccb7e8ab106665dfc3eb5129805600b489480b8a72360149c85493895a597415d542194ee29d452e8a7b097a29baa0ad41509de2bd26efc0bf008a377a993d293098d455e8f1971ea1f329c497f8a7c96e3292c70a8ceb006a524c1084b67aea62d96bb78b3d888e112c6dc412b833e04aa59cc335071d2c2e8bc838495db012c5db4a8b82e206ba49dc983159e2b54545943115a51dce06480cf12751166388845888ab5becae0892b02b21dcc40a93ef15da115252bd38b284128ee4948933128e251487c891c9443364c5d393271b3d28462ca97a723c525be87897768cdb19b48ab4967a68a25ba366c6cd167a1a6c58540eb81d65f2a4b2c0192042455a4b1c39d081525765078a108d8f1c4436344dd96e213745b248d991fa13445ba40eb91b203ac2688b3892934e8c51048fb92922c4a27ac4f511f628ec52b84dd1499256e4ad896312ce25724adc96512b5259e26e8966939f28f45b39609139d259627484d112c940b609891fd2059548ea918b3d09de2c9aa91c4e309ca2caaa55cf63088a374aa49c7930e7e146c21a5491849e524c95e408d811a5cca93cd0c311a9203e2a6880e85970b2cbf851ef8a9a52442c04a1ba61e286c0964f719ee22cf426c8b36a33704bcbf7517b9e52342c71491251ebd44a6811811aa193026c0308a229fc30c947f04dbd88ee36f246fc243219113d646f84f48fbf11dc3ef5107811e49e250bc6f7142d43be01490ee8ef7123c3bd437985fa44a2117c5e906f1036606c822ea1d3082ca5548b9917200aa0c5c203031542e618d952ca08736f4afe50418a5a47ba7f0c7272d2d3ae60f9961a9c3f0824b454c5d811242e252dc31d22f5293e2ad9042942f1c048834635ae6a531439b958685b751ac16d438f86de06f431a855d06a60fa41c78a5b0566098452782610dd20c9c2d381ff18ba387c0968a1725623ef412483e49c3f0984193823d052a57d42cc90a125f2044448d919b2e91296e31a855d037a0dbc1c78df107d20d4c1f783cb0b4e06149ae8f910366049c3d282b304c20a0c95e92f923524c040388a5b18bb4f14bf385d50f06275424789d294b7389c91e8d72871f06f431a835307de0e3c190833714b604bc52a4a5b9f2246c40d94a558686279a1c7c6350aba0dbc13082bb071e293eaac85150b924be4bba438f837a00ac2ae83ef06a637c41308a4f025e0fa4374832706de169c0ff8a550b32428497c838f1236277c896974894ab5f544ef8eb8949f3e440d9824f0b326022509c0db077525d624e896892371bbc354917f26011356bfa852d20d9134e26a8a5514b6134c527463587520dbe48d802b037a171c31a87290dc62fa4b2291e10d561f1461181c923be0dbc1ce857286df09841d1836f049e4b8ca8483f29237246c31a82b3094206f41e58387005609845098c5d25f20d44874976f2ea637b4a9186c3032625d262ec02b037a246c31a84a10566098450994cb18ba0fbc1f692df20813176b9a94cb0c6a12840de891b056600ac1308a13055619c419385a72ef656642ae839d06a65314a1796773036093c38781cf05ca317408e98231c3e3f844e496fb2b821754bee892b29a249ca62ec3431c3e317431989feab330acc130977b07465d0c1c286fb0e02004400d851730365662a76cd9f1b264c346564a13ae6a07dc87194ed2c1e1bec83387b1257a4be4509835107e602bca84802d203e01741d140db86e2036aa91cd610e8a34f231ad5cd0c69233e0e681d52f9d18d6a9181bd119e18d4256845b271650841f789b6aa4706f446783ef074537c63e2942e919f12b431a81ff123611dc0de826105565cfc1ce8353119e0c9c958845f30360a542cc90a10c525edc02f9762919f2d5c0158df1023a0a0c46795229be30d0c6f8573f895a0f2c1c383a308b65cfabaad2cb0b32507a467c5bf0b8e1f14b22857317d2233a31ac6352b9b0acc48d523d807648f2580d75515e122365308a2514c918d648d84ad037a098431a83ef015e546c1d1888d2b9118d6256845108ee0e1cbab839d04c208f4baf95cd1e5e33dc6b68f2b1cbe4f2401888f104c208f4bcd8b010c6a4aaaae6d3fb1982573473757bd9cda4fec794575f9bf24fec7105757923612b415581b3024e04740de94ed00560984864847707e60e8c1ba845b1fb2284c0ee824f0f8a548ebd08b7d2f362c0432c92a32c16262a446c327005640344464ded9d761d14703491b9236477c48d84a1037a00ac6f6855d07de0e741f493bb064a5d5cbaf85bf0f8a591439495232cbd5d7eb9a94c527e61074c14575783ee06cc7c88fbd235d3f6681181b09bdb246c0de802b277637b48f085bf0b8e1f143948c23221a071cb2f86ab0d4a2fa48ee827d00464e2c7ec4ded92364eec0158ded025e07dc87186f92eae01146ac5757ae6a3e54bde82a6a1d34b7c1f694cb235a410637490409bdb246c25093bb2e6a) (ReplayFast.packedGroup 6 0x21c642e95988f5f21743d781e712a5216e6ea84391ea120ce0158f108f5f2174acc89bc8efb2a1c97f8a8e8d8f195c4d44649a7465c62282cd791bae063477044539b460f7469543d18bbe2db2165d18708a506962e085bb2dd23f82037c06f07a2069415882b907524eec23b868905964804282953505d2174c2d3885a8a0b06941d486890d2201bc16592010d1e129415883d105724eec33983870f8a1b8c3548e331ee60f2c2e397510ac633ac70a8c6b11de5dba165c06f07a206941d183a9094a532c2e697350d1e0ac415c93bb070e09841e586c724d20e143be87af1ee23c120d2c3a9034a01bc1e886490dae156c28291df0c9a4d8c9dd8619059514160d283d10ab612b49b187ed00de06942ad83d1095a193429c864906424edca734459aab240f49ae8314834b0ea40d283d100de0e1c01584a1071e0cd49dd832508b2443439486d5061e145c0e383a30ade098443880bf025e2a04502891f10662e7428248718daa16fc2e3965f0a86387ca1c4775ad92427222cc1a507a201bc250838f066a4eec19282e908ee169c1c3802b2e6a1734a658311062a0f2c87181f702ea1be437d82612e860e8c525903304560d845b181db1a625b3409b80b7009604746758e1508b21ebc8b193171cb91166540916308b22cd43ba9346834b0ea40d2806f071e0e8c59c826124020f4415d84ad0cde053422d9535049a26dc097819f2d1906961d4806f2e6a0f44438873711020c4418a826107460c8c25682bb2fda19bc0a6845b05a61c3412693b1034a26da440c06f071d21c60378b3890b7216c58a8b1311f6239a42dca2521da2cea3d7c7452c5a38548368d9888ab49d4469942b0ce254d21e8c06f00560acc15582b708aa0f442ad86d70da218f413083a907460c9c74497a722ad0f4622a806f056e0acc1c3838f0db61b54181828d07a2145c28981cb09420e8ca71856f070a00744db906711a61b1e1e58b668cd358cc6c745059ace1d14a8f8d4088ab01bc15b97352d9e0ea403785cd056e0e3c14683d129965cd4159802b094209841d183272066115487181f706021bec69894e32e860e142cc933f003a2bb222ac5cd29965cd4972845522f2573222ac3850036007496f97852b390f461d4806f056e0e3c14684ad2b920e8a037c02b04ba180c1d483a308aa141403784a506e63f8415d406f8a0a11542e085bb0752181430185f1070e00ac037829705625d84b2f84ad149638cc8aa812f11f901be2828455075209741c393bb0cd2180c344868f0ce616ec2e284770c0a17c4037811d14720f9c1e8953518822f8cb5c8999164e25345878b492a150f4672a8f1f078e0f44b53406f8c061a247fd868f0ce617c45048e332a562434620927d02de025c03781cb035650f4608406f80de0c3a334c3a904ba14149dd84550b8216ec30286030056524a282c4550b820e8c1d486030be20e1c015866906e6141422d84611c325a1c620927d0c7a5f7c5104669856e0aac22a85bb0b8a0e8c1d486050c06095412e85f1070e12b488680bf0d8e19a41468283261e308c5df83c707a22a6c6f643d194960f448578c0f04221e4c39f857f0ad25d02366caad150e2abc4388a968d8f55d4bcb4669941238cc28b81cb12dd11561d18361075211dc22a82b1056e5eac252866910ba5e7c23b871706661f5c3ed881910724fe458390f7166119a622a82b704ba2c5c1d48455094a5eac15b82b107460d8423b825d16262c1458888fb22b1115636385c30b7a0ea4302825d0be20e1c01586cd0942455422a864b277604bc52582970cd223f421082ca88ab1b1c3669155075212841d1836108ee095412e85f1070e0aac49d87af023a0a4414682832aa2216c22a91ff258e14cc5854455a68a0f2c4408ded08aa4704b04488194960f2c2668b711c2a33ac38e8a290e8a220498b8e4690b74d1423b871706661f5c3bb95fc8f5f45541e586050c06095412e85f10f5e170c2f8885a92770aac366860504ba24ec08e851703ba57d249dc6c70d9a45541d484a107960e8c12a825d070e24ec30286030be21ebe29987af148a5eccb654a45941218a48788625052a0744b3c493b8b860e8c30286030be20e1c42dc8910c8e15c45048421083a0a5480292e48d9b1b1c1d183a90c0a180c12e86cd2d760dccbf682bb11220c9483946cd8d8e170c1d4847707461814301825d070e00ac15584ad06e6116c23088912bee216c366828d144a54b2366c6cd127626da504cd93195a00d4510493b851e5b2c52281d1039653ea42dc02b0c06181436385c307520e8c256846106e657dc448845b06ea546c155825d0be20e1c42d811d127626f45a1895316f2423c5bd493bab3257d242dc6cd10b6025c05b80af148a0a04894485b809634a442d828f1441216ebe896988d9b0f2c189969917363102363c3a30752095412e85a7070e312493786c7056e5eac25287af2a461a3c339847714e24bfc2f886cd2dce10745b846c7a4de31241d183a904aa09741c3893b2332547425087af0d8e455418a80bf233657cc50446c78b4e09741d4847712764594a8e84a11502247c38e81ed06661f5442d9163166a4ae437886c6aa3b49bc49d919907520e8c256845b2a465f328b2c93b04ba29c247ecd9f174e5474beb44599502265458b8b1122c6116246cc8fd09d2236249dc3a908ee)))) (q (q (ReplayFast.packedGroup 6 0x39b251ecd7307be3d6a4cad10105d203c402390c52742430c3d284bc93271034880829504a60acc15b82ab132510360138253052a0acc15b82ab081a2654b628a3d075236fc7188d412f9936fe86d8a5903f6209425086f72cde59e429897ae947b5b141c3839d147935061898d411b7e235251ed57d04be17340728a3d207e343c7b28e711c5a2b364d4930c947b28f4a558f56932b265456683a91acf38c44db405d80ba053a566c99501e603c414a839d008e4f1c1af852f15993506b5588d4959b4e8412f85cd1a825aac56684f5207e3d826a0cb63015640947e189df1c352b3617496ab1dce50424cad57d09420e744ca4a659cb638749868cf2932b03cc0788295132a57fc02e814f022626da4cac31328c64a940a794a5030213ae20f89b6881b009c129829505660adc155840d09d6012c4c990db14b207ecabe85071ace116cb3f44eb852a0acc206802704a60adc1558993296622d2206c295004e440c12f85cd04a60acc15b840d191a51f494e8b991eb5103607980f1104a55f437d910309d61034ae889952742068400896ab202e14c4ae48382932b52944a4c463095d13aeabe8f3503422992013c253052a0acc15b82ab004e0c34181819912920e8c4ca83a708ee559488082e901ca2de456683ab16ae5cec54f8d97111a2df48e684eb0bae2e5609e8f8a959b03945bc90db220249e24cad10101ca011c86293a1218626f24a4d10109870ba4340402784a60a5415982b70556009c1d189952d8a436c1d3847704be173417480e516f22cdc4a4903f29662e2c41284a10dee130c265890f1599265614a82e9008e4e841d3847704be19244bac0e504be173459b8b79008e0e1c41286f70df60d7cab2852b203a132c4ba83d3159925d67338e23283a33fa013c29512ea2654b62802721b62e2c41286f72cf25a848504b77872635b24cad10312eb097c2e680e510f24a7459b426f804609bc980463583d607c44ca44bd96ae097c31a973b16ee25d425e4ad995862aeca668aa695570aac1664a9f93f24e8c4f64649911a5bb458085d70c91264e01382ba8c935e842d68649132529ae535964d156129ae390931094cf2ad45698af715ba46fca664a6585d20d8412f8f73062629949e084cd2aa611a49ad4a6584be38f47b7849f14ca2aa455c8ad103d225741954a65955607a419587db101a29ac532895d0b5a3502532ca6721f62b6a455ca7d14e229d44558a82859b097c5be8b3516ee47341668a6503d22ac2532cb3516ee0b34a838ab10fae2dfa288c25f150229745388a7314fe25e42bd85d710cd12f625e93a30a22462c8984993a16e43b45584649a1da1924558468197321a024bad73b097a264c2758974897b299456c8ae9172a12f454f4f8b863e2b64bb69682804f2e640134681911a2df46cb97230bae2cd42bd8ef50cb21a0259ad70f156917de59a81da804f0ba4b9d888d16fa365cb9185d70bee16b4bd0830d16ae18d42bd8499004e2ac22fbc5f721da2ad27b9ca69156a2b4c57b89fd237e43427b7c25f130625a44c48991131a435c4c24acd959a136456a4f31a9ee59e2555cab715662aac4f690d7155d3bbea138ab29dab29c453e960114493b4686194cb2695397605590251c7f1744a424e3da53a350271dc0332dad38c6256948d096534c622f8d3094d72b7c87d8a6a9c3f48dc55b4e19a8c20e12708c8870d264e4400e95e49c1f23b49c486de9c1b166caee4dc988ce15c431086709b2f097c4c68af115ee4e545594d7da71e16026b3d03b288a4b426b1c6fb0e021b82689cf311a263dbc9eb8e309abf109c21e8f549aaf4d9c1274b7b84be039494e96f716f6383a404c8092bd2467a6a0c9ef1586298c8688aa699fb4adcb7b86ab0e521b82671cd7d1ac532c64f78ac3154e52d455d4c3d8ade0e0a608d5c523ba0e124dec8d516f1130e06895dd252614ac29c925483a7154c4de40918122130c0e94be386fe0df400894e0973b4e1c7a24b9baa4e2a0a5a1cb4309ce13944ff4b7b99c63bbc9eb8ed096f33d7c6858f2927ae38a25b8d6232edd2d9e98c90c70a724eba197ca89154e2b144f7832f158d2d2621c84311b2e37ac65893d71b912cee59d971096872bd427989f89677422ca1e4b39a90a239259bcf2d1a1e38b49eb8f64966b52149a14b339c0e3b7c66d93d71d912cc62af9562964f22c4b5688d4962f090c7084a9da87a29f44f3909514e1130e26183c685d72aac4f982eb15392c562948c3c9623090c5f4974489db2bc42bd8af285b35c4453e84ed20f229c2047c08f05b247ec78a4b0f8abe4d8a477c0e51b9e23ba585d7b908e92bb60888aec91cb512cb6648e3a356244a470c8e111ca238c9d14b07ad364be2582ca2513d92bb6bc394432721291612d83149453093cbbd94189443355c6af4507a1b6409c2834a0f8d8233f2504c37d10f25a42502c6ff0dee2cca471ca8111c6120c47249bd935238ec2a78e3c935315342a485471c7d137e50784df25d525762bd94f892a729fc4f38a7314e2297454085d70af6078c013494d8b9a234c64c982e9277157464c4635956a27f4569965715e5115622a8634923f4f34000490d84224f7cbb448fd920243e247dd78710123e2a477cf5f1c5235d46ca8e9691033b547778e0d270e357231ad42f299618d226fc95d09be2cda35cc5f30d71) (ReplayFast.packedGroup 6 0x1ad43bd4115816602b41058edb1732277c1d385d106ea00b408a94a48a0f141c456c3873015141e52c80e50a0e271c66e468196865c5a16ec2dd08ee009c14086808ef7504cb9395ed16861dec3be489d822200b425683751c7d2206723930d19ad216e1ce83fa8d170394261c68b16650b7601382ab056e0acc16b825305ba1284210899488db364c4448cac85bb11dc140825f01ca0b745c594b301a2216ca3685290a6214cca65823707f60d74206832f002a11b41e48881098657b2440c477081a0394440857b2dde36c242dcb8b01a229640fd885b235612bc96584750df2145a42dca59095e0fdc41295d10df24b2c23a42dd83f60a0410580f1015a02cc088802d10b62d8c88382dd07de5f0216ec2dd220e11dc965889d115a437467e48ada5ae0cba44ec0b3015a0fac2628a3d0305216ea42814b095d1e160f9965085af0b5c15b802705021e06a0b868085af0b5cabe46b5abda125cb7d44bda8fa264a16bc02705020acc15b82ab04a60b5c25e81f32ca207cc10580f101620444b8d84b3095a0dd472e46818566133615b8aaa897b0aac15b82b3004e094c16b84bd096612b41ce95c8897b11dc15980e5139e2de216bc28103f60b5cb28828105ae07ec10580f101620444b8d84bd16c6441c0ba827f0a5a0d7cbe044bd841607ec088971b009a02c4ac68e5d207212bc1c383a306be151407284bc881b097c2068af6897b603c4448cab1922341a16bc25f0b9a0a0407282d7171652cc06880d3099a106c2988237078a12f477795ed09861ad467e44c38af622746bb44bd8502097c2e694b317160344069841b0a620f1453384c3073a288425e44cd899a1a0435ac4a10d175becaf695c12a0a27b4b948ab68d032e2c068825f0b9a2dec43c96a304be3bbcaf6857b159a4b2c42d44cd81ca2cca16bc28101ca03c426682d70d020e1c250839d08425f4a340c28105ae0d8495281fb04be5bdc34093b30182011cb7d8eef2bda1c642bd868b2b82116c5d34681850222d479a91072f810b5ea3181fb05ae097c2e6943716f5133612f85cd05020b52261c281116a5f0220dc38109420e1216bc4a107465144b3a42d581ca2ccc7038e4919b63b84a0e838725ae22d402393b30181009e15982b705560a541748253004e0b54880841b099a130ca0b838706060f2c072868105ad130e88084c305291a0688994bc89a71b6c36a85bf2bbd133688084cd07520fbca0b838705ad133688086808837009c16a910104a60a5415982b70556106c25984ad099a0e8c1fd84612e25133688084b3073a12b40cc95d321b611dc14a8303061a0ba488080e5153e473459a8b79099a1e1426d83ab21862ba2266cb57153e365c44691cd166a2df42eb87851729106e14a82d50606025c23b830d0566440417482b705562a7c8e68b3516fa1e14091813d2eda1e0216ac02704a60acc15b82ab05aa133452c841b03e646f49ae919f09a5167e1d48521a8fa2e6429044d38796505c07294bc88370f2c14a80e50626106c52583a928fa14845cc90db14b24764a598b8b0df21bdc06884d32d3e0b9a290c5210e8a395c9868cec8a43385c6fd93bf197d106e14a831304be55f439b852113be097c86d85f714b20fdcb6d859f0dfe1c0423984711732475c1a8841a8a43097c86d83130bee55f417485208bef532c2ae967125f21aca290d6db0d6a5b72269d46d2f11133605a84cd075251f4abe8b99065d13360798515282e0a5405a83eb07de03cc28a8b5706261bbc174825f05ae134cb8b42d781ca5e0a16ac02704a60a5415982b704be148452c90db05ae012c16a8e31096612b4b3f83a306da13340f992d12ce20fea266c3cb06261334ace83fb004a2edc47742d5ad8a0b5216bd6c505ad14d6319853485af436c14a831305ae4f0435a95d109950b5e14a831314b2097c4568737096612b41a8839d0bee1bfc38082d708ea2db487791c6915b0a5416ac2d5062522767158b9d1ec90b560fd90db14b2209437b8f3105aa5b6a269c4d323962a3c55884ed277117de86d825f1e624be4b6d4521804e094c14a82b3015a02d4189852127821ad48754521856e0acc12980270a42359c15b82b304a6009c2908a4b052a03cc07880e50bee0e1c2508695a25a53b22fbc0b5016602b407980f1012e12bc34a85f708b602d404b90dd2c7117de43c88ad0bed1a562e8846310f222b2290c295016a0c4c05980ad01e603c404b82e901ca0fac3778a65096612b41ce8521294a52140bc8b2716f1148612f80e5039a174422f820911620b9c68986950a422d2447a889d230a23e2532c0b506260fac37780b3015a039453282092632554c29585390ba20d74698839d15ce344c5a48f391c723e049eb8d2295cf35044c88afb156e54145734d4189b213cc4fb4ad5a7922222566cd111ece0e4c7974a6587d6209437b80b506261bbc0599679062628f4250912d132928f61ae852d27b226566e7980c9327292c12f80e50b9a4a746f98a64897b2b544f8898328ae2aa222ac25f0b9a0394a41929d1c6d103612f8ab31522263457c865903d218cc95c402784a60acc15b82ab004e10344c98455075244046b34455852a0c340cc8303132a436c1ce838722020c0c18682e904be28f4b89855d08aa37241b68135097928f688080e5159a5ceca0b8a3c959b3d7c6858e29159a)) (q (ReplayFast.packedGroup 6 0x3941c38b33073a37b2089d57d0f0a5c445c580d329661e1412f80e516663c344a94111811e096c01380eb11562e2c06994b30f0a5c4408995fb286a3c34088411384be1e142908a808223097c2e68cd916f503ae047825b004e5b1418a40ad9ce2343c9868e2c811f009c04781f3015a096c07880eb02220aec39281132b7e59143e284c1136d044e05a825f0dce59143e292750aba5d42088c24301e202ac05880b503e6097c4f594a5203e05c4373964511a65192075c0f104b6023c056910d015602c401382e92dc203ac1588111149607cc0728115070e546c1d1805d022653b208ad10d14e651f443c84630955044688680b1016a044408a839d2e7a48bca7f411581ca0d7c2ae94ff0d523c7c5bc4111834202d40f9960481d70aec4f5814d11c102b604781f3004e039412d825301e202b408882b1022a03ac52595bf02ea05dc0c18a730752129434a418398c64b5a08ac277275e05d43578b6705c903ae07590c702ea4822075c1f30222223c12180b5016201ecadf81cd204605dc0758359058a5082088c24301e202d405580b103e60aec4f594a5203e05dc0888115029f3f8c4db411583e6571415386f90e0a3efc4db411182224bbc78a4111ab8a0a9c37c882501d623f2056c25304b6023c01380ad056204540888149a00626da088c0ad022a03c496480ab01620444104966d285a4c648b085d12a6614c4af783a91b7a282208ac0f1016202d40f9811502224bbc9d74115a5ba4c62088c31105d2097c05a8df70dee5cf487180b388ee1922056c0f125920ba405580b1057627ac0a688dd0dee438c470408f804e039404781150222096c158872504a603c4079814907961f1405680b305ae060cbb38a4b0486053c59d802d009a11b20c1cf0f0329053e089814f167650f40bc90c6829f292c96b94ec829303cc078872504be4a948808149275e4e444698d6282930524952814f010a060c355908b032b46b4a7a418383061aa4ba2414fa54a518c07980f1294a2d9c835814f1676546c96b8b08829348bc3734111822a090c047802704b6094c07880f30576052408882a3054a5294879910105aa02cc0168b3905ae06542568375096511b696b82d1270a1d1465c42d787de1b9a16ac14905760a8c87991010182011c0ca8477153a060426f90f882930aecae281492ab6240476d8b3b218e3c3c8d681cd2bc21b82168c8811c090456047802705aa096c1588725061e1aac12980f101e6045410582d102224ebca529391109211b488080ad01660b5c5a885d116c64caa236c72504be234c36f4115861e1aac392846d022a0b5c0ca446d861e1aac88094ff0b4e2d5c12f847715f90b7643c8a7285af0fbc36f42d585d2023c013825b04a603c4079830f05761aacbb295c505aa46b488094332fda0454470967285ab0aec18786ab0292045483e82a7286608247994115861e04540238195a8fa0ea45394149a2025fb208ad3a10182021ca8b408f84b60b5c16e820b004e5c44047825301e203cc0888149015a02cc016811505625cf44439003275e09dc29985390c464c6484882e5039a017c6d790c5113622b41be4115804e0b7416b808f029255f4b8881148293009c16e82d7011e55f407980f104a65c440a482b104ee065427a8edc82930aec0a482a32ce905261d484bc811f009c16b82dd0416097c16a80ad0166023c15886910d12094c07880f305b64ebc088827715da1abc01680df05ca0734162888f0955023e16a80b3015a009c16b82dd04160aec15182a5294a094c07880f302922394026808e85b311dc16c408f811e5c44072851114964b5c860846c8a230e7428842d588ee009c16b82d92e22097c2e682d485bb096c16b82dd004e5c44266cedb3016336c1cd8ede86b7604c7ab42dd804e097c16e8a450b9a096cb8883cb07de0d6a16ec02705ae090c16e82af056203cc2668f33054e1be428b97ec8a4329fc54189e714ea1b3c53844cdafda5c4416a4425ae220d6e96b8dec85bb11dc013825b05764a3c16c42d7948a009e12f82ab004e0a0416b82dd03e61e1405a960f23061b9c469827e85bb0b5c013828105660adc15582dd14b2436c12984cd0b3e556c1ad83a90ef60fa4861964527e211c44ef82cc86b7556c072835b079610945258520884b171c2df955b21b629640cc83e91136430cb22842508e22e645f1889da9065c8a212d6452ab62d5c2d38a5904c648a43148119084a507c35584730ade0d8438782cd12e20ccc3eb87db0f82203412f8343140628044b9435baab6436c12f80e506b6292ca3e8b991161167e01382d705ba133452c819905020adc155889d2202167c45a8a4b070e44040728e3129d922d62e3839d12125adcbaa964508e9227601382d705ba133415b82ab22021dec71897c511aa5f323bdc25f21b61574929894c8b3f4404646435b8aba0d6c00a894c85bb0b5c0138281056e039416e83cb220202b405986e707de292c2cf802704160adc64680f101e6227216ec2d70332009c14082b30556097c16e877b0b4e4a94469909b04fe094c8d682e526f64afc97e8047113651f41d48cb0916339ac713930d1a111dee16b8027099b0a0437342dd85660b7401384770502133216ed10105af009c14082d705ba02d43c242dd804e0a0413182b3056e0aac16e957d0ef63b6c4568b988ef7) (q (ReplayFast.packedGroup 6 0x413cb1280ef00a615a42c7803100ee01942c088471f5a1ce403e919702821e1a34ac9e50bda27ca345c9f909221a2c4fe82b916091a2e84f825d13d919268ea900a8c6b0edc1f9917728a60d44356462784ba27ea311c2b313cd17de12889e48b3f165cb01453ba04e005a290c49d03d636940ac4511a3262eba283c58f0451140601e87e9224113d62ab923289bf198ca3444c39e123bf41e98f0489830f64b1044bd8df65c1a20dd1c51c99103638682a524410bae01a91e685bb0a34bfb42d9946624b4516965b143d0b3603291cc833f0adc1c74113a41e338c6b540d38e52171c32840d1aaa20e02059cfd11529009eaa8841a802f02cc00b89c10225005e01380f50166169c06982b1056e096c16c91010b7e1b542e386db04a6044c05a9109033e5be406882dd1246043c09880172cf611dc16642dda0c6462436d86d50b8e16fc88082e9023a160c02481310052190cb3d862b22ae40b423b91cd2382103216cc25f2e6a0c541889393016a44240cf82532df217dc1f980d129d657449e040f5822602cc07a82eb136903d605980d302260bac07a872522125be41fb80d11c1d03d6013811301660bac06982b704b60c4412991092df246dc1fd83f701a2160c02490e923ca4e24b6d40b381a60adc01380b301ea0b6486d91e9025d0b6601380d3056e0b7416c40f585620adc12d825f2ee2296486d825322b6234c36d9393104a12f40f9956f210203d4a588c952a6a198cba792e7074621e478989cc897b2044471446d8aba2c42206c25f239a29ac58040b3881a1b9c0898253081a02cc06982b1056e096c01382eb08da57ec455446d83e603d406890db04be11dc34886891c1a4064258862705be11b49bf93bb0c9112c616d95ea88db189c16f818315711036059811301a6096c01382e9035221dc206910d29fe5cf423b96ec881b009c08981a9016621dc20683a908c751f455c440d84a60ba4069825b04be11dc34888250c9102ce08981f3004e01241758a5921b6420405982d584863f62059c0d3056e009c08981f305d603d4068956f21b60b542c19327016653fcb9e9605073a19cc78f917a8167034c15882b7004e012408981f305d603d429d80d121b6094c12d831101665cf417392dd046d02ce069802705d2094c16a825b04be02ca175c02701a6044c15b82dd83e603c47de931a85b30adc60142d5a86a531a0b8c069109a3112089c0d3056e0b52088c71b0221034e06981711382044a168d47d14e50b3612f82a795fa18d44d081e91625044e08982d482e3096c08982bb004e094c166817101a604bc51c92692212067c52c82d1054e04348748a170092248c1d497f307450a9eae282a718221be4412890885a304bcb7c8a59147246ac88482bb04be5a3cace9191054e04347ed913d299651b416e4113804e0b341468243022607cc093812925a1044e0138283051a094c12d82cd02e2169c06983cb04be0394aa8930f2356436c16f82d1070e0b641d483a3022611dc4e4840d16ae12b42fc836d05d5103612f91012966532c20d42d9851a0aac206878085a30a0c146930f2356436c16f83cb01ca5a3c16c82d102250b6616c92d685d742fc17542d984be039416c89c888ab02d48b942d1adee4a7c95b417184b60b34069802704a605c415d82d1079603941fd83f70092574496c95c52fda277ca5e42d1825e440487183fb0df21bdc02488dd1ab105c601382cd21b60b44013828d0f0205c401382cd01a60a3415583fb081b4404abe80e5073a1284261417181a60b34013828d05060aac12981712aa2436c52c83cb01ca07ec88094b31716202416f9425081a0cbc16c8edb25ae3364ab1852908350b6683d857b1c5635dc9118e9885a30a348f442cd81a602d48b9802682e32e6416640d381a6009c12f817114b2436c12d825305760b642e688d305a207ccab79081221a03d40688c95235644f497d95c5182251dc97383a310f22ae425894be85b3034c86d82d103e606c406982d103e603d406890db14b242040b8825b0576009c12982d908aa21dcb9d4455809243a415386ff20fa37f4969823685b3296488688250df20a9c08691af10ee56bcbf0975285ab04bc01342d1804e05c409742778bae513a0b8c0d3004e097c146828321b647a40b885a722b649d494b955125ce0acc12f87812966556c20d83a310f24adc56c417181a605c4013419588360e8a0b8d55105660a3415586e72f5221dca6390ab0a521e04a59957d0836128434540d3832a05c41218027008a300c82880ab04b6034ca524195804e05c4121804504be065482888d305a209dc0558127245e00b4a52814b095a419c46542d184be0b1688085cc832b009c0b88243008a41440ca80f101e652947de827701565c6c2e88b630dce12b44ef83a708a909dea2e8026832b009c8288171048601140fd80f1294a3ef4a2e935d01564434b8d85d116c612bc4ba83a282e3009c0d4828d180504566678eb107323a82088c71f15ed034e4f582ba811f1bcc9764027804e023c12d80d322025b1480840eb8a02106a069c08f004e03ac06981108227292c168846d0e8a37d40298cb88223096c3c29711099a096c16c40d38222023c12d802701d6094c5c580d3296607ec3c29711048629640899435057604541d483a706a6304428395f125a104561e587852e22) (ReplayFast.packedGroup 6 0x4dfca0a8c7488e7318c15b89b31555075e37e81cb0a2e2684239975d0d26075c0ec8707008a12cc256839d00be11d408789cd256111ce0e586fd0b7226d463689a10d26075c38380452eba277c238980308e6043c1ba89cdae3648024dac6fd039616e46368b9913430adc3498045025e26841c389b512d303944b449b58d2648024d0c359016a4802349c25f24061bf4383896d13421a4c63681cb04be145c917806f173126860e586fd04be145c4d0922f056e01bc25949a18dfa097c4b68703271a1b8c2f88c1f06460c844d083cb07de3104037818324fa57647048c3a9343097c191832125ce01bc0c18e09186d264e917806e92db0c94148911912da0c8415d870b03b204bc4c992012df242941d449939472097caab94dd075125b64b6911918d925b6598896d188125d690e81d1064206a4489496d887610a4148804523fa322a34ec96d2db22bd2132c69d04ca45ba165c2cb084104ae0ba94f3025525ce5c88ba509a22ea24b8cfe900f2485a095d6b305cd042e085812a92d3307c60b8c7d28462f4a4a9cb832d7d25361e58fb2925b00ec85a47838f06274a45ac597116924a60ef81e312fd248e18e8319150d240e01d8a148c4f2a0453e862714f123f62a18e8901b123e634484ae91eb1be4152939091df1c8418c865923e6245a300c13f03be136c2c081230c01239e1f490e491cb165475b48e38046004c11592bc91c3157c98948dd831a01b2405cc45250e312c902880b24d922d62ae83e90b9522c611e95d0915b001495548a78a9a49741c98c788ebb3f14bd842ef80ee3eac3ae88552422029c1779592914b163c2c68e929147228c6938cf5072a3472451c8a3072e0e647bd48a39e460e6c78d48879fc630a4705471594da29cc5418a7d12621c544bc46858e1a1a148ae81b4910354dc6254867a2ba19340da861d212121963938606909341d4238482181da58943d7481790ba0cca408cecf203920262a992248f0f1e1c954827c8fd31aac9e84787a65e06ca298c5310a564574a3847819d1209823bdcd3103b51de61218bb48ec7097415d475b847208cc298859d064e33823a6c2432e1a3e52379c7050e161f14b9684bc8d9f00ec91f8fea8d532aec55389392cb62b0a34ac68f26c51a2e90a91372b2518ee2ea86f28c4f25e424e81eb0e3614243398451027e453499c84392735044e0898d6488072a044bc8a7f14e62974201893088df11cc23786f90dfe132c8e346238df617de0e781751aad17960d9973900d9161680191e5231d16060b390ba833716040368387284a512476284772baa125448e85852a7e264404e81e1131a066c481897f04a225da2c2c387284a512476295d5092a24742c083cb017e01b423b8663070e0f2cb1f9571267516061c394252c625122277c95d122d01b60368968893f1244512406d80da27e4248862316090d8e0f4848b294101b603689f506c61aa2201c0c90bae1612036c06d13fa0d8e15b89e680db100c4fd873106c627bc25091d91252079c036849f13e640f44f6871d06661f6c406840313f613bc1b090fb04aa2792277c36313de12841d3449f89420db47ff9801081d100e24f89e90cb2100c4f693c30fae21bc1b189ef09425564ac589fe893f0aac4f344578baa115a201c3632a9627ba1b1c363080624a40ad89ed0c4e175c2fb4403893e097c4fd857b0bae27945a6825713d90d8e201892904be27ec2bd8362880701940f3815b13da100c4f48fd1294627ec3bc82591f461d344f2440382b627b415489e682b7079c032849f0e3a543c866406d8b0227bc03689fd080627ec12f85e1125227cc065896900ca079c7f787650eee528c4f4815b272e4ffc15489ec880725a4201892900da27f42e9858113de3bd4432876900ca079c2c28fef01921a52201c06d13fa16044f7857b0ba625a41b1c25b10ce27b20abc0cb1fde0d8c3b1406d8df61c14201869302ae0adc29c852b00da1a2c4fc88a50c9e4764367440392d2055c2f289f3056e1a2c4fc858113de1c2c38086fb094627d486584ee82af0adc0ab85e913e61bec38587010ade25a434589f90b0227bc20184a313ea13be9ff812f2c91100e4b48581080627ba0abc9690d1627e42c089ef0df61c1445281570d2640f415b80192e220c549ff812f092a36ca0abc9690d1627e42c089ef114a11dc25189f5027e1d6c00c863b13fe4ffc097877b1ba613bc4f8928f22f224a44f9806503ce032cb7a81568ef727d44fb8d4129a637723adc47712d201b44fd858113de1c2c15882b9002e27a44f6950d1251100e9ff812f092a3742036c68b13f216044f785d304be17842f1892913e62794065896900ca079c7f78763100e58d420189f506c2128c03681c7249d06fe32b86990826474c40b8819104220fc0df90b08de7032c0f393c30dc34ad43ed8769101a4e9407645818dc225a42c086fb23be144c4f684a12a0a27d2370c9fd0df625a4a7785808d9f212431f8e890f3d16064fc85810d9e27e2345c6cf13fa1a2c4b446a993fa541435446cf92d2427c354c62313d91a2e33985818a12124435489290b021a2c4fd46a98922096c582458183d61c7c2e988a7114654044738831106e20f481488071f4621842ff85470b0227942f689f321fa46349a0915100c60f5c03c8c450eb6029a2c0c54703d613e418f80c910d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344636839b17a503460b7809b243e307c2b482030b2203446498bd918be49741c9833f0b1a1e440ec85270c1a322a068c59101a2495c0b7809b243e152c5ee8bd10d7e49222a5c5910726152a2c8c16f01360fac1ac454b83b210c463341d98e06074404d816f09961c2c0ec835d18a21e94294852d13f10c9660b854b013605bc38586fd0c0e239c04d80490be2301437e870b0c0e486c0ec95670a9200bc60f8203064a30c407e82110f36240c2b4892b17be2f445e7860f067e16443c6492b983e080c6428c2518ae183c04049038136011c60f8bf917b63184029911a8a93153464b4325802a00440b78c1f06460c94915827f0a9214cc481838100a624ac63088a7189d24ae88d80ff18cd0b3616697228a97026c0239027240102062c880808a93026c0248047005e307c1018bc917f62fe45f08bed17ca2fd42a4854b0b2218340404903813647245eb48c587960c8c193925f24a230922a5c0fd01fe2f9c9158bf482df0e1c0b78969240505be0b7922f013505be0b78bf083c3154c98b416fa04e48042f88387183e31f42b48c170a9a496c97b414183c224ac4b3409b813605046208bcb08922f6204dc141013631040b78bdd118a152a0b7c141179a05bc6208c09070e5f6c4ba854b97b2111c5ef42eb8a9645aa0a0cc13183e014c620809b064a0c8463e83990282039459d867305760a34147888917fa113460e41419882304c04d8c7d02820c9c3b54141983e0e642b485f10afe213c3cd925d182d026e63e816f17a631046098c17183e0e6402980370676080c7f582eb1ffa1d1448187910f321e5c3c981e70136027424b8fad0e861f3c39f8c47024205049828c372c16593c17c4b3b80a600dc2a58569073235f20b7cbf101a205ba59cc0fd02492cce30e91fe964f116c9414b1f8e425c52014c029003a049c8a249c5970a271424891f496275ee484847fd8b2241543fe9260909b014c584867910992c261cd8bc6909b21346f0480390061f52582c31d0cb24bc2040c33f01021e2a580c4830a192bf61eb8fe890af15242fa867710ae1472576c45b095d1dc61cc95d88ec31dc43b08125001e018405044e19dd63e043608f7e835707d40d5440189c2100422584331ed9078e0f192b282e30e4c02a817095d34174ae895772b852146360854f0b1e564c4288aab9f721eec5554ae7857e484a555c60f178915b619e856c953f27cc6c88033197929ae5cc85e494cf2e6433196f294cb02ac0ce89eb294929662eb8246948b150c5f491e30dc928f66bb8a3387be3d7a514cf4507a63d7a2a0c5390a81288694d957891fb009447e469386821a4a0dbc553036d287e2a893a6942f152ca47458189b6160206dc0d11bbd007e00f80da91eb1ca447648718e0a23d20bcc1791d951ebe3d7850910e103662f380d892cb097c4b24a09808a02e40d180d11b851d76068875c940714b4bf242c9859242e23f2c5470fc928068058b7e93ff5584c0149f7920a35622d9c5510b6527d61ee97a493cf0c8cb6849218abe5a12393c1f3204915062a0904081b7004406d45998a924fd21e0c7272f2d09d60689172846f0064a7f408b811608da137c0491f4d02361e3808d078107860ef81e103c62482075c0eb13fa486c4fa826f04ea54aa137c9fd01d6171c2cc820904de5ee4257491b9c565b547104275849616648d689f684df25948ef872901d627d4130921b04961c32075d1e1038a27f425085c7221a166410480eb13ce09bc9929301221a4c3ca8489b484df4c04011841f04574c3c4ca40eb81d60fa44b2806e81d7477c4b2826113fa259407583f3073a0d4c8f081c9038e0824115905b13fa246c8f081c7038a1ca425084a70b8e443490d826f025e09d408d824b2f1509d64b282cf04ea19341b740eba21a46b4043946f25be1ba407583a293eb1aaca84905d13ea4c024fed55913f909be011826f252e4c024fec51503ee40f497c90530aba156ca3e89fb2dee27f44ff83151b5d27fe16e904293fb4be42ae855b2e6a232c83a904293f75424a5c49f988b638624b2d21b12ca005a4fbc2372ba227d600994e492cb094c992855b25f225949b18b0692cb1904104855b0e4a16643688965160e08dc01182b1290d0bce2ae82f283070c440c149f3806a00fc65549f1963e2c744cb82b9090a5a424f7c39b19fd0b36166979a8e471c8c38d871d16b91c8e5c6872316bd27b601780b91a5127a61fd8ab893cf4cfc82e8ed107ed13862008de2836f0f5c03c90a7036e16341eb86cf09c2435240dc055006a0bac1088889224a229c0f387910e3249ccaa0421f806a084c3c9873f0a9a15a41cc881b043e279624b9316843f15a4029803504261e447d6821f0f261cfc3cc87550a9a0e6440d8069260a4c5c38c943e93a732845bb8d76939f5c4496b49cd9d463c8c9b98dc0936b0d0c03649b3839e07240d649a185d23ea40d9806c92eb0a44054812f221a4b024b6d77b29be28a23fcc5d116151f8e2e1962711211c1e380935f26ad1a4e103927688df00b45b185d126aa11ba239c7e10ff21f8a143c6f90dfe1c1434240d181a2075e37e957481a31a4c90081d7252a0a1c068828d12e903464b6869303ae1c0c38586fd0dc6456ca6583cb016a0fb4bd9889b070e034493f428792da1c0c37e86df03a248743818321050e0c8c61b8473016a) (ReplayFast.packedGroup 6 0x2c84b0f967f06dd1ea64ca877f8e522f7c2e283e92ad21dfc2118513083e116cc0f87a9047a12841aa9563117a0ba422883ef0b4e501c880896312361aa24b1c5c501d644345f0910d0e52145c0e281c90b8a03ac04a910113da37642ab82110f221cec6558dd5240a37123bfc72917be17141f495690a260d5400a835d0942107428b81c912c61ea411e8609021e1dfc5f3cd911c5e2f962258e288eff44341f483ef0b8a03ac3bf8be197c22f8eaeb8d7a97c301b40c78a0c8eff1ca428983e90b8a03ac1ce8dd90aae37546e58da711e21dfa5efc355220200ac39488ed0dbe4cf435386a51c66266400a814706ba128473a46e38dce5e5436f4401ae921004a548dd886f72c84886812f280e1ca41bd86ab0dc61b7c1f480eb0a2e55a40e28bd912252f76b2f939086f74434a03830f06f52436109890c97632ec4b994bdb8bd60982590d45512212c6e4a58b0d1642233458d4bd392da09822f5c5eb049d0dee88094070e521b9cb8487c504c2145c0e480eb049d0d56a0385c70abe1b9c39486df0d5644341878bd3267a41f4476835506a214ac29491010056144c28b9143038a071c0e482b7095e0eec1fb837b17b34fc44ca43bba67e4c2a1c0cab512fe2acc7e88a8686f70e042078ba506f6046c1dd4381a712006c011838117af266423a4bd3a21a171c2af86e70e521b7c3559407051a0c3a5e8d25d006a306a5e7d38907ed2f3636e8bae94cb35141ee8e708137026c5324a45813629125e5c09b2ee50a1e04d828688df026c23749538136254a5e4c09b2d7d03d604d80f48d0b026c3424bc581365ffa22ac09b08a9144604d85108e9b026c3a644d38136134a5e1c09b1f892f0604d978c8963026c258440d813610325dec09b1879106e04d841a9777026c7264bb7813634c25dac09b300d23ee04d88fa9423026c508496f813625ba5d7c09b2d952eb604d96609437026c50d42db81360b6a5d4c09b1dd92e9604d8ecc9457026c5154b9d81365e2a1e0c09b07812e5604d94ac9243026c4904b9181365dda5c6c09b2cd52e2e04d8f14970b026cb3b472781361c9a502c09b14092e0e04d974c96ff026caff459b8136166a1e1c09b07852df604d975a96f7026cb954b77813654d25b3c09b2bbd2d8e04d972096bf026cb5e4b5d81365b0a5a8c09b2d312d3604d8f349693026cb704b078136599a55fc09b2b752af604d9588954b026ca954a978136539a53cc09b2949294604d8fcc941f026c91d49f981363efa4eec09b14a1276604d8b628adf026c2b748978136225a4dfc09b23c5266604d91c692d3026c8d84967813644aa4aac09b21e524ae04d90f08d43026c3504903813641ca47bc09b20dd21ae04d886a91cf026c7de470d81361c320edc09b03b511eeb75970b08f62762462c09b1a6d224e21a97e119d60e64be197cc8ef7026c3bd484381360674b7f81a316c51f361d393128f870e741f8428b85163ec2119c44904651ea604d944321e11e2e4c7857b1319121e5408a7314fe29dc2438a788e171d147254703957a2eb455f46e183ce442a34fc1e9228d18c60f685d501961b8448b460b80da2a9470f4021a69e283c01045d9813649a407191b08b231bfc804454b84962c1a24cc1df27d5023e24c857b011d15261598a7489831d448e78fe488831534b0643cd8c7a19142a1432782462662192c09b08b61a82191c44108863762190d023035d0c5e01f87cc859313047a383cd1ec108fe1f5954c8467111c6ec40178136005a045c09b0115088e4d282f112d50866ba3851683a3079c85e919483970c7c421416f87323d92068d13b0745026e04d8c16814301e42c6878a8137072c050809b02de2cc42af835d262655c45ed92570026153410887990ebe0f2c5e4809b02de2cc45e58323064e08cc0688bce839705bc04d80a10abe4c4c9508b310646072c0e88321035a08640368be1181a064c600828f061d086604d855f02de4c4cab88c7d24ba1e643af854d079600d41918327043230d45f3818f242a1b3c610925f185d08660b7809b0abe4c4c5f880fd0a9a026c0b7855f06ba0054ab88c1f00a62cc438181d12236086462f84cb1dd210cc62d4219a4ba1e643af80351189075e01a839b142902866428c7d01422f4a068d215031e2f62050c0d1182e02840eb41d9aac614b48ff41d7983e15a42a4925d0f261cfc2be902703b102862a583250af602840eb816f2cd2026a0ebc321137e448c0eb89dc814319dc068854b0af6305c2c88477006a307c2a483250642019410887911f5a311c09e80a1019a086412f893684330c848138954819b56b49a340a1983e00d410887911f5a313462387bb0f3619dc029856902a60c5c30780fd26e6033419f800d014208fc12082c8814308443cc875f251205bc04d812306b20f2c05040cd983e080c293873904321764111869f02d603345dd87a8862f054c60f803504221e447d68c47189a19d433b80530ad20c843a887c30f7e1f043da87d30666182c18b8631183e080c29385d9048a03340908738862f307c10183230642090418b852704462a5a305c8f704be224a18bc3170c16183441f8bc324562ef2164cc1f17820b2237ec569101d164660f856918da0e6c33c8c6a81a303445e9854b983e014c60b854924ba22243c980e50e7e4c140ecc5f12401034660b8549064a)) (q (ReplayFast.packedGroup 6 0x180c396805b056e0ac4510814880b709548d6860304ba1cb412f81330dfe5cf403782b708ee07341b2838b118617142e191552d2221e40c1805b00f605d41b3438b86ca073409982b704be01bcb9e825d071621e47868ed4871711dc8aa969086cf097c0158311034e2d34bc74365856e097c12e80bf0796171418a8424839b04ccb9e8477056e097c037860304ba073405f83ed0b8a1e944e781c9222a2c8a0e6c133056e097cb9e860304ba1cb401581cd07da17142e190e308125e8cafc86ad0622318c5d28f711a290736099825f00de5cf40e68c49045e443425541cd84be180caa280bd008a5cf415b806f04aa46b412e872d005623942e081cd278249342048ba5136d07360c18a728267097c44b865f0cc2224405f86630d1201bc15b95ef28fa27c2016c36518a600b40e68c4302662ba4023826f873a4442016c02d04de301a016c02d18de2ba45998c69085e31da0e6cc6f005b00b421f8c76805b301c0168133034601149588c77084e31a2016c02d02662ba40e6930f015e429462141cd839a04cc022847715d20d9c9588c430abe2cc47c2851517465d74aa896d286cf0734099804503520674121884323fa310c0998ae90abe2cc47c28219098e2e8a0e6c36518a500b61b3802d180d052e0fb92b0805b04cc022802d039a068c958402d82662ba430e906d029600ac087804506ca020c016805b18a507360998ae90c3a41b40a5838b039a0214504438b95d21874836836503b611a421d8c548297043c02292b12eba06740d1971b1d3e052c0ed4367885231a21b2cbd518fe0d9462187f506cd0d961b28ae90abe4c4c0994365870e04cc0238ae90abe2f5420a922f1f663e143f78c8307960ebc62c428b8ab61b5c2df856f0a8504ce1b28c8318ee0a2c603813315d210bc634861d07160a4c933438b987231dc5f98193026610bc634843b18de0a2c6038ae90c3a47fc629834b07b62c2c60c813317e613fc27e8559241a14043f080052a8d0d9663b81330516301c574843b085e31bc634861d23fe314c63f8bf3026600f41c5838c851704cc137c44918ed04ce5748133070e310c598855f180e31fc1ae8bd504de00541c98c6f18a62c9c634843318ed09be5ea839b18fd05a60bb81f7035904ce0998bf315d2310c603816918ee063c137957117e631dc0c7826f15d213fc27d84fd05160d945208a3f094256121b2cbf318ee063c57484fb09fa540c96a8a37148e31641ef9585190655eca9788b48517063c27f84fd09f2290c524836d164109be574855f09fe13ec27e84f904de0d4c1458a431166293452483b72b6645c2145cc7715d2157ca788237245a10cc634426f89fe13ec27c8a2d146245e4517416982d206145f98c0700722ba463b81b3061a0a241808c191866080407e826f05160d941d883e90ffe316419f80790ec22f521b2cbf319060fdc853905d0f324a14613428b89fe13f427c8acf15922ae4a818aca84df0f541ef8c5905e6320a0b4c18517e6301c574816918de2f5463b826f07960a2c413882d0fd61e6c1d88bb119050a2e57484fb09f213dc35b843317c109beabd8c190aa231fa0b4cc77087e301a099cbf315d204cc62190a516620f2c1ce8bd518fe31bc63b8c1902d204bc0c28bed206a20b20b4c29115d104ce6298ae909f613f427c8c43214a0f2c63f83650fe21fbc3a088290ff60ec4641854718ee2f7c61c82930266061427b86b70c9619cc3088bd48267012457484fb09fa09bc145813318d230cc07b816897db2ba427d84f909ee109c35b8be1a93e31a25efc4fb09f2064c36284f6875f1fec1d7441589fe13f420a4bcf835209d2574cc8718ee3064574843d18de111c6218bcf18d22f7c62981d9873a07625efc4ff18fe22045ea4bcf886231da5d8d0a71831154692e932918a50e362a8838c964331fc5ea8c5306ca1fd63fa879b24ba30621d8c3cb07d20ec462c4b0b871631fa574c44b180d0f6e5f98c7707b6310a2a8cfed06c90e362a88c2a86cf13fc27e8055071a0d9a04ad0db0129273e18a89ce94cb29947294a45a73a29fa342c55b141e1b5c3424a29a66e10724b1ca291ec922f68a18ff885fb05d417e81ae8eff46cc13046e183da535a2eed40300d510664ec837e82bb01940f38835106e1ddc7d1815d03821b821bdc7cd07490dbe016841928cd0d562a990d3042108de1b78355220200ac8868729117a171428b81c5046e0d4cb0f9709200e24447d0868306f604d4971877e846f22f41b787292222004c2e288e107ee145c0e28355220200ac48891432dbe177c2ee8fa1026a08dc34148bdaab20dbc34788bd11c244442578013002a258c31e828f06de0d54880802b0e52145c0e281c7039229145d88ae90b7e0fa45858ed11dd12ba639485fd179e1b92522c46108b6291409a856f2aba4e2450283f692c70dbc45e868f095e0d5434a94070fd922f61b783550d2a1a3c880802b280e47840e388bd22ba5a249dd48bd873a0dbc1aa8695221a440414788bd01d62ba43bf48bda2020d541b7863d23c20724a0387a980560984744930a86f70dbc886940706f6415c187477f86a63f241fb437b86de0d54888961f0c990dbe1bd9101280e1ca428b81c906de0fa4373933d06064174590930a86df1dfc3948517038a071c1aa851306f6440488687a90092295cab1812d07ee) (q (ReplayFast.packedGroup 6 0x26c386889728560a2c0d982a70c3e4bcc160837920c60982153c2a701861b4436b809b04a6156c3868f3b112e50ac884841a854f1b4404d86dd112e0a2c0d9834716620a9c13082b312ea0b421a3c6dd05163e440d986d10dae026c38688970ab650acb7c83470582187c153434784c207d415988e7235e01ba153c6d10dae026c38686dd0ab6225c2a5828b1f223e5406182c10c7a445c12882ba85171b4436b809b0e1a225c2ad942b016a0fbc153806f05150a9e36886d701361c3444b855b28560fb4a2f80b50dba18748fc82c129d209840fa87088517030c36886d701361c3444b855b28560fbc8868b99096651e2099c9df1d59026e099828b0dba026c0d990a5054e0dd438282430da2167c1a382910d090d1ea5f806f08c50a2e15386dd01363e440d981330c321c14121855b0da2030c88685bf2ce60a2cbdc8f97095a46a41a388b520ba0e7c1c4824f053229ca1a3c0c30dba026c0d987050dae0d1c1488920868f026c1f942a781361b749b2409b8266186436e824301860a9c0d1819d008a0d1c0788a79016a026c3a692750ce10d1e15392e9068e47e41ba86dd0486156c061910d06e216fcbdc84ad28f10dc615392e9068e47e41ba80c3221a036ca3c846509590a9e1a383a1054e0edc15386dd29d20d1c38286d703e62dea153c3c304b61b741e18eb90ab604cc1d085cb2c3a0dd42d3910d04a6521415383750c321c1436e86d701860aac1b88a1128f10f0e09983a10ab6326436e961d29d2186406187a903ea2554a6e806f04a20acc20143a18dba5874a7483470266186438282430ab61b4436b85bf2ce60a2c05a80af016e5ee42a183a10786376c5e5805f22510f0e09986dd29d216fc05a855b048618642a180c303ea09842f5950926c646a21d0d03913f246a40fa933f17b50d1e30c87050dba090ca2f8503068e165c2b8866b228206cc1f6881086eb030c36e824306ea156c2df97b9221a277a1bac1330c321b74121855b0186443464c83a10ae20d1c2a183c30982277c1ba8a6689833e440b981b304865bfc8ae43c38dba090c061910d13be2e641ba899301e21c9a1d0c6dd06e211dc061910d07422e62099c6190e0a1b74121855b0b760f04bdc86dd0b8a097c2ad86d10dae030c1b887cb074e0f0c4e381328787090ca2f95b70eea0724b994133a9a651e2061c63f01861b4436e8243026616ec81088968267030c368813315790dc691792e7036504ce06186dd048618e431f864105823f4c3cf81f3285602d40d991eb2d26131c0bb80492b39030e31c863f0c82130426e82c1026606ac3cf81f30186131c2f483c30e0e4d5c832858307f506ae12f802b1c0104ce099830509ba06ac36986390c7e0dc42ef907e86e304cc18584c10d1e0ba488684fb07520dc227dc63f0c721374160879f09825b141fb90a486e340641fc8370818755bc06144f9aaca1dfa26ec1330da62af2260c1330da618e431f84c105822af2260c1330da62af4099830b0c7218fc26e802b0981137634780b1016a18fc1af947d0752190453942c1847a0b0474444c780264d420d5c24b289904ce099913d0d5606ac043946b157906ae09991a90c8244f435581ab1f2e28e4a359654835704cc31c81750d56090c31f81ab26ea2af474484c19c020982099c2b9026613042638b83267d131e0c1868f0c7e443426380b5244e0ea4a3e94492e45131e31c863f29d21ea2260c133012e0ae4158868f0e4a406c1218641221a047493491f92636067402281a3293604245288a79018a1ebc77991cd2f365c1487f80ec82671c9412186390c7e04cc15c8687048618fc32084bd03663e4451c875b21124c2a24fc0ff2cc500b60168b04837f00b40df449d805a23ba246c02d0d7111ce0169012887700b48ba442f805a56f207cc02d01f110a6016913e884b00b441f4415805a1e220e1c02d03851026016874687b700b437a43d5805a1e3a1dfc6d90da61c321dbd2a91dd10ec62b48472875f597c81082ba871b260c567849f15510dc655c848d2dd90d9e0d486e6868b4434259417ba23a519a046c8d909b9012e30185c104be00ac2cb8b7720421b545b38bad0dba097412a83672ba202344b7909d071a4f04264935f038a0c3c88a828d009643942548344809702fc015837102f6012c1ce8400871b165c12f83c70026006c1af806f177902365bb8597011a188484e840f039e04d4bcc408d84be00ac2cb85c10daa2ddc8108b6705f602343ba840f2a5e073c09a8b8d002a0d7c03788f907172e649b04367a0422d9c481914b08422304264808c85f7156cac141cb8e36247424e81eb027a0d9c0e588350a1a4ed44a382fb0613428c03642fb8e560c2c0fa95b7099e24fa0e5c02d06ce196409e871b093a07ac3bb87c110de05643a8867d12620474131862d052a0c2418382fb04ba09444a3806d126a250c49783bf0d3620e40e54367827a12740f589372862251c1b3838d0eee0e2c0ac806d03224e521c6c9370fae402a1c5c13d0eee1f0443781591262047418684c086cf04f424e9079212e14841748835023a1f0443784c112610d963e0886f0981073651a8b8f09e628c20c1c05b0e5a097c01586390c7e04ce700860680b7016c09981498e5a1a1c4df868f0ab6097c01586391c022d8a099c05b056e283a02dd22f00b501ee5bf831280b7) (ReplayFast.packedGroup 6 0x1574015827102f20ba418a831305020adc2328487222a59f4231448793be1a02232cb6d2f7257da138cb9d12565ad20bcc6030c0a16f403783530aba00ac232860b2e2205e415b8271025a2d7c2a1846308020f44256446580de0fbc1f483870b4e3b747698e8b19b6381c7248ed91dbe356c0a084b70ffa00d450a8aef155e1a6c364446380de00a488a81c52a7e0e748aa85f10056118c37f87e288c7477cb3c82e50c16336c7038edf114e3b22014c06f23be53c41f783530aba00acb9a92f9298a50bc956838f04c21ea495e81cf03920374b3c8517228a00a437c841b93ee0aea206c2b3025d0fe66af8f4f08563d8a11fc047047d01ee359807a83873b840c4c6bf1db903fe5e7823280a303fc1a0858f0aa601dc01d8211208e43549238c890f221e643ca80c90e263ee4ac7875f05de484490a869b031e06240c386cb11061da40e1805101dd0c6e18e831906362d021fac6c7135619744ed43ed9a5e36e41ee8dd6878756447f343b98aa61b3a17ec1f505f90ede0978dd8874b0c0ca8843a1a4de46621cfc687077e18e431f8e88807b00f401b8043193908c6305971102fa50a42a18231223d0e460f681e712fd0e367b086c11ec50dee28b84aa86f304fc9fb409ba272026cb2242ff85160e3a0abc13f03ce01940ab42db899204d4adc86ac859f2bc49d18ab2854f25643708b60854b40bc94942a3874a157c1bd427d84fa0e5c1ca8d2484fb3c841cd8cf28397072c499427b8aa620bc35f932284af251449981cb1281093635f880884170f6471441f9806a4f8a08cc999171a117408c419784be00ac18885911bf9060e68886bf1a1d060616484c282331ab4386408b84b60a1430f818305760a8c045809701e603c453c8b8b203e05840c0806d12522a0453d8a7112f21c7426d833322a6065a045c2850306187c98a82850306094c0fc95d105760a8c08c915d011607cc0fd83f5203227440368aa9254e2b3a0fcc2850306006c880941703f24bcc0d98a9c83f31aac86d82e483070a1400d861f0d0e1c94158818282330a1400d861f161e1c943438119030709ec830802305b504661588b0e8037093400d83a90036093430f8289279e1b74105855f054e193408c937d04f6400c2c295e3002a008c00e8fb314f20fdc1bc83bf204219841dc83a682330a2430f82b10c99006e00d82b1003618fc06186d3049a187c14486d91f2e4df413d90030b0a578c00a801d177a0d7408c806d2836371c3814119803618fc30f828904f600541ae90031f2e1f7a00dc2890036486417f82ba8037006c15283be80371b7408c82a70306006c126861f05124f3c210813503f209f4011837907f2406453a41f985d20bfc0fc82610bda121a0fcd53f28fa403a08cc6d90232006c12686dd23b22e2430f8289279e19342af8875054629e47c389e88233006c12686d923b22e2430f8289279e1b74369820b0ade2c1ca0c81f303f23aa4202855f28fa0fc4861949509ae271200dc24d05121b6436e86d30c3e082c3378fd7230e0efc08c8fe30ade14c421186ef080a006c12f82530bdd006e33783bf049a461c1448fd71fc6187c08c84230dde101436986d9157e006ca3a86dd0c9a157c0c183fa849b1b641c8882501520e441c6861f05124f3c12682a314f109361c886d9104a097c1c6861f05124f3c10582cf25e609f4b0894f7002a008c00e824d01a2095c36c86dd095a14c43379383077d095e12b830e849b1b6436e86d321663f4c126965907ee3eca167c68f0c3e0a241c886d9104a0bfc23b86dd05d203441ce83fb059d0e4636e82a703060a241fd887714e90e36144921905fe482a167c8772dd90b2e30f82890c990a9e0c182890c3e082c2af82a704fa09e4b088015004619347d9824d07ed0a9e2af861f0512082c1538e010abe555c32642a78c3e0a242af82a7077e1a1c32642a78c3e0bfc2af820b0f01060e14486d90da6051430f82a705fe4e2c13d818304c219b4165855f11fa51ba165c289028a0a9c9c582ff03060b3c130977b25be02fc04b86d90da60ba41f8808905962afc43c8b1a85970ea430f828904f64f3c36c83a3176a2c9c09a93568307187c1448145054e4e2c96f80bf05fe4f3c36c86d305d2082c31685f103063c5c1df85d30bc638042f0855f1f1a0fc404496df13da04d4165837587462c9c1d442cb87962afc43c82cb08ee2a044cb8aff12962c3450394d50e3a048c066902b2bb20e446db42a78c3e0a240a2938b04f9093636c86d321663f4cbac41458c3e082c06182a706160c3436c83052c2209f413c8023003a05141ba838d16fe09341df8f1729c614c41e4438d854e0c1430f830d2c2209f4011837506f21b64369840c86f3187c10590ad26ae157c7544375854e187c186830504fa09e40a2801d00463f8cb0886d90da60c2c17480c3221a0a942068511049a2dfc1ba87a90abe0dc41fc90192dd90dd630f820b1c0217842af959d20320e32126c24d06f220121b8c47713710a9e1ba92f3074253a437b83710e020a9c322839f0c3e09f429592a912220eea1d0c2a70c8a0dd41cf92f30a5612f4b9281b329d20eea1cfc61f055e09e21bcc5e101c50dd615386450a56187c355837503ea094415788fa86eb030c1538645221a43621b8c7e925e606ca1a3cfa52a010a9e061936285171b5c36886dd0ab6)))) (q (q (ReplayFast.packedGroup 6 0x157c341401f803a007a260c25f098118d6a0b86808c5f1f14a9246258cca3842310c533140506fe26c81be841308243ad448d8bea123229cc539142118661948a008c0311fc300461183aa1d32269c5c709a5034e12180d28bdf1f9c1a78f0a8bd31c0487045e3851621922cac46312890746231893083830194b1b81c103a1164623b91d88b0b4bec3c344b18a2212c22b9c2ab16b1130ea5b8d42885b180c44b857311c90d5e155981709850bee19a96aa81c706cc52a4095812a43942ae835f002a489c97385f11172181430180e30b7628ac5c6899505f60a2c4da411995522b4c56595051305038e04a860521ca15742e789bf0b2a49bc17992e70c06038c0ff83a70232131423393f282332f0446b8f571ba610b47a740e3812a18142ae8c4924de0d7c00a92e70be222e430180e3023226520d6c1b3136902562ae83570aba42ac0d681ff012a157493a942b0b9a24ec2c88b770b0a1524b9d45918aba49d42e680950b22165e145806d2a860d0a2c8cb11037916163318549144e0e9a0d6c5cd012a157446992e7017611dc49d85490f52073c0e491e1035a01b41a182e92dd902568ad809501764b9c86d94f700da005c36e8342812b456caad825b002e2df4343973a8047009401180131d3e02522b8c023010e4af22a8c6ab2cbe279a2a5d11323565a6c355802317b914f659a86332f4114ee2ab85531ed114c62af869488e704f414d84728167251c4c88ac715f202cc57d452f8fa24f72286d35f2aa2519a280c031007632f201ec03d181e32ec0188d3a89ff1c94321870c89fb04bc061913289f738a401d8d7489bb1874b3244d78abe187c0d544c7941e59ea22ac1ed08a913062f185e12815126e1dd852681430cfc050415d893605749e943b7a8360eda255c8130fa911c638e87191565115638b910f2c5d10561d383a301a23ecc325861d046e51fa1e8cd5b1c0e3b7c6ca8e8a851317141af42598512187c00d864e833f0e6c426417f87363782050c0310a8e0282099c4150f6a0912084c53d0a5e172a071c68f2d9d00a60848455098205fc0148603074e038c8aa819f0dfe04ca014c06f0aba50bca628029074e067e55284ac826711540378109095601242ae82f3005604cc09791fd25b25f1c0cf86030c0a45541d3847704b20cd4bc7831084b35a4c0fa8f7121f1067e97c94c508e2130c7c8413388aa13040998109051a0f440cf80e380de012498782f32c2a096412a91ab01c50966aa88259066e286a1e8c28d02fe1154099810907a20e9a238d2f92e6a2e1419c87a887a301bc2ae83d1285e5314552838e87a3455415b890882ff115403784c1021212ac024855d005605fc2de86030c0a5ee4816828d07a2259c3f143d1838e07547ca8bc882ff01bc09980490aba0bcc01592f90052233cbb583d108e22e12084c45500de130425580490aba0bcc015839d02660424ad9837302fe581c33192f92e6a233c424417f83fe05fc30283d082ff01bc09980490aba00ac0bf85bd137e11c6337847089870cd46fe4471871e0a34962417f8b925ee42a1860312563d342a08471051a3e5498741338522283a084c1330982130c2de845500de180c3028ba90be20e740ff84ab00921574015838704ba584c0bf8109056e277c34e8d811c6a3dd468b8e77006252da099c4c30c06115403784c10c0a2ea4179855d00920e740ff85bd04ba00ac08482b705060a340994109941e4b64098967b02125fa2261c45500de12ac024855d25f2532ca178a27066a0cdc15996930819130622a92e700dd12ae4c9845584be173422a825f0a760a4411d448784860a344824463813a01b2205c18d2b2a002c7ea43bb8caa1a5c317871107aa4db21d6c04319490106020803f273d0e0e52e8a7d126256c453f409980720e0c092809914450e0e3b6879723d909fe0868283235d030668598191ebd02ee0238fb306ee0eec24383832206030413f81c703aa587497390ab0176239c295852d0846405c0ea93812c3a071c12182b3056e0aac1d688c312a50eb60ea840b2c3a0d9c04b84770942118c1d6982084ff0e0c24383bb008e3ecc1bb80c1244e02ec29682b705564e04255842304fe036c14a44b79a223cbc717881b1ecd09fe990827f230646e40fb959e8957049c5ec8294875b256ca2383ad12e628940658bb927b61b82243c047077608140ea81a703523ecc913852d176e2652231cf4f1ec6121c82240bb808e02ec23181a3263625a408480f101b5121e76e93210f79118e05d80c1244e14b40238463132a108c011801d1d7202f2231c0bb244e14b402381a1034e08140ea877b1329045e37d930a8177030405d812f132902ee913852d1452108c22f80bb022e29e21e8c3390e6d0eee05f8383808e3ecc00b40c1818205dc0238377244e48bc295852d0a5e0e0c11f80bd11861bbcb6990e101061c048a1877b03ea0eea1c1c17701e203cc055877b26be5cc499340c1808e459c05f80c128c6431407880f3010a5684b6986250ef508165a481a717290206102808086ef55ec1ce83570a520d64008838308b6531c4ca4313807e4a020ffd0532a7e55f4aac85cd25f25cd423141798e521732071c6030c0a01bc2de83ef07d20d4c2ae802b02f218d49d6854308c60f449f986ff0fc60ddcb698b8d0046038c0ff88c482f3180c302806f0b7a) (ReplayFast.packedGroup 6 0x2aca066c0cd158605eca788af682f705ec8ef8ab282f7078c57195051319055ea828ab2819b078c571898d027e12240ef806d02f64404a0389431566055c56d917915d6059c09184db097603320efc98d03c62b8c44f8af72586453c559417b95f226340f18ae300da0a845598eef25862bdc0bd8aeb22f24a3c156417b8e2e26340ef83310fb61f443eb881903c605ec57142a1856a0a8457542b5931a078c571884122f20ab64a1815715b50a864c681e315c61a6430080650559078e4c681e315e20ad457b909f28762aca052c13d014a3f9434f82a11c764d1a15ac1e315e21244512821984322aca0f1d43b156607a40f1910d15f229fc15a8af7092e18cc95c865905562a4215ac1e303ee128c92742ad84b6250a0f1c1e3056e29fa0f1caf714fe01b40918497055a2a4424c87770fae078c1598ab2855b0aac53f42a7a0be01748c142a3a5fe12444c64299a3021f1c5804219856a29fa0edc1d114e9070e7168d3d1bfe38a471793690f4e4a420d7c3cb017e3c4a0bbc1f502ee15ac02e81ae834717f414788f4833b21a48b6824482f71604378837882db021c288413781760e8a093c4110a05045e06188bc821f19e427a40f58f5e5e6c59a888d019220847d188370fb2503c9598ab081b7026c061933a8157070c771405d81560ae405581a3008a0adc4b480db018656e4316801f23fa04c4a4d805d26ba047407a903305462cc411d947d196e5bac7938e271a12206c7ac40f58156068c02282b712d203c402e826081b7005c06d40df87f2386a06dc0ab056e068c0228969003e47f4098949b018a01749ae80971c36268c4a884790e421b82055c045003e4d740d48243034602ac8fe829101b602bc044895509aa11a407a40db808a02ac8fe82b3003e4d740d180ab021e06a4121819d008a47f41488843074e2e64a4187232dfe025c00b81170ba211bc06d80df03b649c40628edb1eae511c04d82a6822f02ac0d48243008a47f41488843003e4d741d38b9920da14b43e6936081570114990801f26ba06a4055811714720aec1b881270c96386a093c24301363c4208bc291003e06a41218117024e210c1d34127803e0114990935d0352022404383e4822f4d745cc8e1a81570acc00f935d1472189c0d481a3008a25a40ea926926ba090c6dd93e502f6026c07882510bb20db45cc8f711ead017600f804500ba02ac8fe8dbb1fae198c3b140ab80ba0114990801f26ba06a40ce81a3052202ac15b8f1704aa431c06d80af0112255407a846907c903d61d38b9906b24d8206dc1a90486011442183488157097412f8993003e4d7402d8b99245e51f4b91405d803e02ac148805d245e18143018ba91195017600f935d01560adc4ef82ab024e0a440d4825d008a4c840ce81a31afe450c17180db03b60174484948315322b145608aa7211a2b1a06dd35d13be06a412180831086242444e40ab84ba068c0228969026213040558f172aae106a055c25f003e48bc4c982d0803f068c02280ab022e007c12f9155095a1a4447990e701b602bc15b85d8803f02ac14c84ad003e011487186f90e6a106a00fc29901ea02ac25681a323be145c37d801f0106021c985401f808a4c840d481a301560a6425685171f1e1bec37c870f23be0a4407a910d095e0e1c08b84770486067404b811d2dfe210c00f8f11043202ec1f5866d04c240340ed813702da5c0c15689e3124e275c46689c2855b0fd4156832d0fae21bc76b89d513c2233449242ad937613644d3416d863603340b683670c660ab21b3cb7316de2d1c3758b5282db2dd44ab8b6b16aa05b40f380cb08510ab67b389a9096d086614c80ab0352090c42183a3095d03d605584ad022e068c07a8291002d03d610c80f4853311dc44f814785720adcb7240db808a0f9c05e80db055a560208bc0ab035206740d181170d221a3c00b899306f5045e06e84af095a264c88691eb0b99037612f805b132612ba055c1a90486011405580dd0c22174405781170cfa12ca08bc1a90486011406e85d10112117cbe380af017618440a3931b052202ac4c9836705310376055804501ba47f4646819d14f2036c02280dd23fa068c148899306ce12940d4895508ba4c8441980ab023a38c408b823f0a662db42f49074822f12942088477048638c41a58351077a0acc3d7869d2bea113cb7e84ab102d0376022819d14f2068c4aa81db015606a412180dd09be11d425986f90e0a264c08b900d0566530214cc69d2f99045e0ce8a79015601140d189550352090c06e84df09664c84bf682510bb20e8c11f956c81bb067453c80db0346255405581a90486118442180dd0672045c259839d00de1f0c1b683730b360f241de95b72582158208bc2b901bb011499081a903462554121884301565fb42528ed48157011425193210156477c3f640ab8942037405580af22aa477c08b40dd8352090c0ce81a3008a1744b7f81db14f203748aa8298822f19f40d1804501b64e040ea84b3022e145a33ec2b707cd120e24191c3210a2c02336c4d52f8d19ae7b48f491c5e0ee46bd466784222fac9b94665a80e1b8a27ec89f025d11fe27e915c87730f5c1dc437988fe0de20abc48902ad19862a98fe68cbf00dc3b8456d840615b2308c1c70c2102462cd80908a83199c2a04571802615c232ec28b028907e602181f88c87)) (q (ReplayFast.packedGroup 6 0x5e48f081c92ab24434394812f261e4c1c13a82b7024e308c257955d2b3905e603789b717664c2c3d48a4b1be248c4314887912260adc257845102f219a40fc82110f221cec5b28efa82f308cc3a2951f1c7104fe886812e81ff15a417540d380de04fc15b80d304c203fc37d87010496438c117930305024b94b3c82bd038a05f42dc89ed08ee09cc19740ff84c205e4037813f0b4e03fc11782e926060a0497282bd11c627b413986a8845f05e4a65806f02260f2c117427394965f849f497fd0cce0452117c22f10f251f401395c906f908beb7b8dec81ff098411e8179299601bc09f8a4b056e00ac08983cb03ee4d742578451045e27ec127900d29d251b44d988791e3a5ef407f866903f2084c3cc8b3d0bdd05e609f817903ee538c117c301054d05e609f82b700de05e4257822f10f2116c449422f827e0adc0378179095e044c1e596f704c246cc22d8e15136e1d149838ebc82f3044c4fe8bb2827f034c15d872f21c613f418a9711283636c2069c06f02260f2c15582b102f2053416280d3027e0cc496b95291d8e3bc42aa8ce51c9e0ec4431413f81a605e40a682ab02261ca488685c7024e308c09797c923b9034e0bc866f055600ac08980d3221a171c269830f00561dac125813e81a701bc17480d302f2053415585a729960c4418a81f7203e51b443c86a881a705e40a682ab0056044c117827302f20b1408982e7045e053415580d325ae0cc6b888c6303ee469c80f801f29d10b9e03782ab14e509ce1398311062a07dca7e901e84e744342e385bf23c21b541878543038a09cc07582e6858b0aacaac935d08b25c446d7417982260ac403784af13fa05e45e9838882f30ac403782ab15022c344cb95051639044e198855b0b9a05e4611910d058a1574037831b0a5a15141b38113017e01bc130947d047a0dcc5394113817e01bc83a947d2f5a044a1b3c3310ab617340bc8c23221a0b1405f855d00de0c6c29685450a520d9c130823d1aa20dcc83a802710f25eb467d4373852a4fc401e8cad1b3e2e9c6c983718ad2014c9554367984644340978367083a4fc47db88a886cf02fc0ed8d2c82f30d9c19885cd0daa4434162855d0ab614b43b585ed02f23edc98387752cca26da0bcc3310b9a1ca42ae806f058a0d9c3b585ed0a2e077411e85d302f20ba4886855b0636169c98384af08a226dc22d887905b20dc427897bc86e32e1c95a8b5a86cf0cc42e68179221a156c2ae806f16ee1a2498384af08ba26da1a4c1ff094e0e3a198c5cd11a63264394910123be145c0e487a8865b2d9c257431b85720acc12d825d04a2100a184c68f16bd03067af80c1250e3ca2183c06f25ce171401441df83be59ea171c9c90bf24adc047907a85a3281455e42cfa87a1aacb8842cd85161f120bcd53f02f2144a0a3c2cd1a11045e88682b9056e3b5206dd10d0056045c30181e301b611dc0a34137826e0e9a0c1c1831a150ad6251955e855b336c76f839b1db50aa6925806e85472e6c1db42a1850a4b0214cd49104c1086636e85cf0b260a3c36e96c10741078e2e085bb20422dda0efc0c3141d06d602e907682d304740b4419983d23b94959417ba14e49747b2406f803201ba0abc3530a8239d200cc019002d04fe31082c080470b94b978b16803304fc36e824322020a2c12f80e50032008c93a88d302ae0e7405d90db149e26f20abc13f0dba097c011859f0de6226c12d8b7d0ab6172c00c868f12ca022c36882e105161b5c07283a30a7211ac1558c11287a518c76083d080470064347813f0dba090c880808b0da21b5c2ad85bf02ae12b412d87ec803304fc36e824301161b4436b855b12ca097c1d383a90ade22d40bd85bf07de0d4c00c83cd036a096c0118f11057505ee1d4813f22021b7412f86f30da22af4852922f282e17920abc19916ce12b209fc55b04be04fc121815729965cd45ae864682af097c11d413f84be0a3c11d412784861942088d2df07e503361be837f0a665522052ca7f056e02944c681e315c604fc0668af10222428a066c17b15ed02960528af7043203340938af8819b01b40668ad1221a2bc427182a2824f055c0938af082af033456884e90545049e0528af7113e01b2052c1e315c626340ab806d014a05dc1838a7e814b01b40528af1221a2be4575863300da02945788a7f05522a448868af90e22078c571898d0916470c439881d2c8102960528a91024e2acc1548a7e824f077c57c80cd15a226340f18ae320160a8c3eb84d110322bac09391d2814b078c571898d09160a6455986492586402c3eb87770f8221bc052429983be2be438d898d03d6033456881e315c604fc84c830b15d613442908483053204743168263052a29fa0efc71b131a07ac0f18ae3019a2b4409f945909d220f43ee900b14fe2acc18381df15220a6429094bb0905077e4c680cd15a2516453f883d0fba402c1548ab2819b26340f18ae3019a2bc40f581df0cae0a849518af88543033457881df0e3626340f18ae3027e541455982a121320c22150c98d03be078c5719505156619cc06684ad15e21214575881f0826133c5508f6b29a64aea0efcaf705722acc0668af105460ab417481df019a2bc415a8aeb05421c940618e54856b03342678af0855b078c571898d019a2bc424282ce8543139457c41df819a2bc403684e70546) (q (ReplayFast.packedGroup 6 0x4245158175002a2e34262809503c62eb4069806d02e64cccaa1825d01360c0c0cb81ff08ee13c4c1286cd08c616540dec91d2a0a24f20cbc4ad080105f6174810901a61574008825d062a0adc155817d193e5a54624926f112e59e433881c50a3218d20bec0d300224b9417981732666042412f855d0c06181401585bd08ca1bbc5ce899482eb1574144801082e70424183801082bb36c450c806c821300442ae956304be034caa181ad21ca004430281090a2e07142e2855d0c0654fc18485bd06ba004cb0980152ac6034c12e92e505f659e435784231329042600890e50b7a15742e2956304be034caa1825d02e605745cc81090c6905ce00885c504be12cc64682b10e290576008860504be00ac15b84c682af34e42618d5c821b5beca0993db02ba072a084c2e90bc9034e008825d04be034c302810923b6157487285bd021a046e5cc8146821b0044302825f00560adc0ef41098022034c90f855d0c06181412e825f0056558c8aa81b301c60bcc08482b70d121a3c188978f0dde2e944ca410981a60044075d1550965038e008825f01b612ca069c55d0022180c302825f0056034c88685c50b76178c5158993055202540098015171a140cad280e3073a10b481084ac81c7443401586b113be5d2a069c01104be264c008802905e61574301860504ba097c01581b31366559c0698c4924de573c2e788e504320d5c4df80e3073a03ac5c882b70c4a065a075c4671329038e1d38aa50ce211744ca40d38022097401481b326b226cc17991550aba0954301860504be00ac2de835301a60adc180828f046a05cc071839d095a1fe4b5b83bd04e1038e015815713be14f47ae40d99b0634fca5b8d4681a7004412e81b326b226cc12a86030c0a097c015831102ea1bbc138809b0dfe59b416995f92f1e05cc08d97ea81370044301860504ba097c01583af112d0046084806f01a615740088c990b96026c3b580d92ca6537407192e71365038e069810900de15740088c990b96026c3b59653039e038ca538b77066a05f44898871002a0aa204dc01101c6042403780d30136264c0d6409ba4ea429423681bc8023042403783ef002206b400880e30b7e0424037835302fa1574069823b04c203ac086812f0516026c2fb8a3925b20e3c83582088477042407180d305720bfc206410d8022042403783ef01a60d4c0be8261047a03ac12792bd039e3e44086820705be50f2103ce0719b63924bbe8ede81d70044071817d059a04ba008c10900de0d4c071817d01a6157436e86d50ed60cd4008858301d61c1416093210c5503ae07186d50db616fc084806f02fa1574069802b2cbe03aa008c0d3021201bc45a817d01c61b5419a82070ed61b6c36e85bf0aba00ac008824b0475081e37790e1061d0046084806f01a622d43b5833501c61b6c36e82e90b7e157401580110b4e081c402823b84e22652103c23d049e174c0528a0d21da3e6a071c17d021201bc069855d0b9a4be4a17802907de038c3b58335049e26cc18a417d821201bc069855d00220adc15982ab02fa1734a65973525f21724a17873700524ab41a989bf071e19c4140829908ba37241d3417d821201bc0be839d056e034c103838f051a0acc1c38261047a067c11d84512f7a112c6ce93fb1b8908ee0be82b7002212b20bec2b70212034c103838f051a01bc9178011056634a4130817d047a067c2ab82110f223eb411789df0212004406982b304c208f410382b7071e0a34037817d245e34a40cf855704221e447d6822f0606538c3d7802b05d2169c9e28a53219e174c2ea84d30f06592c04a422f9cd63d646268d08840f034c084806f051e0a442cb419f9ce638bc7b3977d1a21033622d80cc82ff19e40bf41798402081c70141098212004476a8011056e2e6408480d3002205e40a3417d9c4e32f46c88e2f1c56067c6fc417980223232093cf071ca63134674411380ba1d72084c25105660ae420180d381a6005c08480b50516456a084c965002e0424142801901a6281414782e1056e487c12d801116ae0b8c96b8113079637b2089c01922b6167ca578ec117323afa084c0170ab608ec08482d1152e1932084c01701a608ec36e828b04b625940458a0505c250f45e18db100222d5c2d385d32802433c7ce40eb89fe0aea069c01904b6004400b90db0ab6034c8ad810911a649d410c8b7d0516022c8358a4f0d0e2d5c17188d51db9034e00b90db0032096c4b280e500220f2c06986dd0516022c83580eb287a0f42075c2b7295e0a44535401180224404069c0d3002d004608980eb046e01bca0380110dba156caac91e10d1e07140e48695095e41ac4fd81270c7a1fb2093c55b0f5103ae00880d38ab608ecb9a82b70c8d004608980d30aba0fbc11b83e923be531497c942f29965cd4093838701d60d74008801502f2227c9ae90e321c24d644d984af0df2108c3d2949c82f30e1c3d48bb3039e51b4b3c82e50c163362093c11301a608dc8ef855d285e4be41f780eb02f2049c1a4811301a608dc8ef97350aba4be4a629679039e1ea20bcc0d30aba044c8ef823725f22ecc08980d323be08dc2d383ef0aba4be4a17973501d605e4b7b835d002a0b644ca84232d560d0a0bcd1df024f26cc98540eb8aba00a4ab140d380de0c6c03781130796034c88685c72ab247840e281c901d6) (ReplayFast.packedGroup 6 0x384c7838ce924ba1e447d680d30b46036c00383f124f636e478285a12c7a0364219843f077e3c04781845d09b9036e70980071e123aec67480351dfa4a0478240d997064aba069c01d1d1a014498c409fade21f5c4378fe480a308f4093401d803a001c784401d99d2027c6b08e13006a01442c78553179e3aec00e8283052208447508f0b15561e4200ec051013e358402e80451c2600d400e855301a63c2c783925d0f223eb47298c47052e3e5c7508c0b1f4e3c02069c051013e35845e78ebb00ba011470980350b1e208c3c88aab1f623a8204fce13006a00742a98c2c80a333a46dc801d0b1e384c2a98c3f1e0e49743c887990f2a1e4c7dc8fad0eaa215439f8229044a0014006823d16123c0c7298c47048215a414b925900a217c404f8ebb066a09843d68016813f36e47838c3f1c26154c2c78ce924ba1e5442a87930e7e1e643aa801d0f223ee411480051612089472982410ad2003492c805120aa48443cb87cf013e0c5c17a964703222c7c40183e2813f1b1478240518b620eec2be401d80a200746b0931d1b72027c7858051057a10e47808fe3055648a204fc051057a384c2a992f30c3e3c1c6dc803f050a09e4729829704221e447d68c4719d1014615e8ea1057e3aec0288db9013e384c01f855304221e5442a8335051e0c4418786b7221a591c53e84e31e09027e75080511b723c2c2258f0480a300746b082bf179e3aea00ec0d31e1601dc04b82bd1c26154c61f80d91d760afc750828525e63f8c9708db91e02005400e809f11ba01444d797f901ca19741e588aa81b303646dc80771c26169c85387990ebe036a06ec5690736203a06dce130076025c78288771fb90366785828f066a3c1c7098ce91ca615a4407838712ea51f2069ce130076154c108879510aa4a4478240cd956e2a548e093c32c9e1f5c08e8364811f2cd4b91808f15622d3c4ae8b34818b0e74066409b87262f42042c5a32ca501ee2eb8db4804b00940438085010601ea04ac047017901be12180470641016e0e781c92c861322013c5d5004d01060208d8e803300641fd404ba79201aa01ed747177500a67cc8d0e804f1c642ff402387963e4c80c40118e521642003c0070022008c03786030c0a097c0158027005200f42dd85c10daa0cb201ec029004e001c008802300de180c302825d0be212bc2598bcd22aa0c5498392e505020af4525803d03f208443c887bb00965f8408a93732ff9012e10887930e7e3c744db94b7250e116c7288e61088e399201ed6331b3219a2014c0070022180c12f802b03c6008c037825d056e0c548aa82b104be1c52013c0112a7e009c008802328fa001c037860304be00ac5cc96eb03c60254aaa40278022097c12e802300de54fc0a340078022008c0378605000e00a415b803d23b6009c148838a804f00440038255036646b401e80290556009c01180952f7d00f601482b7000e0044011806f01d500a6008800722aa008c037825d1da9009e011806f00220974003910d04be036c071811a800f0044011806f0c06181412e825f005617c400385c50b76170405f803d004e5eb401482b702ae4adc3558ffb16ce23e44e380d88053008c0378a73004f004400385c10b76008c12a86030c0a097412f802b25ae009c2a585512879009e01380070022180c0118879078251f40378c8d16520a52013c0070022180c011887907824b5ca3e85bb0b8a01bc12a825d04be04bc9878283191a2efc6118a9b2b4a06ba003c011004601bc12f825d0282012c08e805b005221e49f4947d25ae11dc13a89752e22182cb7d803d14965f8415b82ab05060af410895ed022a1e44086860f1f5a1eec1368269000e040c080831d246a10ec0629567004e158c3b9821c8053004412e802300de5bdc025825f14ae00a202dc011004601bc025825f2b6a016c12e96f70053008c01e806f0022097c2f8802880b7004412a95d10096008c302825d04be4b5cb88860b056e0aac14195ed05be5264086404b8046012c00882552ba201bc12e809500b64b5c0ae405b935a182a025c011004601bc302825d04be012cb7b971110f251f415b82ab2bda043428b81c92ace016c22d8095136d016e011806f0022180c12f94c906fe0444624404b8022097c011806f0c0618142f892d71b620104025805b175e004412f85f1004601bc96b8db10082012c05f86051dba0734a9f851701ba071cae480110b8616f412f802b2f72180c30289671b51012e1f997ad02ad00a66ad8edf1c923aeca0695d88047008c008825f01a6550c0848029009606b204ac0110c06181450782b7175d008e01180110b76012c084855d0c06181412f802b02922d8c1ce862e8047004412e825f01a6050403685bb02ea004cb0985c525ce02542ae802b0c0a04243018a2b0096550c12a809b03fe0e740d2842d0dfe05cc5df92bf0046468413195a502c2559c0be915f130e25ec4c2853712ed065e0de894482fb118c2ca81bd2f2105ce02580110c0618142e292e704ba157406981090b76097c0158a2b02ea0054009809b03fe0e740d282bb16a210b43298477028201b45c680950ae618b428b952f038a4c9c27886cd25722a8c66f409b80221814301855d01a6042402585bb04be00ac51585c525ce550ca0b84ad0bc9012e0be86d500221714302804b0c0615742dd825f0056))))) (q (q (q (ReplayFast.packedGroup 6 0x13d46508d6d0f2219dc01a805527ae026c453873b17ee302c51181e70be648140b582c3018e296a0c4cd7b0aae35842088d7703122f8c69781d9000e35b46bc820f1942159c3c887990f2600d49eb818b0e761d5439f880b2c56354a0c5cd6117c609fc6974189870e0034aeb8d2e82fb35847c482130f261cfc3cb87cf0f321d543c8854d0abe001c34786951af2354c0c4806b1112048c0a98151031635c40be922d1ab61adc18b810d05f20afc8d284411a89062e3dd8bef009a1a4c0b580c7085106261c389d3222200545938d71086635d20bec1551ae60a3c347864282670c7c099417999de05d6a3983991ded05ce2a6926482c3374c7af8e291e9e0d0c24f413b827204ec3a1415782ae33d4653844519d90576bf0844d2ff9055e191949682970d6400e4149831e3d820a3cd3d1c5a0f7c7144131a66a3a9206ac38701ca1d1465e93bf1bf100f6a5981fb04be436c06a947d25ae2f144ee8127002e14a401e408f9732023a096c6e5059e36c2093c28f002d046eab88016822b1c842388ab48223016c085c0070dcd0336003838719b63b847038edf006a042c08881031dc6153c7248afb04224c5cc0a86790f220e7439d8b9b1d9252dc80082ab0566114406641119dbe0e1c08e8e0702223b6c1ce8ec919b63b842a3881b0c5a1b9a088ce07070e336c7708edf006a151c0889127092e4c5c72441118ad23922086c5471f8e2022085cedf19b6381c01a8673070e28547244109801a016c00e86b701be0e7408480071dc2040408186732fc5042606f8109000e1a3c06e41098d6e001c08180dc81bf1adc02d801d000e037c0808103003a016c006800701be04243628f5702020124a7882910d0e160c6dd8ef282130424a788edd000e037c080855f0d6e0a442c1864f0c361a749af8b428213001c06f81010d6e040e148864a8203037408140df9dc23d6c06e82911ec2160c2138f52809b041c638401f8b1e3a42006c05b003a0124598885f0212037400e805b0212037c5988049298e0f2cab1852d0a56217c00f8111009a3da47b08e2d1eca22bc0c9803b0f221e5c91e87cf000a002c006807705ee3a6c15e818b1ce1013606f804910be007c59886e70212558c2968243009a38bc7148101086238942c182dd20e9040606f824316620124084885f0dce007c0268e2f298e0fdc1e5905d021a37fa026cb31298e012442f95630a5a04441fb83cb0a56429c86a803b0f221e5c292858f0f9e01347b18f671d3a064c91e82f7000a002c15e818b1ce5013685387970f9e1e6441587910e76531c1e58ff321aa148c28f95630a5a2cc427a804d02160402026c3cb08ee01240ec906d20ea114425a84bf22fe0dbc02681151ebe3ca42bd836a822b064c17c8a2509ed04466bd8d751a7a35dc6bc914908621e446b8873b03b241b46b68451240a328200fc0df003e09d2086c85104fe380a085c57b158d042606f8b310092531c1e595630a8a217c66d8ee31dbe381c770925d0f2a21540848edd0216356c1f58fcb1da5042e76e8ee1012e435429184f50ce610c425984af1db2052c22d877925610426598804910be02aa081c1891dc504067b38f5f08623d4206fcb3101be336c70398151c923b7c15680351429037e024835d0a8a0d6459880df02020adc2c184fd0262526cb75848108f50406598804906b20d742a280df0202040c9908b99138e40f49ae8a1d025a568c4ff41038092040c1ac4101966201241ac835d0a8a037c0038100820708dc5cc41018dce0d6ca23848f0926357c5c7814b0a29037e1e580071eba389c7ac8f5b0d8256ac3c887951f5a21542db95930b1a3a5411788b11e810376a23838c80b7007402d80dd01be39cc1468583085639a206ec28d0b060374080842b1c49040608080dd0cf2075c2c1842b1a0d037608080df1c5e0cd406e8d108203037c07bcf67087a3d7a075c5471c59037e85282930b06157c0248477021604bc23f91af120a28e40d4935d05b62c4c47b89df0186193c30d8007157a0fdc203935680b7007402d80df1eb239ac7138f5d16620e1c2b4828d066a203c68440df851a001c09791af030a017447b80eb01be5ed433540df84fe0a342c1800701d634447398f6901be3a72075c335051a012459887ad0d1e09bc20a40df8b1e05e47b38f551c5e3b0c0e9856924ba0d048e8405b803a0a342c1804904fe037c0978131021623dc02d8e25086238a202dc12f00ba121c2c1800700b6038e7a984311ec1016e2ab8049026203dc0c2858300b639a47a88c651d5635c47a7860f00760f7c85386bf247a2fdc3c883b51fee43543458857000a0a6c7d685f30b160f6c9a687b9209d016e024813101ee28e42c180e300b610c4736405b8c1a0d042ab818502f2016c1e584311ebe35d475784fb0ad2429c3c8923d0f76149c92c80052bb6161c74b82bd0315016e024835f06ee4a4c2958407078e016c28686ff2ad619cc218917a81c7061407183b9086235d2071c4311e85037e14685830c5a037a06dc58f15550366687971d19b5034e7c28cfe80a3055459c401d800e3c2470980d31ac203640038f091c26034c6b090a70f223eb400e80511d19036677e81b71e09014602895d081a700747468e131e0e33a492e87911f5a034c2d180db010e001c78283f124f636e406c844b1e15036600e8e8d010e) (ReplayFast.packedGroup 6 0x7404b844301e901e6133879510aa01e207dc2910225021e012801d00ea003c0b985f104ce1e5442a8079003a001c12f83cb07b20604aa78dd280f31d143309408804b097c0039143008e08fc00f80870abe003c01585f104ba01e4398953f22aa445430380bb11c20e74a3781c70bbe135c11b8025046206f2043c02b2b42438496f40798696007c12f823f008e003c0b9800701d617c403c86b702122a7c108879510aa3ecc34e83cb1fd23d0a03cc00f02e617c47f980471299007e03c8075003e021c046c01d046647c2043c01f153e001c45e800f02e603ac8a1825f0be2011c11f80870b1e084440487910f26037408081831f721cfc9d49629260a15fc28d84cb0796159404a80bb00e20d6ca9f825d044e0234815895a810f369c74e8e971d2216341e9827a803f003c0b9800701d6097c2f88087003a042411f80fb0b1a007a07dc5b110b21e6cad54087801e010c0b9800704be17c4043858f0e8a20241e597810201021e74e8e9707b21afc3f2407980ea097c03c823f070e0d2c0068a9f001e05cc2f8808701f63d247b18d11114a0f4cb1440fb88963a5c685979d07360f2c05d8f56810f2a7c00781730be237646e58dd30b1a093203cc01d2fc2111c5c0407580ea001cb1e95571e2e4c6443592af00ea4c6412f81b500f214ac043815d0039021e1c3931280f301d400380871e2e4c64b1e955710d614ac2c395d104be06d4007817304be17c454f93df296e1e647338d9d19821f9c81b801d012a0f2c736827b086639cc9168e6880eb003c0b981532ba2003c0db85f1000e03ac0b981031fd61e5442a8afd003a33fc03c88a700ea3c9203cc9ef1e8101d600383f706ed003e0038189197a072c00e800f12360e6c713837707ee0624007891b0396007465e839b1c4e0ddc1e5807500b63644081803104aa05cc00380eb0be257449a483c31bfd003e0c48007028e01d40e5805b1b2206240818cbd006209540b9800701d617c40d28847109e212c3f588551fce37fcae88df91c46080c029928b0f3a4ef420b833f00f216341d9800f01d2039c09e85db01f604ca0e5c189197a040c00385f12b36076203ac189020632f40188173000e17c403a959b03c101d67038189020607346c8818d000e32f4018817301d617c400e807512360e6c713837707960f0c4b88dff2f26388a03ac01d1c0e062408181cd1b22001c65e8031182a05cc07585f1034a211c425885503c61adc35e86c10d7638bc2af8df9040615a4029928b0f3a105c0e580e901ce389c34782a1245a191c7018e250c120d0403a85270b1211ca0f1c189000e05cc2f881470a3907360038189028e001c0b980eb0be2078c0068109070e073428e41e38312040c65e803102e617c40f0c3990b66147c77c4189831236440efc05d04e9076632f8df8831338a40c481cf889200720c4ce290312001c2af81cf0c3a06acabf41cf9c5210cc7124189831205cc00380eb04be17c471781d9003a08fc0e78e2283b3111c71741cf8d7e16341e985af039b214c39f81a5a60a37e20c4c0072286097c1c3891b197a4fa41cc839b047e00347138d911c5210cc712845b262614b4b324173800e38b40d281cd003a15340038d0f006a073c1c393d5001a0ddc6eb83cb02e6040c12a82130f321d7c0ec83cb029206220ecc00700ca1fdc7ef8e9b2ba23d1a0e9c065031105ce00381cd039e0e1c0068dd7034a343c0b98e70839f001c68780350a9a001c2f882130f261cfc9828e70834b001c7ad8d0f000e0e6c01a85f10349073600381cd0732343a0e6c0071ce2010c0e64173800e00cc2f88569039e0e1c9ea8399003a23847b08f69086205cc7a98673018a116ca9e84a8839f00cc0e6c5f1296d072e1cd8155082d062e1bb8e6a82a717c40db810d0212054c0c5410d8206429c3c9873f0f2a215401d810d147a14720c5c103214e1e4c39f85530be237549828d9c82a7040c85387930e7e154c2f881530afe4c1428f928d07be39b20a9c103214e1e4439d81b7003a097400382550be231ec6868e6f03c205547ac818b0c0e1cc4b91888d073a3cac1b485db02a5062e0f081551eb231ec08190a70f2a21542a981b7003a09542f885d30bc2054c7958a3d073a3f9c7f48abb2986298a0a9d41d01ce07840a88153214e1e5442a87911f5a1cec2a9803b067a0da4931818b07ae432407d917c837b3b2476f88a719b506de1a582550be2040c0db83dd251a30242c6858f2e6e5744a0441b7800e3d9468783990696024a0d7cc091eca343c10f8e70834b52dc7384191800e17c46eb8fe71b4d062e7f48fe7298506269b88fd481d71534075417d8b66147c8b4413f8e8a37fa083c87707f65222081c007009234f41a593fd012721dc3a24049809234bc0638d73087e35d2024c0c71ae6358402d800d021201240038243070e35e4083855f214a0f2c69e8553041e1e5442a85b72b26147c2c68d4f1ade024c6bb91ef0ce60a44081813f10ce2402083cd7b021235840038d790a9e031c6b98d3d041e1e5c422842b1ae2160c1418d530c1e16646bb40c7818e3584083800d073a016c121816b8abe0124148868f025e0a1c325902d0f95041e69e8d2f018e32846bb817d00a63512063cd3d1aee062c6bd81891ae218341a085571ac2354c0838be31a5e016c0068109000e356c1ce8d79041e)) (q (ReplayFast.packedGroup 6 0x32f439080e5005e15ec23b8155277e037c6c84029815a4f0c3ed88390fae21bc00b81e900521adc579864b282e0aac03a4029802e18b4056872106320004003825f1c5a38ac9e185f30fae1f4c3e0803d009e002401483cb207e2bcc547808b06c65714570404f8002001c7168253000a32f46fc80531c5615a41018547002e097c07285270e9e13b4a9c8069009b040c07d8a9e807b4f0c3ed880d067a0cfc48a8e2103320ffc2bd890b120e0db447f40298002001c71680ad04a600149e187d70f8237e43e98e2b0be6151c65e87210632002462387a110aa16da004c13d0cb60f5430a829e800b16342c78e232ba237fa000c25300120014056804d04b6005c15b800100523434470857b003a2ad41ca80328003013401e8553000a005c07d80f301e20394000805b1cde3754029806702aa3d64470801d10f20c9421b8f508003013412d8009007a154c002801701f62a7c10887990eaa18b415b800701ca0004a0e8e6f1b3a055455380b51589013600482b3070e013401480e5001200f42a9803504221e643aa8001283a39bc444804f06c2001400380ad002e0adc31680fb1b3a055402c80b5006501361c3803d0aa6039456a80288013005c0048e6f1a1a014c00281131baa18b454f803d0aa602b40728211283a019c3c881551f5a096c7ac868f24162a0414b82770435002600280ad001200a41c3857b11c251f43478a808013001401e80f301e202b40898a9f0aa6080407280931b3a01c40518e5f042222243c887990f3600243dd875500020554735868f064a2a0473485750156390c30b804d24b21e3415e8b971c8102ae04592c0814703949eb409380a600140898a9f01ca01c40608069052e1d5c4278cf904b6481a038c005070e016e1cc88e1003900f60028007007a077c6eb403d800e343c01a8f650a9a08443cc875501ca00f47ad81550736000201ec0071a1e3d942a680e5166e001401e801d073202aa01ec04704de005a002c0d70206001c05680e5007a007402d800500e2343c6eb8f6527aa15e41cd8f5b06ee0f2c0a483b480e3001406b83350206140486d80e50aa6429c3cc875f01260ed40518185125201c40828387066a02b40478335002e094c09382b12b2e1a34343801b0962244a082c3352202049c18a4093807a001400e83cb070e046a002c0d7007a016c00e81030a02001c072802902f61e643aa875f00d20004002805301460f2c9e4818b02aa367201ec0070696024c1a580d7066a0ba4003838710f251f401e8477020d035e08180d7069604143c281332ffa237496b41338206035c00381050f0a01b46048504820b035c1a58103000e047400b862d020a51f40d74105823a035c08180070c5a25d41c381ae81af005c06b95e70359035e86d81f32d8a016c0d840b187da1134ad440a18406028202ccab514c22a9c2eb82470f661edc40c8839101a4fbc9d58fc1155a540c55840378b52126a017c25f014a15dc2bd80b100520c6412980e5000e005c31680b51c5a37e42f9802f0002247c4c0874f0ea612847d68987188e195c8e1809f257221cc43681b9103a40a41ea96410286091435d858b058e184c351402f8c5a00a407281e906c64ae432c80c100b200bc01b8e2104de007205ac25f014a15ec01485750aee03941008035259a084c986888903d21e443cd8e7100124ae432a878d24b2163472095d11ccd02c601480e51cd64c347134033966a55f412f80a5131e4f0c3ed880d0fae20643bb825314d2175c0f492b50a8e2cd407280b5152604f434f9347006605c487d90f715ba2b9406b94b309422b14b7783992df202c40a540b585562a0200cc25f014a039400c8d0b000e3d847af854710f62ad47368e290af64c3200cc5090032138cb9d4019820a25fc0f585090032139c036401984be029405a96c71382016c1a58019011d041628494171449034eb7f945c805300a400380171a1e32f42af8253020a03ec6558d0b0266336c18980d2826700a4003801704b632f4129810501f62a7c6558cc11a1a15342af828f02be28543c886730f760b2c32182bb199e341c14b953a821b490c82441058206343c072803b214e1e643af810519fe5744663892d02030f7c68540f5800e343a014c007003a32f4014874481834ddc62340ad84be0292055c0e50159021e003886480f32ac49da8ab480eb18cc48c8fe5151d009671696af1ed1007e06e80aa801f0954003800f1eca38ac2a985f11a1a412c3ca8855003e3d14ae88e990cc20094003800f1eca097c1ef83d91aee08fc00e4025801e3d7a00fc007001e3d942f883ab12c63fa2007c255001e05cc2f8801f036e00940068109070e0432012c01f020605cc01283df1a16007c00781b7000e00941e5801d00ea0e6c03c83772d3901e600f810302e60f7c007800701d63fac3c9873f0be2030203ac00f003e054c0b94025801e007c081800701d601d47f587930e7e1e5442a87990ebe00ec0b985f1251a06447f3851f198e15fc74b818f03a621fa00fc087004a007400f8075001e05cc12f85f104ce1e543c988550e7e287c50b807907964aa4221843701ea3c947a08b271e7d03d600f8025003a003c133825f000e021c2f8817300ea01e41ec810100860f2c74b858f10121adc3c9873f0a3619cc9578089078a5204a9e873301e904061a6801c81eb) (q (ReplayFast.packedGroup 6 0x11dc100853b01c607840f18c731e86374c7af820f067e163401f8791248a04341aa85f31dba0314794917b0ace00da062c0c50dd2051a0f1c6bf0896078c6e541e19bae112c7b040e3a45e038c05d83eb0796603435f81e103c716344f9835483c310c479f41db89c23b7c36186c51f05076687186ed0c46028a012ce71004a2ffc7b24049a27244d402441d38e5219920e8c23d014501ee0f483330fae1ddc84390cc801f175403d4001801e00020c5c00f031502ce00780b282bb003c0ae41cd801e13e20cbc00f032d072e0078a448297003c0a541bf801e1e2a0a3c00f028d04ce0078132824f003c09341bd801e18620ddc00f278906760078b44831f003c59f4177801e2e7a0b9c0531611058e10085670a8e497445385ab0f2104ee35f887d0a4613d2092c0bd0b4a016a03fccbd1c5e37fc1058e290d7e222a033c09300ce0bb4038407d80fe10a203bc18d0ede1d7cbdd81248073063c01c921480d7085c03540638e22195c1bc81770376545440a85f30cf501862eb80c9063e07bc9f6812b2c7656c409f8831107a01840319029209e21a42c78077027601f40b188d0827710bc2048c4702761e8a0b1c0c902c50596029806a82c705940b1819c80d7163c03b803100d61cf43a787531f72149c17782650a0d028e00780a282a7118c1e5812d814a040a070c12d056e0e1c08b80c3061e1aac07080870e4a05cc36f412d810e001c99e40c38216021e15c868f037a021c00387250dca1aac32080c3287a04b476e843f1db5021e0438153014506f632080c3025d06ae3b3850e810f18e431f81ab010d04562f881148373001c1fd41a3800e068a0dbc007265906d600395308013001c00441af800e0c2c3d541a58726202a0ccc0352191065e1c0807082ef1c440df414d880a041209fc3472c4904dea828b2c81c30294070412ba0e25402070c15f020501be037864100220384256406f80de038688680a480df190400889df26620a446e8812b00390046052801105221904998910d00de0384818801d000e06044e88137191a38c41c3870a826f3744095c4491ead0386052800f00de00441598291005e001ca2f94e9097a16d4099406f8022029414291a900dd01061d681f9008102feb0b801c812b29f48ce8a5c80df001c01784bd014a0174a7487a5014a003c017905d024e0ce40bb8c5c8023029400380112b8a0294061805d01e600bc00382bb066e0ce40bb854900de31740c0402f800e029419a80f3001e03840178009061a04dc05f80950186006c36986d90ade1fb41c24095801e001c01780e1028e4cf42b8809502560ea2017c02f150a00bc095c0bb014a017404640d796fe17aca8d8384805f03841d480e1001e051c06080f3066a029402e81a7008e025406b82050f6215c43808137291611a40a6802f13290386881800f014a0174003801d0256038494e8dd708923d82070c0e1001e0cd405281a1034e001c08b8009061a02fc0cb813f1712221c3f6413f93ba1064299813f0fd9065e19a80e102560ba4b71412b803a029402e97fd08922e02070c00f028e0cd405281a705d2443444785150176065c0708249025621e44b6845b14be224a0cbc00f014a069c28b86fb0a2a02ec447910d066a0ba45bf894909f221e4095d29d15b100be147812b06210006000802e81a7000412b400980020022015c02b01a50646000954e831700045ed416b805605aa0c4c0010369060e000885c812b000404a417b8002065a0b9c02b09fd05c600081d0816700040594161800208fa0afc00103b50576000838282a700ac1cf414b80021ea20a0c001028105260158286828f00043b541458002208209fc0010b0904ce000930a824f00045d9411b80021eba089c00107cd041e0008a3a820b00ac50940fb80024e2a079c001118503c600092de81cb00acb9940df8002544a06bc0012701035601590228183000495440bf8002538a05ec02b17d102e60008fc8816b00ac4f540ad800202f2055c0010171029600080be8147000413040938002251a045c001126101d6000891c80e3000449b406980022512033c0011269016e015854280b3000449c404f8002257a026c00112c100ae000802a80934cfc2ce94ce807b0f2c52f855f245a00cc003834b00924294b4e803d07be3d4c2198dd6807b058468581551ba500ce34780bb214a297c0d6402f84c20bf4904402987e25de41fd40198c66195c23e89b0802f003c052401181160512004d1a9060a19743734005a4d604fa000c0170012000465e80050ce6001c07280171c561a3c6fc80eb1c4e014c2b4839b1af900260008cbd00620132002c0011c5602b40038df90ad232f402982031c5a094c002825b01d617d42f980170c5a305400880e5118e2ad44bf88c90af62a9c00c8aa901aa00741a89363092e380c7138749073a3ebc0b5886d153e1efc03480c10012501200cc8c912fe000465e8df900a6080c31680071c5a305405680e507964e640458e030e9200648528a9f1b2201a40aa874f1f5e149c436861507a9006600080071c5a082c00e4011865200640008011015a1c84715898f131600bc23b957c802300a401e80011c5602b43908011092e00ba008c3290066004457d403d800237e47158cbd0652039401e8033167605540848d90807b001c0008e2d015a16b471585471bf2) (ReplayFast.packedGroup 6 0x12341b14081800a60ac014406194ee001404581ed001201840c789a50e4201ac5959059278501ae0028009031e18c40454061800e0014004889f0c960372014c0291502001444f8a73002e022c030806b210629da035c06100d629cc045801705e243d4505406180d6018400b8721011600140049179010225ac111899f09e63e7c0b3845524821f6c21c852e81030014004832900522a0427e807dae220c549ff8db080d700140048a8280c300140048a8314e6022c00b806112f2066c0e0406194e6022c00b8983092a0702014ca730116056c4bc400580c229740148a7d000a005c04590a9107a1f7448b400594fa133c272806b00da2a0c53d8005035e045c86c406180d629f403084cf00fa020403681af14f5020653e806109ca2a0a03eca7d00c2138c272806b002e29c4045807d092225e203ec0c903e2175c46d812b259e58ec09f88310062151c814868b209d01860e8823d00d629f400b871f05722a04247850b106220dc814886100da022c04881ef209e47dc03082210796072c89e800514de1d2c53d406b94fa079400b84e7209a20f43ee806b201629c2035c06b05722a02030c8bb117e022c53e8017209a20c43e490290122057452e8095070e15d42bb85d7209e58ec25c886900c20592035c06b14fa079400b84e7209a20f43ee808b14da245c03e406b94fa123c0408a7d09ce01ac0c280170116057c128809480d7021c1e58a7d091e07942738251117622fc0458a7d002e413441887c9205202440ae8a5d012a0e1c2ba85770192413cb1d8a59097201840354087810e29f2048c01714e615ec0ae4087891e02069538a7080fb0abc538404980020072002c00528bd00a61288a70803754844cb95031335005622d8878802732cc678844d1a4d00466268053263d00260098011221a04bc11b800707f60fc404491e1039255643948009267a23b470789b7174a103a004d5590012128415a8013002a501c00d88a88013004411b800707f60fc4044801523c20714aac8477221a501c0a080130e52074c07d862d010e1b4c94184af0012424c386865315024ae45384015821600540039134802b1ca40098011046e030c0dc910d280e47840e380150b8e44e496d80fb25c100560618b15017a00a2008d559002644340978015000e012400e801113ea04b2008c049002a001c03e8877221a4a94008928280fb0124009910d025e005400380a500bf02c400e40498002040c009910d02e200568f081fd00260054a7880e11631005600991e1221a04bc036832703fa2aa44c181c7038a077423b8007002a2c9409a85fd11ea104400d862d25b6194c22e8ff125722e4a00ac4db1ba5004e00387290a2e071caac91df0092068c88680a50026128400a88771572028c02f863d0c8a0b0443c84610e1a0efc3558a9b25ad017e00a86e7267a21e45d29307136d0056ab8835906ee41f499e801517ad004eaac807d095e477c39485170392020403e8049221a0714aac81a300be029431e864529a6046443b8fb3073a028c0c5801301ca0b049498124810301f4024910d014a55648ef81a3191e0204081811908c640641ce8b79121e2cda040c07d095e556203ed10d0e52145c0e491df010e0e9436f8e330d4e01f4115823880fb021c02f4049846e0fc41fd91e10392501c024807d0c7a19140a5407da80e017e99e813280931ca482e8303009100a600386e48013457414e864a800b0014185810b000a06bc18581f5000e06dc25e86a50012017c0b080b700ba00a4545810480bf030c0dc81b3052244ea004c007061644e425e81af0e5607d462e80910361001603e8009227a042c0da8005000e06a40b081270112383c39281a70342028c1d189d901ae053c02f407d800a0024093807d011205840608375054901f600281610012001c35b8387079600743a28e2d1bfe222c65e4005870e002403e80050abe028c040830d0c7a237c0a54081a21a021c86c4005800e061443b8cb7003a0014081407d814608f4004838700fa0d2c003933d001204444d9813280fb001c43b801d0e8a070a004c00920b9017e085830b000e41f40ea92da80af3fd410a403f99ce3d9a01bc21f1b390006023803704de00040b58a9e800302ec1f5922f007e000402f80571a1e342c6558cff0626336a02bc05f000200fc01b88e1070e011c137862d01760fac9178477012e14c402b855327be1e443cc87930e761d5439f808100fa3ca47648dc506263c9203ed26d27ae079c03e40819ebe3d1476f83131ba901f69f38c4b240a4a1c06586571f5e536407640578402375c6408f471eca3cb47598b37067e084c02a809b01fa1e4439c81e702a2015c03e405f806e02ec2af82590d1e2a141478335046e5fb2000c03f1b2200dc2af800104b2380c07e922f1c5603ac65e80bb07d6388c023826f11c21a3c542828f0db203440a4860902da37e40408dfe800348bc01b8e2b01d602ec7dd83eb1c46011c1378e2111c20e1c1e58e0726a61a3c2988e0315ce37fc05c800129d2587411e8df900be4fec06a84510dda242201fc037008e09bc0b54037869602ec1f583cb245e00dc7a48f690b1a00fc0848e2f1a2200d41aa403f806e37649178f6901763d8c1f58f491ce638bc01f83131dc6051c688823d00a611047b3403783be00dc5f28d90806f02ec1f583cb245e)))) (q (q (ReplayFast.packedGroup 6 0x5da040c797108a1e443dd860f26de112c9dc8f371cfe18dc0bb85a90ad901f6002828d051e001c48687910f7611dc1598aa913060ba40f4832b0fae1ddc03d80fd0fb620341bb873b0a7601f456693c91ce6067c7978369223644ba03ec005051a0a3c003890d0f221eec23b82b31552260c17481e906561f5c3bb807b10320ddc39d936f089610e40a192051e5101ee6ec93470c1e04f409c826a80d70014147828d00d637547af844b1ecd01ae0028069051e001c1468d29121a1e643af806b1bb200e67b183f7033e00e411e95d11d3901ae00282b3051e001c1468d29121a1e447d6806b089601e60318e6c80d70014034828f000e0a34694890d0f2a21543c88fad07ee374c6ce9291189a22c46d340698696031a031c1d1189901860108005051e3ad414680211b56112c7574059872a3022010c0210009011e73e8c4d1a3900a6695817f1a6500966d1817f1bcd00860108029004a011c000935c808f008414080290566028c15b82ab050a011c013c11b282e009c0694047a45e011c16b8d630ae202b2013c01700b2009c5434025804200a400080470502029405580b901be020c012825105060a1409982d70e020b9430584cc80530a0414181b30051016600b802700f22ada014c281000e0acc051823d050a0a0c694890d0f223eb415b802900da018400480630d6a36c402c84451c9d018e11e8da100b25bec0918de5189a32ba030c281056e0acc051823d050a001c1418d29121a1e447d68029282e08ba02dd41701a65c9c043941280b3336c6268ede805311dc15982ab056e005c08a8059001200640838031032e13bc014898e80b301b423b823d05660aac15b80d3040e040c8e689a111ba01f40404055adfa0cca010c005000e32dc0358251047a0184131828505060aac15b8561008208443c88fad004201643148421259648a4160822d00b62db402a40599b3e2e9c6268cac80ab005c08a805915122a9c56289810722468c3a84031802e045402c8a89154e2b144c083911606245a010c007047a0e1c01880090166008402a806900c612bc626845b1b3d01564e588a30d820152038c2f1016501ae012800480d35fcc5d34063afe632b2030c281000900c608d8030806748f40814031811e005a015cf21011635a2014c065092a01ea013c18311d22bd45798535151d009615980a280470064051401b8a760ed200cc023003600ac25384a108ee005c0048251022a0064012802712fe01c455b8aad072218cc031927302d22aba013c025002e04540bd891707221f5c82c886f15be009c56b4025802e04540348ab515ba0e4482c8332803309440368019131e2beca208ab48033094401482ab0282005c08a80188047006c015800700d5006600c86571519006603680232df625fc4c88019130d008e00b812323823f3cb2794d08037006c0048007002e00ac25384a1070e08f41288119006602142f385ed00c216b40818f6501ea39c40189379004a118c1ce948b03ee008c4ec4085894e12841288119000e00ac0448085039902260198009094e128412881190036001c00b802b047a01842d68025010b0e7443b402581ea001c1d1834b02120092019c009094e12841288119000e00ac019887680c3005c0498ab70c762b7a015c00900c2129c95780072d620944048800109420214052811901e600acac690170dd20652042c00900c2129cb588091000212841c383cb074640cc042827501f64a0c72587450039021600083a30012129c95780070c9612840fb90e3016e02bc35086f707e2583c9af814d0791018612880910002001c030808907e201740ec94e90109022603084a70122001c128800109420464060802b2b1a13aa015c11301e6000401580890301018625380910002128413a80090052018414a409184a2025404880a504ea03c407d8001094226dc20f906722f214cc0ca409581220024acb40918002129c2508091051e00040d4808c812300240d4864b136e108401782bb016e02bc87180b52bc1022e8238e8e80c718cc0314087a82e01f40364081823602040de8ab08103046ca0b87d70eee056409e877c80fb005ca8088e9106a2a1c3bb888480eb39c41b88e2c80d7216c8d94061884226da02ac27d1e31006e4c180170036263c15b800480370014339801b131600244c885ad00ea0acc4bf839108ae245c2fd89850fae06fc43789812a06009c4c3401b8036592c4bf401b84a201d444a8899003607bc38f89770bae1fcc4c880a3061606bc4c484d10e9606ac4be401b82a601d2002c055000a006c8a78a7080ab0014004801b14e20ae4014c64b0545006e00280090652006c014807d003604ba014c029000a0154a788a8080ab001400489a50ce60014004864b003625ac31984f31ec5009e32b847d1dad006e01483870116001401383fd2a0660ac540805500c218cc4ce801b2a31018600280293056015400496fd1502192c1c3808b0652549c24b94d500f638bc37e8e7280ab0014014802730562a04a818009129d009e002808b03da00240308027031e2cbc39094db00d641645954027804e00144cd8081150200a49ae84a1026d009e0408a810e2e01840c28029070e022c0f683190196005cb2d88cd29b616b43ed87d30fb21da440688611fde437c9a08027006201547da92390ace1d6439d836b0cae) (ReplayFast.packedGroup 6 0x32d2016c54d000200b46858033a2921e5442a86c51f9610fc654402d995e345c1898d00801b002c0ef802500420014005800d1dbe000400382952ae600b47bc8f7f087e37ba016c55f006a4f7c3cc87950eaa215401680331cfe37ac0298bc7070e2382019c5530d8a3f2c21f8dcc805b00046f28f7506263e147a5400d8016077c003800524ba1e643aa800d0f223eb4159802d073600cc0aa843f17563a02019c0631b4500b6003800b0002001492e800d0f223eb41598060801b002c0ef800c80530f2ca2d400da4ba1e643aa800d073600a40aa8bab087e39b2014c39b0a9a36744f281d6801b0014006800b0042009414a855f000e00047ab86c51f0a4f2a006c00b004a36c4006843f1db900360008eda8017009400280070016336c0068cc31a4a328c01482911a4e1b048a4879510aa1e5c3e787990ebe00ec2a9802119a6441468f83df032621f40168003014e0be428f91a51159003600580071a1e001c012800b000a00340148291004234246678d1101b200f200dcd0b087a3442006c10300160404012800500520a44081803b001656ac3ca885519b600b42fa800505221e5c3e787910e76001c012800b19b60d2c6858cc101b200340c982f9070e0e7400d88b706d233da016c05726d6348a005c00700163d940168005001600cc51980050016009476f8035041a1e5c422802d0f2a21543c88fad00720a4407b801f9cf2007c7bd4039804a002c76f8035000a08342a98799005a00cc3af85e51baa055420540339b06361c21e8d8b052210fc69a402d801628f423b8005004a002c0818029052200b200fc553006a412402b86c10a3e148c2c4858b232e007c31b402d800e00d4106879510aa1e447d681db0a3a435428f85890b163d7c7b38e6f0276465c00fc7190059002e003800524ba1e4c39f801f00660a440058f5b1ce205fc7b4400b800a00cc148801f0016001c01c403d8c1e043a01cc0350696040c1ef800d1ec639b4b4e83872c3100ce00f800b000a009415b82b3000e008414a80330a9a00d401e8f5b001201d408d8a532d0206ea019c021004a007c005925d0f321dbc01a80070206572c1ef83432d3a01446e9401f80160f2c002925d0f261cfc3cb87cf0f321d543c88fad0a9a00d4012834b000e00841bb801f052a0474a6383870066500c03485dd11123b8408488f11ce202742bf8c4d2e020be2019c3cb06ee15341a58083018e0f7c25b8f290c1e01f200fc3cb06ee001492e87910e760adc0038103007a00242568451240a3cb41ef8f288017002c0038e71000a0acc043925c80170094003800500520a44373925d0f2a21543cb87cf0a9a00d41a582ab0206007c00690d5019a14741c3851f0b12162c893800b06b6064c1da82f9093a2a52005c025020600d41a58029001a0e1c00380050522007c86a851f224e49743ca88550a3a17d42c5858d0b12033408e87990eaa1e447d6854d08ee0e749e484b70096222433a80e9001631cc73684252a0e311a005d25d0f261cfc3cb87cf0f321d543c887bb0e76153401a8021032610c401982f9034a002c24e8130805306b4012c0050566001c146828f004a0004051823d007200a468840398072013c7b34039806a24343c88fad189a00e40238b691d0500e63c88fad189a3674222822e805332ac22584451a2d00960028025051e3444002828d004a32ac2258d0a804b00141478007051a34a448687930e7e1e643aa87911f5a01ac0148079000a0a3414782b3000e0092014c039147a01ac01c8005051e001c1468d29121a1e4c39f87990eaa1e447d682b300520f7c03d8dd91ce6014c5848f7680f702046ce84451cd500a6002828f051a01ec002828d056600a2035c039000e01ac51e8f6480d700e41e58377000a0a3c003828d1a5224343c88fad0e7614ec042940300d60224047808b1ed1023e6d18e6301fa0cf404d819927ad022e1e58377069631346eb80fd0896446c1f08801100e44bc6258f2c81131e4c39f87911f5a001c0108dad1c8a3a9c6238c4d067a026c44093d7188a079c06780f903310216002828f010a39cc002828f000e0a34694890d0566021e0408790810b001c01c80050566020c1e58377051e0a34694890d0f22183c040807d1cbd020e1a580212b96031a040cfad00c501f619e816280f33de46f784451f0500960128e871bb205cc7be4025804a1114030c0631cf500e60308005051e001c1468d29121a1e643aa853b056e008401c80791d6a3a147bd8d8b1bb2014c0aa80fd178e124ca3d88a1013101e601c8061000a0a34027cdd5088a3d6201cc061000a0a3c003828d1a5224343c88fad05d20adc15980791bb200e4554898302aa39f48dd809f142a01940274039800a0a3c14680791bb20acc0038d29121a1e447d687990eaa1e4c39f806100fa1d7c01c4079800a0a3c003828d1a5224343c880610102112c1598fad00f10206002828f000e24343c9873f051a37440bf8d9c80fb00a403dcdd91b0a05cc6a64029805211140318d4680d700141478007051a34a448687911f5a01aa030c00500c20a3c003828d1bae3d842258f6880d70014159800700c6352a030c061000a0acc23b828f000e0a34694890d0f221eec7d6853b05d20adc0358aa913060ddc0f4832b0fae1f643bb886100d201ec03e80811d0a19fc79e926311d6)) (q (ReplayFast.packedGroup 5 0x1c00f8f65012e004c13387930e7e010c2ac8003000e39c403a94b719f24c3494c9316803f004c00685590676002c00395a714ca087c986931702420664081401b8026000c003816e802b001400683cb0016001c0108295005e017a006c00301ea004c13387990fce000c00393091ec9000e00d8013000a000c146801519b645243c88291031200341e583cf032200e200dc0150016001c80a800d80260014001801522921e643f3829100160adc906947d070e12bc675845b001a05e200ac0030036011402e80290029006e0098005006a4f7c3c880030522002c003801507b20f7419d80350aa6008410095a71aaa35246c483990ad2183c2d594b6802b004c002803527be1e5442a8797108a1e643f387911f5a000c148828d00160adc984920d1dbe0e5c00f8387261210d45768175001b111c9a74003800a0adc155800b00824f7c009800d0f321f9c0018015051e336c012806f0036342a012c00d000a002c02093df0f321f9c00982b7079648341c397fd10f251f421b84af08b6341a00ac00b000a0adc0108295005e0f2c9068157195a0e1c00a84ae80371e5442a87990fce0f64362936b241a260c0268b4b1fa22e82006c013001a11247af800b00824f7c3cc87e70006004c00d800d0892110c1cc930910760f2c0028021052a0adc03792af0016001c7ab8b71017e3ca480b8b271c625634952401b800a0a3c01783cb261200fa006c0130006001400580212ffa1d141e58dd5005e0a5431680368007002c001801b003a110c65980591935000e0098005001601049ef87990042003414a801b1956112466d875f02060f74604818d2b2a01dc001807328fa0e1c00282ab056e0acc05480091a3e079c07787651f461ddc3ec91b500aa4f840ce401b80260014010800d052a002c02093df0f321f9c3af801b02060f7460493091dbe063403b80650005006e316801b2ffa302200dcd35043e34aa009c00b00390036002828f001600340098005051e375400d844d1ecd006e002828f1baa0acc005804127be1e443dd8553000e00846b48e59139a3a8c02982bd01fa446c77f80a320ba08f4015400d800a006c006828f001600742268d1080370014147800b0082001c02f93df0f321f9c005930900390036002800b00824f7c3cc87e70f223eb41598007014608f46558c4d1b36114c984400b800a001c012800b001a336c01682910312017429d90c5041e1e447dc801b0042335468192f51995006e66d8001003600ca01cc0211a0a333406d8cc48067008468e8cd101b63322016ccdb0002001401082952ae600b46928d191a3e154c019402d800200b468d8d21087e) (q (ReplayFast.packedGroup 4 0x41ce81b32ff604a416a81f7004d00360018005056e0024147830d055600340598e2d1c5e1afc714400d800a0adc00482ab01460c340058019004d00260018005001a0a3c00782ab001602a47038009002211dc018400d800638b40018005001a381c00782ab00163234004801100062b1c3608e2e801b0014146800c8023065c038806c801f002c00283870022003c0098001002a0a4402480031c6241a200ac0031c5a000c0058001003a025c0a08015031201fa00ac003196e010400a8cbd000611dc6fc8053041600146f4853f069e05f43f085f51f5a006c07f8c47189a541c06487650289006e0018d8c8027003c0028013052226d200ac0031c55004e0018005001e381c00882ab0dce016a007c00b000a0a34147800f00020232007c005051e0a3414080110556002c0468003070e050423b839d0146005c491806d01a608f48e696a5020632f46fc8e2b1b2238b4710811f02a2061c05080e7001e45f46da40118046002a006c00317cd002e00282b30006389c002800b051a003415b9417056e00249ae86b48017001400580a300060adc0098387047a2a7c65e8e2b002237e2009c003130206fc715400d8006381a005c0032d5232f2001c00b000603d2005c00d0026002c00a83cb000e21dc0c882c8802b005400d862d0006) (ReplayFast.packedGroup 2 0xe00141598003000a0adc004800f001600341a2800127d24d4c563400180060aac23b80011c0e32348d38017006202cc03397030382065a007c005001e0a4400682b70012002c0d98001000a0a440018d91039e38a2007c00f0006007471784471c51003e00282b7001206d4155800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34415 : (runProg 6 (evenMask 217) (s34415,get4 s34415 0) p34415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h42 h76 h84 h86 h88 h92 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5094,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z6126,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7216 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1315 92),(R (R (R Z5338 u22 22) u26 26) u86 86),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2247,(R (R Z6645 u40 40) u104 104),Z2247,Z2247⟩,⟨(R Z3096 u28 28),(R (R Z7393 u83 83) u110 110),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u1 Z420 1),Z4586,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1532,(R Z5427 u26 26),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6858 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1814,Z5755,Z1814,Z1814⟩,⟨(R Z2671 u20 20),(R Z7027 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3452,(R (R Z7850 u110 110) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5139,Z1023,Z1023⟩,⟨(R Z2133 u106 106),Z6298,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z269,(R Z4115 u76 76),Z269,Z269⟩,⟨(R Z1366 u28 28),(R (R Z5360 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2273,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2273,Z2273⟩,⟨(R u63 Z3140 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4740 u76 76),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5548 u26 26),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z6879 u68 68) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z7766 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z705,(R (R Z4975 u26 26) u76 76),Z705,Z705⟩,⟨(R (R Z1866 u68 68) u104 104),Z5816,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2744 113),(R Z7063 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,Z5167,Z1142,Z1142⟩,⟨(R u42 Z2150 42),(R (R Z6542 u40 40) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3004,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4262 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1453,(R (R Z5378 u22 22) u86 86),Z1453,Z1453⟩,⟨Z2340,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2340,Z2340⟩,⟨Z3195,(R Z7693 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4795 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5587,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6916 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R (R Z7798 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),(R Z5010 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,(R (R Z5927 u40 40) u104 104),Z1918,Z1918⟩,⟨Z2790,(R Z7134 u116 116),Z2790,Z2790⟩,Z3575⟩⟩,⟨⟨⟨Z146,Z3829,Z146,Z146⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5316 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2223,(R Z6618 u116 116),Z2223,Z2223⟩,⟨(R u127 Z3049 127),(R (R Z7366 u83 83) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4378 u26 26),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1495,(R (R Z5404 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2358,(R (R Z6836 u68 68) u116 116),Z2358,Z2358⟩,⟨Z3225,(R (R Z7716 u40 40) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z618,Z4875,Z618,Z618⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6994 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3380,(R (R (R Z7828 u40 40) u104 104) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R Z5054 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1945 u40 40),Z6030,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2840 127),Z7162,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5106 u26 26),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),(R (R Z6144 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R Z7243 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,(R (R Z5342 u22 22) u86 86),Z1321,Z1321⟩,⟨Z2251,(R (R Z6652 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u92 Z3107 92),(R (R Z7416 u40 40) u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4646,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1539,(R Z5522 u26 26),Z1539,Z1539⟩,⟨Z2454,(R (R (R Z6864 u40 40) u68 68) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z682,(R (R (R Z4947 u22 22) u76 76) u86 86),Z682,Z682⟩,⟨Z1820,Z5775,Z1820,Z1820⟩,⟨(R u49 Z2701 49),(R Z7033 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),Z5147,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2138 42),(R Z6334 u110 110),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z273 u22 22),Z4142,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u92 Z1421 92),(R (R Z5364 u22 22) u86 86),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2289 u106 106),(R Z6740 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z502,(R (R Z4752 u22 22) u86 86),Z502,Z502⟩,⟨Z1606,(R Z5556 u26 26),Z1606,Z1606⟩,⟨(R u113 Z2525 113),(R Z6884 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7778 u40 40) u104 104) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,(R Z4985 u76 76),Z714,Z714⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5834,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2755,Z7077,Z2755,Z2755⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),Z5179,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2154 42),(R Z6558 u116 116),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3013,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4271 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,(R (R Z5382 u22 22) u86 86),Z1464,Z1464⟩,⟨(R Z2344 u110 110),(R Z6788 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3199,(R (R Z7698 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),(R Z4815 u26 26),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5619,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z6928 u83 83) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R (R Z7802 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R Z5017 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z5954 u68 68),Z1923,Z1923⟩,⟨(R Z2801 u86 86),(R Z7141 u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3847,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1257 u26 26),(R (R Z5325 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2230,(R (R Z6631 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,Z4454,Z364,Z364⟩,⟨Z1500,(R (R Z5408 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2362,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2362,Z2362⟩,⟨(R Z3229 u110 110),Z7726,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,Z5730,Z1788,Z1788⟩,⟨(R u49 Z2598 49),(R Z6998 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R (R Z7832 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5075 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1956,Z6059,Z1956,Z1956⟩,⟨(R u127 Z2849 127),Z7166,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5111 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2083,(R Z6190 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z7247 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3986 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1330 92),(R (R Z5349 u22 22) u86 86),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u42 Z2255 42),Z6682,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u92 Z3116 92),(R (R Z7461 u40 40) u104 104),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4698,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1548 u86 86),(R Z5536 u26 26),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2479 u40 40),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3265 63),(R Z7756 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R (R (R Z4951 u22 22) u76 76) u86 86),Z690,Z690⟩,⟨Z1827,Z5795,Z1827,Z1827⟩,⟨(R u49 Z2719 49),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1069,Z5153,Z1069,Z1069⟩,⟨(R u42 Z2142 42),(R (R Z6422 u40 40) u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u42 Z2968 42),(R (R Z7279 u82 82) u110 110),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z284,Z4170,Z284,Z284⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5369 u22 22) u86 86),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2293 u76 76),(R (R Z6744 u68 68) u110 110),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3164 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4785 u22 22) u26 26) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1630 u24 24),(R Z5573 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),Z6895,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),(R Z7783 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z5000 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1893,Z5865,Z1893,Z1893⟩,⟨(R Z2775 u22 22),(R (R Z7121 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5186,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2189,(R (R Z6574 u40 40) u104 104),Z2189,Z2189⟩,⟨(R Z3017 u106 106),(R Z7353 u83 83),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4282 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1479,(R (R Z5387 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2350,(R Z6813 u68 68),Z2350,Z2350⟩,⟨Z3208,Z7703,Z3208,Z3208⟩⟩,⟨⟨Z567,(R Z4822 u26 26),Z567,Z567⟩,⟨Z1750,Z5659,Z1750,Z1750⟩,⟨(R u49 Z2547 49),Z6960,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),(R Z5027 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1931,(R Z5998 u68 68),Z1931,Z1931⟩,⟨(R Z2805 u86 86),(R (R Z7153 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3613⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1268,(R (R (R Z5329 u22 22) u26 26) u86 86),Z1268,Z1268⟩,⟨Z2238,(R (R Z6636 u40 40) u104 104),Z2238,Z2238⟩,⟨Z3068,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z382 88),Z4510,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1516,(R (R Z5412 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u42 Z2366 42),(R (R Z6845 u68 68) u116 116),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3237 63),(R Z7731 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4917 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z5743,Z1798,Z1798⟩,⟨(R u113 Z2634 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7839 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5079 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6074 u40 40) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2859,(R Z7171 u116 116),Z2859,Z2859⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5124,Z935,Z935⟩,⟨Z2122,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R (R Z7253 u82 82) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,(R (R (R Z4059 u22 22) u76 76) u86 86),Z249,Z249⟩,⟨Z1355,(R (R Z5353 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2259,Z6710,Z2259,Z2259⟩,⟨(R u63 Z3127 63),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4726,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5542 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u104 104),(R (R Z6875 u68 68) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),Z7761,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R (R Z4970 u26 26) u76 76),Z694,Z694⟩,⟨Z1834,Z5811,Z1834,Z1834⟩,⟨(R u113 Z2733 113),(R Z7052 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z5160,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2146 42),(R (R Z6507 u40 40) u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2992,(R (R Z7289 u82 82) u110 110),Z2992,Z2992⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4254 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5373 u22 22) u86 86),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2303,(R (R Z6753 u68 68) u82 82),Z2303,Z2303⟩,⟨Z3182,Z7689,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4789 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5580 u26 26),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2534 113),(R Z6906 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z7793 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R Z5006 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1900,Z5871,Z1900,Z1900⟩,⟨(R Z2779 u22 22),(R (R Z7130 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1217 88),Z5190,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2214,(R (R Z6603 u40 40) u104 104),Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R (R Z7359 u83 83) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4302 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1490,(R (R Z5393 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u42 Z2354 42),(R Z6830 u68 68),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3216,(R (R Z7712 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R Z588 u28 28),Z4867,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1760 u106 106),Z5707,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2551 49),Z6984,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),(R Z5043 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1941,(R (R Z6014 u68 68) u110 110),Z1941,Z1941⟩,⟨(R u63 Z2821 63),(R (R Z7157 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1283,(R (R (R Z5334 u22 22) u26 26) u86 86),Z1283,Z1283⟩,⟨(R u42 Z2243 42),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3085,(R (R Z7389 u83 83) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z408 1),Z4550,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5416 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6851 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7739,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨Z2659,(R (R Z7020 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3436,(R Z7846 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5084 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1975 u110 110),(R Z6090 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u24 24),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5100,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),Z6130,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2889 88),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1317 92),(R (R (R Z5339 u22 22) u26 26) u86 86),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2248,(R (R Z6647 u40 40) u104 104),Z2248,Z2248⟩,⟨(R Z3097 u28 28),(R (R Z7394 u83 83) u110 110),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u1 Z423 1),Z4610,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1533,Z5462,Z1533,Z1533⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6861 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7749 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,(R (R (R Z4943 u22 22) u76 76) u86 86),Z669,Z669⟩,⟨Z1815,Z5756,Z1815,Z1815⟩,⟨(R Z2672 u20 20),(R Z7028 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3456,(R Z7852 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z5144,Z1038,Z1038⟩,⟨(R Z2134 u106 106),Z6310,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4125 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u92 Z1370 92),(R (R Z5361 u22 22) u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2274,(R (R Z6728 u68 68) u116 116),Z2274,Z2274⟩,⟨Z3149,(R Z7594 u116 116),Z3149,Z3149⟩⟩,⟨⟨(R u42 Z472 42),(R Z4747 u76 76),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5550 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6880 u68 68) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7767 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z708,(R (R Z4976 u26 26) u76 76),Z708,Z708⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5828,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R Z7066 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1145,Z5168,Z1145,Z1145⟩,⟨(R u42 Z2151 42),(R (R Z6543 u40 40) u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3006,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4266 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1454,(R (R Z5379 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2341,(R (R (R Z6776 u68 68) u83 83) u116 116),Z2341,Z2341⟩,⟨Z3196,(R Z7694 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4796 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6921 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R (R Z7799 u40 40) u104 104) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z5011 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1919,Z5931,Z1919,Z1919⟩,⟨Z2791,Z7136,Z2791,Z2791⟩,Z3577⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨Z1235,(R (R Z5317 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2224,Z6626,Z2224,Z2224⟩,⟨(R u127 Z3050 127),(R Z7368 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,(R Z4398 u26 26),Z349,Z349⟩,⟨Z1496,(R (R Z5405 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u42 Z2359 42),(R Z6837 u68 68),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3226 u110 110),(R (R Z7717 u40 40) u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z619 15),Z4894,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1770,Z5720,Z1770,Z1770⟩,⟨Z2594,Z6995,Z2594,Z2594⟩,⟨Z3392,(R (R (R Z7829 u40 40) u104 104) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R Z5055 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1946 u40 40),(R Z6034 u82 82),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2841 127),(R Z7163 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5107 u26 26),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z6150,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z7244 u82 82) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1324,(R (R Z5343 u22 22) u86 86),Z1324,Z1324⟩,⟨Z2252,(R Z6658 u110 110),Z2252,Z2252⟩,⟨Z3109,(R (R Z7437 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z437 65),Z4679,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1542,(R Z5528 u26 26),Z1542,Z1542⟩,⟨(R Z2475 u40 40),(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3261 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,(R (R (R Z4948 u22 22) u76 76) u86 86),Z683,Z683⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨(R u49 Z2705 49),(R Z7035 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z5148,Z1063,Z1063⟩,⟨(R u42 Z2139 42),Z6342,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2961,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2961,Z2961⟩⟩,⟨⟨Z275,Z4146,Z275,Z275⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5365 u22 22) u86 86),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z6741 u40 40) u68 68) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4757,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5558 u26 26),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2526 113),(R Z6885 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z718,(R Z4989 u76 76),Z718,Z718⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨Z2756,(R (R Z7100 u40 40) u104 104),Z2756,Z2756⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3795,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1159 88),Z5182,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2155 42),Z6562,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3014 u106 106),(R Z7348 u83 83),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4274 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,(R (R Z5384 u22 22) u86 86),Z1465,Z1465⟩,⟨(R Z2345 u110 110),(R Z6791 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3200,Z7700,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),(R Z4816 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,Z5624,Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R Z6930 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3335,(R Z7809 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z745 79),(R Z5019 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,(R Z5958 u68 68),Z1924,Z1924⟩,⟨(R Z2802 u86 86),(R (R Z7145 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3595⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3854,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1259 u26 26),(R (R Z5326 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2235,(R (R Z6632 u40 40) u104 104),Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4470,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1503,(R (R Z5409 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2363,(R Z6842 u68 68),Z2363,Z2363⟩,⟨(R u63 Z3232 63),(R (R Z7727 u110 110) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4907 u26 26) u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1789,Z5731,Z1789,Z1789⟩,⟨(R u49 Z2609 49),Z7000,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3399,(R Z7833 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5076 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1957,Z6062,Z1957,Z1957⟩,⟨(R u127 Z2850 127),(R (R Z7167 u110 110) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5112 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u42 Z2084 42),(R Z6194 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2929 49),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4007,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1333,(R (R Z5350 u22 22) u86 86),Z1333,Z1333⟩,⟨(R u42 Z2256 42),(R Z6694 u110 110),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3118 u116 116),Z7467,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4706,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1550 u86 86),(R Z5538 u26 26),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6870 u68 68) u110 110),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3266 63),Z7758,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,(R Z4955 u76 76),Z691,Z691⟩,⟨Z1828,Z5805,Z1828,Z1828⟩,⟨(R u113 Z2727 113),(R Z7047 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z5154,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2143 42),(R (R Z6423 u40 40) u104 104),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2977 42),(R Z7282 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z286,Z4174,Z286,Z286⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5370 u22 22) u86 86),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6745 u68 68) u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4786 u22 22) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5574 u26 26),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2531 113),Z6896,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R Z7788 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z5001 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1894,Z5868,Z1894,Z1894⟩,⟨(R Z2776 u22 22),Z7123,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5187,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2197,(R (R Z6575 u40 40) u104 104),Z2197,Z2197⟩,⟨Z3018,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4290 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1480,(R (R Z5388 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2351,(R (R Z6815 u68 68) u116 116),Z2351,Z2351⟩,⟨Z3210,(R (R Z7705 u40 40) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z576,Z4855,Z576,Z576⟩,⟨Z1751,Z5661,Z1751,Z1751⟩,⟨(R u49 Z2548 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,(R (R Z7821 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z750 79),(R Z5032 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1932,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1932,Z1932⟩,⟨Z2806,(R (R (R Z7154 u40 40) u104 104) u110 110),Z2806,Z2806⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1274,(R (R (R Z5330 u22 22) u26 26) u86 86),Z1274,Z1274⟩,⟨Z2240,(R (R (R Z6637 u40 40) u104 104) u110 110),Z2240,Z2240⟩,⟨Z3071,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z393 88),Z4514,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5413 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u42 Z2367 42),(R Z6846 u68 68),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3241 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4918 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z7017 u40 40) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3432,(R Z7841 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5080 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6075 u40 40) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2860,Z7172,Z2860,Z2860⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z5134,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2125,(R (R Z6222 u82 82) u116 116),Z2125,Z2125⟩,⟨(R u113 Z2943 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z251,(R (R (R Z4060 u22 22) u76 76) u86 86),Z251,Z251⟩,⟨Z1356,(R (R Z5354 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2260,(R Z6713 u68 68),Z2260,Z2260⟩,⟨(R u63 Z3128 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,(R Z4733 u76 76),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5543 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6876 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7762,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R (R Z4971 u26 26) u76 76),Z695,Z695⟩,⟨Z1838,Z5812,Z1838,Z1838⟩,⟨(R u113 Z2738 113),(R Z7058 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z5161,Z1075,Z1075⟩,⟨(R u42 Z2147 42),(R Z6522 u116 116),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2995,(R (R Z7290 u82 82) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z295,(R (R (R Z4257 u22 22) u26 26) u86 86),Z295,Z295⟩,⟨(R u92 (R Z1443 u76 76) 92),(R (R Z5374 u22 22) u86 86),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2318,(R (R Z6754 u68 68) u82 82),Z2318,Z2318⟩,⟨Z3186,(R (R Z7690 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4791 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6907 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7794 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),(R Z5007 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,Z5895,Z1901,Z1901⟩,⟨Z2781,Z7131,Z2781,Z2781⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5192,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,⟨(R u63 Z3031 63),(R Z7360 u83 83),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4306 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1491,(R (R Z5394 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u42 Z2355 42),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3218,(R (R Z7713 u40 40) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R Z589 u28 28),Z4871,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1761,Z5708,Z1761,Z1761⟩,⟨(R u113 Z2572 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,(R (R Z7825 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R Z5045 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,(R (R Z6018 u68 68) u116 116),Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z7158,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3869,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1285,(R (R (R Z5335 u22 22) u26 26) u86 86),Z1285,Z1285⟩,⟨(R u42 Z2244 42),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3092,(R Z7390 u83 83),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z411 1),Z4554,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1527,(R (R Z5417 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6852 u68 68) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z7740,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,Z5749,Z1809,Z1809⟩,⟨Z2664,(R (R Z7021 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3437,(R Z7847 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5085 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6098,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7183 u82 82) u83 83),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5104 u26 26),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,(R (R Z6142 u40 40) u104 104),Z2015,Z2015⟩,⟨(R u88 Z2900 88),(R Z7238 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1318 92),(R (R Z5340 u22 22) u86 86),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2249,(R (R Z6650 u40 40) u104 104),Z2249,Z2249⟩,⟨Z3100,(R (R Z7396 u83 83) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z424 1),Z4630,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1536,(R Z5510 u26 26),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6862 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R (R (R Z4944 u22 22) u76 76) u86 86),Z671,Z671⟩,⟨Z1817,Z5757,Z1817,Z1817⟩,⟨(R Z2673 u20 20),Z7030,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1045 u22 22),Z5145,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2135,(R (R Z6322 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4126 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u92 Z1371 92),(R (R Z5362 u22 22) u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2276,(R (R Z6731 u68 68) u82 82),Z2276,Z2276⟩,⟨(R u127 Z3151 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4749 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5554 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2519 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3291 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z709,(R (R Z4978 u26 26) u76 76),Z709,Z709⟩,⟨(R (R Z1868 u68 68) u116 116),Z5831,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2750,(R Z7067 u83 83),Z2750,Z2750⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),Z5170,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2152 42),Z6550,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3009,(R Z7330 u83 83),Z3009,Z3009⟩⟩,⟨⟨Z300,(R (R Z4267 u22 22) u86 86),Z300,Z300⟩,⟨Z1455,(R (R Z5380 u22 22) u86 86),Z1455,Z1455⟩,⟨(R Z2342 u110 110),(R Z6785 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3197,Z7695,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4797 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5605,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R (R (R Z6925 u40 40) u83 83) u104 104),Z2541,Z2541⟩,⟨Z3326,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z5012 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R Z5939 u110 110),Z1920,Z1920⟩,⟨Z2793,(R (R Z7138 u40 40) u104 104),Z2793,Z2793⟩,Z3578⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,⟨Z1254,(R (R Z5323 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2225,(R (R Z6629 u40 40) u104 104),Z2225,Z2225⟩,⟨(R u127 Z3051 127),(R Z7369 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,(R Z4406 u26 26),Z353,Z353⟩,⟨Z1497,(R (R Z5406 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u42 Z2360 42),(R Z6838 u68 68),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3227 u110 110),(R Z7719 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),Z4897,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,Z5721,Z1786,Z1786⟩,⟨(R u49 Z2595 49),Z6996,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5073 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1947 u40 40),Z6042,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2846 127),(R Z7164 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3686,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5109 u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R Z6154 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1326 92),(R (R Z5346 u22 22) u86 86),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u42 Z2253 42),Z6666,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u92 Z3110 92),(R (R Z7446 u40 40) u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z440 65),Z4682,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1545,(R Z5532 u26 26),Z1545,Z1545⟩,⟨Z2477,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z2477,Z2477⟩,⟨(R u127 Z3263 127),Z7754,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R (R (R Z4949 u22 22) u76 76) u86 86),Z688,Z688⟩,⟨Z1822,Z5784,Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R (R Z7037 u82 82) u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3749,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z5149,Z1064,Z1064⟩,⟨(R u42 Z2140 42),Z6410,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2965,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z277,Z4150,Z277,Z277⟩,⟨(R u92 Z1424 92),(R (R Z5367 u22 22) u86 86),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6742 u68 68),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4758,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5560 u26 26),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2527 113),Z6891,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4991 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1873,Z5858,Z1873,Z1873⟩,⟨Z2767,Z7105,Z2767,Z2767⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u88 Z1165 88),Z5183,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2156 42),Z6566,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3015 u106 106),(R Z7351 u83 83),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4276 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1470,(R (R Z5385 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2347,(R Z6810 u68 68),Z2347,Z2347⟩,⟨Z3201,(R Z7701 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4817 u26 26),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u42 Z1723 42),Z5642,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2545 49),(R Z6931 u83 83),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3341,(R (R Z7818 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z747 79),(R Z5023 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R (R Z5962 u68 68) u82 82),Z1929,Z1929⟩,⟨(R Z2803 u86 86),(R Z7149 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3601⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3858,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1260 u26 26),(R (R (R Z5327 u22 22) u26 26) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2236,(R (R Z6634 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7379 u40 40) u83 83) u104 104) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4482,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1504,(R (R Z5410 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2364,(R Z6843 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z7729 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4909 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,Z5739,Z1796,Z1796⟩,⟨(R u49 Z2610 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z7836,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5077 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1960,Z6070,Z1960,Z1960⟩,⟨(R u127 Z2852 127),(R Z7169 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5122,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2109,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2109,Z2109⟩,⟨(R u49 Z2930 49),(R Z7251 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z244,(R (R (R Z4057 u22 22) u76 76) u86 86),Z244,Z244⟩,⟨(R Z1339 u82 82),(R (R Z5351 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u42 Z2257 42),(R Z6698 u110 110),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3124,(R (R Z7469 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),Z4715,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1552 u86 86),(R Z5539 u26 26),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6873 u68 68),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3267 63),(R Z7759 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,(R (R Z4968 u26 26) u76 76),Z692,Z692⟩,⟨Z1832,Z5807,Z1832,Z1832⟩,⟨(R u113 Z2731 113),(R Z7048 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z5156,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2144 42),(R Z6434 u110 110),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2979 42),(R (R Z7283 u82 82) u110 110),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z288,Z4178,Z288,Z288⟩,⟨(R u92 Z1433 92),(R (R Z5371 u22 22) u86 86),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2295,(R Z6746 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4787 u22 22) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5576 u26 26),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u113 Z2532 113),(R Z6898 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),Z7789,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z5002 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1896,Z5869,Z1896,Z1896⟩,⟨(R Z2777 u22 22),Z7127,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5188,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2211,(R Z6587 u110 110),Z2211,Z2211⟩,⟨(R u63 Z3019 63),(R Z7356 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4294 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1481,(R (R Z5389 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2352,(R Z6816 u68 68),Z2352,Z2352⟩,⟨Z3212,(R Z7709 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z580,Z4856,Z580,Z580⟩,⟨Z1757,Z5662,Z1757,Z1757⟩,⟨(R u49 Z2549 49),(R Z6967 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R Z7822 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z5034 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3864,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1280,(R (R (R Z5331 u22 22) u26 26) u86 86),Z1280,Z1280⟩,⟨Z2241,(R (R (R Z6638 u40 40) u104 104) u110 110),Z2241,Z2241⟩,⟨Z3073,(R Z7387 u83 83),Z3073,Z3073⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4538,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5414 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2368,(R Z6847 u68 68),Z2368,Z2368⟩,⟨(R u63 Z3247 63),Z7736,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4920 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,Z5746,Z1800,Z1800⟩,⟨Z2652,(R (R (R Z7018 u40 40) u104 104) u110 110),Z2652,Z2652⟩,⟨Z3433,(R (R Z7843 u110 110) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5082 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1973 u104 104),Z6078,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2870,(R (R Z7177 u82 82) u83 83),Z2870,Z2870⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5136,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),(R Z6230 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R Z7255 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,(R Z4078 u76 76),Z262,Z262⟩,⟨Z1361,(R (R Z5355 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2261,(R (R Z6714 u68 68) u82 82),Z2261,Z2261⟩,⟨(R u63 Z3137 63),(R (R Z7473 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z459,(R (R (R Z4735 u22 22) u76 76) u86 86),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5545 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6877 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R (R Z7763 u110 110) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,(R (R Z4973 u26 26) u76 76),Z702,Z702⟩,⟨Z1846,Z5813,Z1846,Z1846⟩,⟨(R u113 Z2739 113),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5164,Z1129,Z1129⟩,⟨(R u42 Z2148 42),Z6538,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2998,(R (R Z7291 u82 82) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4258 u22 22) u26 26) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1447,(R (R Z5376 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2319,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2319,Z2319⟩,⟨Z3192,Z7691,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4793 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5583 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,(R Z7795 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),(R Z5008 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,Z5903,Z1905,Z1905⟩,⟨Z2782,Z7132,Z2782,Z2782⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5313 u22 22) u26 26) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2218,Z6610,Z2218,Z2218⟩,⟨(R u63 Z3037 63),(R Z7361 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4308 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1492,(R (R Z5395 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2356,(R Z6834 u68 68),Z2356,Z2356⟩,⟨Z3221,(R (R (R Z7714 u40 40) u104 104) u110 110),Z3221,Z3221⟩⟩,⟨⟨(R Z590 u28 28),Z4872,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1762 u106 106),Z5713,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2573 113),(R Z6989 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R (R Z7826 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z5051 u76 76),Z758,Z758⟩,⟨Z1943,(R Z6022 u68 68),Z1943,Z1943⟩,⟨(R u127 Z2834 127),(R Z7159 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1286,(R (R (R Z5336 u22 22) u26 26) u86 86),Z1286,Z1286⟩,⟨(R u42 Z2245 42),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3094 u28 28),(R Z7391 u83 83),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u1 Z414 1),Z4570,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1529,(R Z5420 u26 26),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6854 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1812,Z5750,Z1812,Z1812⟩,⟨(R Z2669 u20 20),Z7022,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3439,Z7848,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5086 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R Z6102 u82 82),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7187 u82 82) u83 83),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5105 u26 26),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R (R Z6143 u40 40) u104 104),Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7241 u40 40) u82 82) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1320,(R (R Z5341 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2250,(R (R Z6651 u40 40) u104 104),Z2250,Z2250⟩,⟨(R u92 Z3101 92),(R Z7397 u83 83),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u1 Z426 1),Z4635,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1538,(R Z5517 u26 26),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,(R (R (R Z4946 u22 22) u76 76) u86 86),Z676,Z676⟩,⟨Z1818,Z5758,Z1818,Z1818⟩,⟨Z2700,(R (R Z7031 u110 110) u116 116),Z2700,Z2700⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),Z5146,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2137 42),(R (R Z6323 u40 40) u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2956 113),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4127 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1393 u83 83),(R (R Z5363 u22 22) u86 86),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2285,(R Z6738 u68 68),Z2285,Z2285⟩,⟨(R u127 Z3152 127),Z7603,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z491,(R Z4750 u76 76),Z491,Z491⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5555 u26 26),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z711,(R Z4980 u76 76),Z711,Z711⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5833,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2753,(R (R Z7075 u40 40) u104 104),Z2753,Z2753⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),Z5178,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2153 42),(R Z6554 u110 110),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3012 u106 106),(R Z7343 u83 83),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4270 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1456,(R (R Z5381 u22 22) u86 86),Z1456,Z1456⟩,⟨(R Z2343 u110 110),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3198,Z7696,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4798 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5606,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6927 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R (R Z7801 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R Z5015 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R Z5943 u116 116),Z1922,Z1922⟩,⟨Z2796,Z7140,Z2796,Z2796⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1256 u26 26),(R (R Z5324 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2229,(R (R Z6630 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,Z4446,Z354,Z354⟩,⟨Z1499,(R (R Z5407 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u42 Z2361 42),(R Z6839 u68 68),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3228 u110 110),(R Z7724 u116 116),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z622 15),Z4900,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨(R u49 Z2597 49),(R Z6997 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5074 u22 22) u26 26) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1948 u40 40),Z6050,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),Z7165,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5110 u26 26),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2028 u104 104),Z6166,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7246 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3911 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1327 92),(R (R Z5348 u22 22) u86 86),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u42 Z2254 42),(R Z6674 u110 110),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u92 Z3113 92),(R Z7450 u116 116),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z441 65),Z4694,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1547 u86 86),(R Z5533 u26 26),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2478 u40 40),(R (R (R Z6867 u40 40) u68 68) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,(R Z7755 u110 110),Z3264,Z3264⟩⟩,⟨⟨Z689,(R (R (R Z4950 u22 22) u76 76) u86 86),Z689,Z689⟩,⟨Z1826,Z5785,Z1826,Z1826⟩,⟨(R u49 Z2707 49),(R Z7043 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1065,Z5152,Z1065,Z1065⟩,⟨(R u42 Z2141 42),Z6418,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2966,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2966,Z2966⟩⟩,⟨⟨Z282,Z4158,Z282,Z282⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5368 u22 22) u86 86),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6743 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),(R (R (R Z7614 u40 40) u104 104) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4784 u22 22) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1629 u28 28),(R Z5565 u26 26),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2529 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4998 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1892,Z5864,Z1892,Z1892⟩,⟨Z2774,Z7118,Z2774,Z2774⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1181 u83 83),Z5185,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u42 Z2158 42),Z6570,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z3016 u106 106),(R Z7352 u83 83),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4278 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1478,(R (R Z5386 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u42 Z2349 42),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3203,(R Z7702 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R Z562 u76 76),(R Z4820 u26 26),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1735,Z5643,Z1735,Z1735⟩,⟨(R u49 Z2546 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R (R (R Z7819 u40 40) u104 104) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R Z5025 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,(R Z5970 u68 68),Z1930,Z1930⟩,⟨(R Z2804 u86 86),(R (R Z7152 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3602⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3860,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1267,(R (R (R Z5328 u22 22) u26 26) u86 86),Z1267,Z1267⟩,⟨Z2237,(R (R Z6635 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4494,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1510,(R (R Z5411 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u42 Z2365 42),(R (R Z6844 u68 68) u110 110),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3234 63),(R Z7730 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z643,(R Z4910 u76 76),Z643,Z643⟩,⟨Z1797,Z5741,Z1797,Z1797⟩,⟨(R u113 Z2632 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7837 u110 110) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5078 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1969,(R (R Z6073 u40 40) u104 104),Z1969,Z1969⟩,⟨Z2855,(R Z7170 u116 116),Z2855,Z2855⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5123,Z934,Z934⟩,⟨Z2121,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7252 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R (R (R Z4058 u22 22) u76 76) u86 86),Z247,Z247⟩,⟨Z1341,(R (R Z5352 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u42 Z2258 42),(R Z6706 u116 116),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3125 63),(R (R (R Z7470 u40 40) u104 104) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4722,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1553,(R Z5541 u26 26),Z1553,Z1553⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6874 u68 68) u110 110),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3268 63),(R Z7760 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,(R (R Z4969 u26 26) u76 76),Z693,Z693⟩,⟨Z1833,Z5810,Z1833,Z1833⟩,⟨(R u113 Z2732 113),(R (R Z7049 u82 82) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z5159,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2145 42),(R (R Z6506 u40 40) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2987 u26 26),(R Z7285 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z291,Z4186,Z291,Z291⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5372 u22 22) u86 86),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2300,(R Z6747 u68 68),Z2300,Z2300⟩,⟨Z3177,Z7688,Z3177,Z3177⟩⟩,⟨⟨Z512,(R (R Z4788 u22 22) u86 86),Z512,Z512⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5577 u26 26),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2533 113),Z6900,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,(R (R Z7791 u110 110) u116 116),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z727 15),(R Z5004 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,Z5870,Z1899,Z1899⟩,⟨(R Z2778 u22 22),Z7128,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3814,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1216 88),Z5189,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2212,(R (R Z6602 u40 40) u104 104),Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R Z7357 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4298 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1482,(R (R Z5391 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u42 Z2353 42),(R Z6829 u68 68),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3214,Z7710,Z3214,Z3214⟩⟩,⟨⟨Z587,Z4858,Z587,Z587⟩,⟨(R Z1759 u106 106),Z5704,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2550 49),Z6982,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R (R Z7823 u40 40) u104 104) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z5035 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1934,(R Z6006 u68 68),Z1934,Z1934⟩,⟨(R u63 Z2815 63),(R (R Z7156 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1282,(R (R (R Z5332 u22 22) u26 26) u86 86),Z1282,Z1282⟩,⟨Z2242,(R (R (R Z6639 u40 40) u104 104) u110 110),Z2242,Z2242⟩,⟨Z3082,(R (R Z7388 u83 83) u110 110),Z3082,Z3082⟩⟩,⟨⟨Z406,Z4543,Z406,Z406⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5415 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2372,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2372,Z2372⟩,⟨(R u127 Z3248 127),(R Z7737 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1801,Z5747,Z1801,Z1801⟩,⟨Z2658,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2658,Z2658⟩,⟨Z3434,(R Z7845 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5083 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6086 u110 110),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2880 u40 40),(R (R Z7178 u82 82) u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),Z5138,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),(R (R (R Z6266 u40 40) u83 83) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R Z7256 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4110 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1364 u28 28),(R (R Z5359 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z6721 u68 68),Z2262,Z2262⟩,⟨(R u63 Z3139 63),Z7586,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z460,(R (R Z4737 u26 26) u76 76),Z460,Z460⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5547 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7765 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z703,(R (R Z4974 u26 26) u76 76),Z703,Z703⟩,⟨(R (R Z1865 u104 104) u116 116),Z5814,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R Z7062 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R u42 Z2149 42),(R (R Z6541 u40 40) u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3002,(R Z7292 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4259 u22 22) u26 26) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1452,(R (R Z5377 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2338,(R (R Z6759 u68 68) u82 82),Z2338,Z2338⟩,⟨Z3194,Z7692,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4794 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5585 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6912 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7797 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z733 15),(R Z5009 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1906,Z5915,Z1906,Z1906⟩,⟨Z2787,(R Z7133 u110 110),Z2787,Z2787⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3828,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5315 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2219,(R Z6614 u110 110),Z2219,Z2219⟩,⟨(R u127 Z3045 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4310 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1494,(R (R Z5396 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2357,(R (R Z6835 u68 68) u110 110),Z2357,Z2357⟩,⟨(R Z3224 u110 110),(R (R (R Z7715 u40 40) u104 104) u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z591 u28 28),Z4874,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1763 u106 106),Z5715,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2575 113),Z6990,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),(R Z5052 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,(R Z6026 u68 68),Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R Z7160 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1287,(R (R (R Z5337 u22 22) u26 26) u86 86),Z1287,Z1287⟩,⟨(R u42 Z2246 42),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3095 u28 28),(R (R (R Z7392 u83 83) u110 110) u116 116),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u1 Z415 1),Z4575,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1530,(R Z5421 u26 26),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7745 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1813,Z5752,Z1813,Z1813⟩,⟨(R Z2670 u20 20),Z7026,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3446,(R (R Z7849 u110 110) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5087 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1998 u40 40),Z6110,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34415 ok34415)
