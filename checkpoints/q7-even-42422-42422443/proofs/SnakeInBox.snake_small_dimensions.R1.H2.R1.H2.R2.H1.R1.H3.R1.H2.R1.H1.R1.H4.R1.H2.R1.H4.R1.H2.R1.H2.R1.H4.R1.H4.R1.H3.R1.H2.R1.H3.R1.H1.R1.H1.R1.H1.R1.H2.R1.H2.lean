import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 1062926485121990668) (lf 57349)) (node (lf 6509830169) (lf 1008885487810838544) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 1117002666804314152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 105012756185100) (lf 7986815079) (lf 7986815079))) (node (node (lf 900799099506311300) (lf 3211591) (lf 828752498369429540) (lf 900799099506311300)) (node (lf 4093992973) (lf 900818886352863256) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998051014) (lf 900818887158333492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960527) (lf 14966784056) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 3482023) (lf 828755796904312874) (lf 10805715085)) (node (lf 101716973740197) (lf 1117012562409111576) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332377) (lf 9150566947541339553850) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 6051198663690790535176) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 5637472291) (lf 1098987168514752572) (lf 6107389979)) (node (lf 1531963) (lf 927827290783072284) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 9150593979034708475980) (lf 121510733389981) (lf 121510733389981)) (node (lf 114852675792889672121417788) (lf 8117540244724680163336) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 729663413244969092) (lf 3490073) (lf 101165002326036) (lf 729663413244969092)) (node (lf 3557105701) (lf 8264952072126085890064) (lf 3557105701) (lf 3557105701)) (node (lf 57729259986953) (lf 136347495596072) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 14966489108) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624369291) (lf 3195219) (lf 9002902910864219226148) (lf 13624369291)) (node (lf 11745419407) (lf 1135007169977434136) (lf 11745419407) (lf 11745419407)) (node (lf 133605361344659) (lf 1116991671688134708) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200723048) (lf 129757338239036) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 134151828045866) (lf 7748434236364146507923)) (node (lf 1499191) (lf 981870486713860124) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 119852807913536) (lf 136354476007638) (lf 136354476007638)) (node (lf 70926621024313) (lf 8117306057544056471560) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51131384569869) (lf 1116991674574110772) (lf 1062970465587003452) (lf 51131384569869)) (node (lf 4094124085) (lf 9298239962830412316700) (lf 4094124085) (lf 4094124085)) (node (lf 1843423) (lf 1080981565829988436) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 6567779557548658819084) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1220741) (lf 3326245) (lf 7969939277134040809492) (lf 1220741)) (node (lf 819750800901554310) (lf 9150593946049359642640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 810743596075876398) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 105014367158308) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093893) (lf 3490139) (lf 8707854084876131860516) (lf 112710479093893)) (node (lf 100617462112403) (lf 138546787123224) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308438262711230546) (lf 100061195796534) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16846315731) (lf 14764728412) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733704834072708) (lf 89619861864464) (lf 8707836078174203740210) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 819740899725983772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 918844280784126024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284664) (lf 765686710423339016) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990879889489084556) (lf 10939433024) (lf 118761349382226) (lf 990879889489084556)) (node (lf 532543) (lf 1135006070465789992) (lf 532543) (lf 532543)) (node (lf 843877) (lf 8855446079352376918102) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7969759128750899150860) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122313) (lf 3408183) (lf 8117333094534983532580) (lf 1122313)) (node (lf 10920940896786378440712) (lf 4295295000) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12249124504285601153036) (lf 837768491032854580) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873101) (lf 11409285162) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892722831) (lf 3260771) (lf 1062940778772791334) (lf 13892722831)) (node (lf 33538661834773) (lf 963883575726948376) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 918836583665762362) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028069) (lf 1062972122370768988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13745439023113) (lf 89620667334684) (lf 12348883000) (lf 13745439023113)) (node (lf 35737953542169) (lf 1116978477548437532) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057749) (lf 9298167929425630068808) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 74773770502152) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 9002984000946279481426) (lf 1269911)) (node (lf 15369609417) (lf 1135009369000722472) (lf 15369609417) (lf 15369609417)) (node (lf 1089999768121016482) (lf 1004400582565707784) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 8657838145) (lf 1062926485121630220) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 90169885884436) (lf 286739)) (node (lf 10805813393) (lf 7379400270195359711248) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 963882476215304232) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 9396019212) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960827576452) (lf 3424585) (lf 11006345252) (lf 109960827576452)) (node (lf 7315365925) (lf 1008905279020367896) (lf 7315365925) (lf 7315365925)) (node (lf 8781650092016033906830) (lf 8043699249423435006004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1004423675531460664) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3195253) (lf 11408998442) (lf 5570207763)) (node (lf 134702322573477) (lf 1135030259721961496) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526963769417) (lf 9298276008120105762874) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 666607515668217864) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 123156241842216) (lf 14496235580) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 963856087936303132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 963883575726997582) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 8707854069482969071624) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 9932603412) (lf 2483101701)) (node (lf 125355399856260) (lf 1116971880478670864) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512009) (lf 1117010363385823272) (lf 13490512009) (lf 13490512009)) (node (lf 108807751456828358694338600) (lf 1004396186398179364) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42333143932939) (lf 3391829) (lf 115459727441956) (lf 42333143932939)) (node (lf 16174669969) (lf 1008908577555300376) (lf 16174669969) (lf 16174669969)) (node (lf 133055538421906) (lf 8265123228703135580212) (lf 133055538421906) (lf 133055538421906)) (node (lf 140753663541484) (lf 1004418178912763974) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496389) (lf 3441021) (lf 828760191998033970) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 1134992876326158364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 138546787287104) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 6272640657369000624136) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663780156267462668) (lf 1135007172595253302) (lf 1099008059235991612) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 819754091852234792) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 1080983764853276756) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 7748371178268217606156) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 9002983966861419020308) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 837755296490422296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 95663149285422) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 1004403883113906214) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918820095555379338) (lf 3293533) (lf 9003074047650059616292) (lf 918820095555379338)) (node (lf 102816619585683) (lf 981894675969933336) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 900819986669961270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867123) (lf 15838576703) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 810733704834072708) (lf 1134996725959720976) (lf 12348522552) (lf 810733704834072708)) (node (lf 1515577) (lf 837755298235498524) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 927851480038883400) (lf 1810525) (lf 1810525)) (node (lf 1153058410180837560) (lf 828737102253850632) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 270359) (lf 131952334995520) (lf 120960775323736) (lf 270359)) (node (lf 1564859) (lf 927841584031383592) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 9298167939321234718810) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 828739301277106188) (lf 1958079) (lf 1958079)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 801730897652367396) (lf 40133852274697)) (node (lf 7181131819) (lf 5637472280) (lf 7181131819) (lf 7181131819)) (node (lf 13758980237) (lf 8043618184630142189620) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091597) (lf 1004411580500721714) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706439) (lf 3211625) (lf 120957419880486) (lf 13892706439)) (node (lf 64324987412501) (lf 117653516222488) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348821) (lf 1080966172667019322) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863588) (lf 6051162634893771505672) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 48932092846101) (lf 1080953531236483100) (lf 972878681561825336) (lf 48932092846101)) (node (lf 66524279119897) (lf 900805693018800156) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 8265069198701746569292) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 891787499989942280) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237135) (lf 1080987066810892384) (lf 9003002018643323879512) (lf 1237135)) (node (lf 15302492360) (lf 5637668904) (lf 15302492360) (lf 15302492360)) (node (lf 7047258149) (lf 122604673794056) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 115458116829196) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 6789167512429386874900) (lf 1204357)) (node (lf 303139) (lf 79169132494864) (lf 303139) (lf 303139)) (node (lf 1035945575865450695) (lf 1117004865827602472) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15503777959) (lf 1062954524816015372) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3375437) (lf 1062939679261163556) (lf 5033517067)) (node (lf 1351139265865875468) (lf 100059853537304) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 63228026216531) (lf 9298077846437966217268) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 122608834625596) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3252619) (lf 1062942977796046890) (lf 10403094675)) (node (lf 134702591025301) (lf 810733698323644444) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297584173128) (lf 112155823800384) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577781943) (lf 666607518621007880) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 837765199141748782) (lf 16375513148) (lf 14698111115)) (node (lf 1126004372998078634) (lf 1116978477548601372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135030266232520860) (lf 1135020364117213262) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 6051198665889813790732) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 1098959680723976212) (lf 9463472261)) (node (lf 30239724216359) (lf 981863889644453904) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1117012562409111592) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 105014366797860) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167620109) (lf 3424599) (lf 129753378816036) (lf 5167620109)) (node (lf 16107552912) (lf 112155286831128) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369429) (lf 9150593965840568942644) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679219) (lf 13556768842) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 3383707) (lf 11945869362) (lf 46732801187861)) (node (lf 135802102669491) (lf 7379508363183486566428) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 1117012562409111616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 8117315064743311228936) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572230797) (lf 102265520816186) (lf 134153707094086) (lf 121506572230797)) (node (lf 68723839311925) (lf 918833285130780712) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 1117015860944044116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8707601870102859120652) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 91270471270436) (lf 11208302727)) (node (lf 31338833174537) (lf 85767544340504) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173263995018) (lf 963865983540953134) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8389501035) (lf 14966636582) (lf 8389501035) (lf 8389501035))) (node (node (lf 3154255887) (lf 3440993) (lf 7305739406784581795878) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 927853678659469336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748119) (lf 963870381587464246) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 16376389748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838675991) (lf 123156241842200) (lf 1062950674377441336) (lf 5838675991)) (node (lf 66524279136309) (lf 9297996768450533867548) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 1080973869248577608) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 8117396129536604045320) (lf 8389615707) (lf 8389615707))) (node (node (lf 221199) (lf 117653516222499) (lf 14764802140) (lf 221199)) (node (lf 11806208975238779568160) (lf 1116992771199516712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 9298276029010826690656) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 828739304229896204) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 801730900605157412) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 131948911853592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906611405) (lf 900818886352961588) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218402152652) (lf 1004423675128807474) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 8707836071577133973542) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 136347495596056) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 8265042167208377647162) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 630578718649188360) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84628054252200188107210772) (lf 98966985670696) (lf 9003002001051137835064) (lf 84628054252200188107210772)) (node (lf 66524279021593) (lf 7600977378459460927516) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718491165) (lf 1080976068271833164) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558109) (lf 8117477194329896861704) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8191210140627507527822) (lf 702640708586242064) (lf 1099008059235991656) (lf 8191210140627507527822)) (node (lf 15302492292) (lf 131948912050216) (lf 15302492292) (lf 15302492292)) (node (lf 16443613413) (lf 1004418174752014344) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 129751768203276) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 801722101559345172) (lf 1335431)) (node (lf 1368227) (lf 1008885487810969616) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442438) (lf 117653516222504) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642341) (lf 1004403881905946644) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3359055) (lf 7969885242734605287460) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 963870381587218456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 963869282075836468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242088) (lf 1826876) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3473785) (lf 118758665027626) (lf 14161207443)) (node (lf 1098979476296319124) (lf 900805692213231644) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930391) (lf 1135019264605519936) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 738665109706276872) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944730714125) (lf 837768497676632116) (lf 118754235842620) (lf 15944730714125)) (node (lf 35738222026805) (lf 8265123215508996046876) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 9298167932724164952142) (lf 794719) (lf 794719)) (node (lf 1153060609606910172) (lf 7969660049559096819724) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 120956211920916) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 8265105194513416765456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 1135030259721961512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 11006631972) (lf 16846266603) (lf 16846266603))) (node (node (lf 112710479093899) (lf 3211609) (lf 972867686445547556) (lf 112710479093899)) (node (lf 32439284441139) (lf 119852807749656) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672078421) (lf 9298276004821570879540) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 14966997074) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 115460666966066) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1135030259721961536) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 7453250292487068925960) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572181645) (lf 1135009371618508858) (lf 945866979402203210) (lf 121506572181645)) (node (lf 4094074909) (lf 981883680853491752) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942040) (lf 1135043453861691476) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056439) (lf 747674510937079820) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 6789167521225479897124) (lf 11208417415)) (node (lf 57728185999397) (lf 1134992876326060056) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 1135002771931168814) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194637) (lf 1099000915765919782) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301985295) (lf 3539297) (lf 11140562982) (lf 5301985295)) (node (lf 31339638579237) (lf 1080976068271767576) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 8265105215404137693238) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676543674628493180980) (lf 1099000918718709842) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159239) (lf 837759151358033948) (lf 891813888269008952) (lf 12282159239)) (node (lf 31339772715033) (lf 85767544635420) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605901) (lf 9150548940839411433544) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 909801896486076424) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319063) (lf 119857706909780) (lf 16375513192) (lf 1319063)) (node (lf 11806492703664705568800) (lf 102260219002920) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 1004384089891045384) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 9395732492) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 101166076067876) (lf 79791760605869320014209028)) (node (lf 8633913991695749628042) (lf 95663149137944) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097464460) (lf 981883680853590068) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 1004411580903374904) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971768328) (lf 3375473) (lf 801734196187250730) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 1080981565829988376) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106505241) (lf 1135009369000935482) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121147495) (lf 7969624018563054534664) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 10939269160) (lf 945864778902454332) (lf 1269787)) (node (lf 136351858475188) (lf 8265060165114212745244) (lf 136351858475188) (lf 136351858475188)) (node (lf 123709890977997) (lf 9150548943038434689100) (lf 123709890977997) (lf 123709890977997)) (node (lf 68726792364093) (lf 120955406614536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346525) (lf 918813493921251344) (lf 4362346525) (lf 4362346525)) (node (lf 47834057990151) (lf 927851479636181032) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 1004392886252634124) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 8117540246923703418892) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1098955282677825548) (lf 155653)) (node (lf 4362346513) (lf 1116971880478343184) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 1135017065582231592) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 122604942229516) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3227975) (lf 8707691955289546227748) (lf 900799099506311300)) (node (lf 7315365931) (lf 918833285130780696) (lf 7315365931) (lf 7315365931)) (node (lf 999912930287337614) (lf 8265042163909842763828) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 1004418177973239864) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715081) (lf 3506545) (lf 8707691958588081111082) (lf 10805715081)) (node (lf 101716973740181) (lf 1135026961187029016) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865737) (lf 8855446063959214129210) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130803) (lf 6124985639985762959368) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 10939433000) (lf 13556596796) (lf 10537361555)) (node (lf 67623924949035) (lf 7896134290838605381660) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 9298167931624653324364) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 972852293282758664) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3522841) (lf 8117396136133673811988) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 9150395787665754980368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745161) (lf 138546787287080) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 1004421474092253204) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624500363) (lf 3277139) (lf 111061680865316) (lf 13624500363)) (node (lf 16040452263) (lf 102258876825624) (lf 16040452263) (lf 16040452263)) (node (lf 133055538446547) (lf 1135006070466052148) (lf 133055538446547) (lf 133055538446547)) (node (lf 1657395039200706664) (lf 134155384815676) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1220629) (lf 3375485) (lf 8707836073776157229098) (lf 1220629)) (node (lf 31339772796967) (lf 1008892084880736284) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221000) (lf 123151745450048) (lf 136354006221000) (lf 136354006221000)) (node (lf 66527500640313) (lf 738665112659066888) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127537679366701088780) (lf 100066497396790) (lf 1098999263142838332) (lf 85837127537679366701088780)) (node (lf 33539064504349) (lf 810743593928343592) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 1117010363385823316) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 6789140486433576091660) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1351813) (lf 3162407) (lf 8117513229723985657876) (lf 1351813)) (node (lf 1035927981531652258) (lf 9298167898639304491024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 9150395804158429397038) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 1062972118612672548) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3539291) (lf 9003001990056021557284) (lf 702640716170477700)) (node (lf 133602945179827) (lf 918844280247222296) (lf 133602945179827) (lf 133602945179827)) (node (lf 12544308438262711230484) (lf 1080963973643763766) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16846315699) (lf 14967079004) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 918823943845543952) (lf 9002983983354093436978) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 837755296893321244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 8855355999663247949896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812229816) (lf 8707628889501600137224) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990878240020267148) (lf 5637693504) (lf 120960372670546) (lf 990878240020267148)) (node (lf 516155) (lf 100059853537320) (lf 516155) (lf 516155)) (node (lf 876645) (lf 9150593984532266614870) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 8117333081340843999244) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 765702103586127908) (lf 13745036271623)) (node (lf 10920940896786378424328) (lf 109955994943512) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12249124504285601153036) (lf 7527109350565335220276) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639757) (lf 1004423674591936554) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222795) (lf 3309923) (lf 108862791794726) (lf 11745222795)) (node (lf 64325524299827) (lf 981897974504865816) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 927843783054721082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028021) (lf 1099000919389798492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48929945346069) (lf 963859940924637212) (lf 129754720993336) (lf 48929945346069)) (node (lf 66524816023605) (lf 1134992876326354972) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555767837) (lf 9150666034429723279432) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 1062924286098374664) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269903) (lf 1008926174237950042) (lf 9003002015344788996178) (lf 1269903)) (node (lf 13758963845) (lf 109955995140136) (lf 13758963845) (lf 13758963845)) (node (lf 1876069) (lf 860288693024784392) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1098955282677465100) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 7969732111551181389844) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 7526974222785304559632) (lf 15100813469) (lf 15100813469)) (node (lf 118210990497927) (lf 981896874993221672) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 14966423564) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3162443) (lf 972867685371576356) (lf 1138699)) (node (lf 7315169293) (lf 1080962874132037656) (lf 7315169293) (lf 7315169293)) (node (lf 1728595) (lf 8265060178308352278580) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 105015709335608) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570256915) (lf 3277173) (lf 972870983906459690) (lf 5570256915)) (node (lf 134702322573461) (lf 1117024657037197336) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287234073) (lf 109956800512064) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880279) (lf 7453151213295266594824) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 131952334995496) (lf 14764703804) (lf 12550627475)) (node (lf 102816351084699) (lf 981870486714220572) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053652125) (lf 981897974504915022) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067180253) (lf 1062924286098735112) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 972858889278554132) (lf 1409392645)) (node (lf 1026919682161262724) (lf 7527172381168909221904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125705) (lf 1135024762163740712) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807751488355205487591464) (lf 1004400584444756004) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1946296333) (lf 3490133) (lf 118758262374436) (lf 1946296333)) (node (lf 1425552) (lf 1116994970222805016) (lf 1425552) (lf 1425552)) (node (lf 1089990970954113170) (lf 9150566944242804670516) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1990771) (lf 1004421477447696454) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 3506557) (lf 101167015591986) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 783712102706954268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1008923970718318656) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643491687329514818043960) (lf 747672308961034248) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736230924) (lf 102265520652346) (lf 118760544075846) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 837768490630152232) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695256) (lf 1117012562409111636) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 974959) (lf 7969732107153134878732) (lf 974959) (lf 974959)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 6272640672762163413028) (lf 4765048839)) (node (lf 31338833174565) (lf 85766202163224) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398221003) (lf 900815588623450158) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129722712141) (lf 122606687060006) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918820095354028164) (lf 3318163) (lf 765703200144965670) (lf 918820095354028164)) (node (lf 6863008549520194945170) (lf 1008916274136809496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215052822) (lf 918834385179476022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867093) (lf 15838576735) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 98966516703364) (lf 89620666875928) (lf 945857082320977976) (lf 98966516703364)) (node (lf 35737953558581) (lf 8264979100320919928860) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817045) (lf 963880277192114248) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 7305739390291907379208) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 138549404860480) (lf 14496366680) (lf 270351)) (node (lf 1564855) (lf 100061195714600) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 9298276025712291807322) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 101164465455116) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 40134926016521) (lf 3473723) (lf 97867541135396) (lf 40134926016521)) (node (lf 102816082649227) (lf 117653515862040) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629963) (lf 8264979113515059462196) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127590605) (lf 14966734898) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892968591) (lf 3260777) (lf 11140923430) (lf 13892968591)) (node (lf 33538930286629) (lf 119852807913496) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603593) (lf 1116994970222854202) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040563618513076) (lf 6124949611188743929864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 48932092846089) (lf 1116982328255512604) (lf 8707836081472738623544) (lf 48932092846089)) (node (lf 35737953443865) (lf 8043681221830785957916) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556749) (lf 963882476215369804) (lf 68725718556749) (lf 68725718556749)) (node (lf 9298289549712696230074) (lf 8707754990291166740488) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 1117015863829921888) (lf 1062968266563846232) (lf 1826967)) (node (lf 13691846788) (lf 117653516058664) (lf 13691846788) (lf 13691846788)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 118756651761676) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 765693304540315668) (lf 1335429)) (node (lf 319523) (lf 900799095143464976) (lf 319523) (lf 319523)) (node (lf 963883583378350214) (lf 1135019264605519912) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1108016365720617126) (lf 1099000914021089292) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9597722763) (lf 3391821) (lf 1098968476816998436) (lf 9597722763)) (node (lf 1433647) (lf 900819985864507416) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 927840484922605620) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911023) (lf 122609103093820) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3375481) (lf 1098971775351881770) (lf 12013707411)) (node (lf 134702322458773) (lf 819740897712603164) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 981896874993221696) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577650871) (lf 8707529810309797806088) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 95668450885678) (lf 972892974139195452) (lf 14698373275)) (node (lf 1126004372998078618) (lf 1134992876326518812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135028616763637916) (lf 8265105228598277226574) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445872513900345131228) (lf 6789068428839538032652) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 108861583835156) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 1008885487811330064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033081294923) (lf 1135026961187029032) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 122606552842276) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 134151425392676) (lf 81000833945388945089052676)) (node (lf 16107552912) (lf 113254932676632) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045651) (lf 9298167918430513791028) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 14966931530) (lf 7718199347) (lf 7718199347))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 972875381952970802) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 7527082315773431414812) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1135026961187029056) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775554745) (lf 8707610875103090622472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88521223348365) (lf 981886984287633466) (lf 1062958370959196230) (lf 88521223348365)) (node (lf 4362575901) (lf 927840484519739432) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450662432) (lf 1135030259721961556) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 6272640659568023879692) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 7969741127546529169444) (lf 13355786375)) (node (lf 57728185999399) (lf 981870486713761816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173398212746) (lf 981880382318870574) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584194661) (lf 1004418176765280294) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 3473761) (lf 101166210285606) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 112155823800344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 1008906378532257846) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582389332) (lf 1004421478253002834) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 89620666974236) (lf 1098979471933276216) (lf 5838921751)) (node (lf 35737953558569) (lf 900805692213428252) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 1117002666804412488) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615675) (lf 8707691939896383438856) (lf 8389615675) (lf 8389615675))) (node (node (lf 188431) (lf 117658683621460) (lf 129757136912476) (lf 188431)) (node (lf 11806492703664705601592) (lf 1135007169977434152) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 9298276037806919712880) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 8707691942095406694412) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 9002812838871671652388) (lf 79791760605864921497911300)) (node (lf 1053944579064422562) (lf 136347495235608) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832738445) (lf 918833285130879028) (lf 14832738445) (lf 14832738445)) (node (lf 1135039063399416012) (lf 1062972119552196658) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1224988445433233416) (lf 3195245) (lf 990883184466690086) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 138546787287064) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769431) (lf 1008908577555513402) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 7305541231908302716936) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 84628054252196339615170568) (lf 100066497314856) (lf 1062950674377801784) (lf 84628054252196339615170568)) (node (lf 94298575369917379513745432) (lf 918820091528314908) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 105180088500219139439820828) (lf 1117004865827668044) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727329366109) (lf 8707773004689676255240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 79167521751056) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 136347495432232) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 1004421473286946824) (lf 1941733) (lf 1941733)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 97866467393556) (lf 1204363)) (node (lf 1400995) (lf 1116971880478474256) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 119852807913512) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 122605479100436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3408207) (lf 8117459195324550135844) (lf 11476787339)) (node (lf 11745452199) (lf 1008906378532012056) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020455122562727954) (lf 981883680853753908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 122609640030268) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013756563) (lf 3506553) (lf 120957688315946) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 918820090991149084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043081) (lf 113255335444544) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306077785) (lf 7305649318299359805448) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537050976269) (lf 98966985769012) (lf 1062968266563715132) (lf 33537050976269)) (node (lf 4362575931) (lf 9298140883638609985564) (lf 4362575931) (lf 4362575931)) (node (lf 778331) (lf 9298276019115222040654) (lf 778331) (lf 778331)) (node (lf 1139548161054703836) (lf 666609717644263436) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 9932963860) (lf 11074117765)) (node (lf 100617059360903) (lf 9150548910053085855760) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 1117024657037197352) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 14966620196) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 3293529) (lf 8707836070477622345764) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 123151745286168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076821) (lf 8264979114614571089974) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 14497079384) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237060) (lf 734172510832263184) (lf 11946229810) (lf 83418980840616371656237060)) (node (lf 135801968418967) (lf 9150395794262824747036) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 1117024657037197376) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641107641) (lf 93467615510536) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 720662262378037388) (lf 112161125400640) (lf 1062960569982451786) (lf 720662262378037388)) (node (lf 8389107765) (lf 1008905279020367912) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976714764448) (lf 8265123247394833252438) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056431) (lf 6789167508031340363788) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3309875) (lf 765702100633337892) (lf 13355901063)) (node (lf 57727112224777) (lf 98959536488472) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 819754092523339828) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 105014769451050) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956875) (lf 3162467) (lf 972868784883204134) (lf 9731956875)) (node (lf 31339638579221) (lf 1117004865827602456) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 9298167919530025418806) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 1004423677678944344) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 89620667170844) (lf 115461069619256) (lf 14429642887)) (node (lf 66524279136297) (lf 981870486714056732) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 8265123239698251857992) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 9127297032) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319055) (lf 123156241842260) (lf 134156257230956) (lf 1319055)) (node (lf 581699) (lf 1008908577555300392) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 860277697908342792) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 972854491232043020) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 7748461263454904713252) (lf 110510650499207)) (node (lf 4093992997) (lf 1116988373152940056) (lf 4093992997) (lf 4093992997)) (node (lf 12322920488879339946054) (lf 1008905279020466228) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211047) (lf 1004413779926663224) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 3408241) (lf 828755793951522858) (lf 9731956877)) (node (lf 64325524299797) (lf 1117010363385823256) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882073) (lf 8265105217603160948794) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 8117197971152999383048) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378251) (lf 4496818216) (lf 990900775847247932) (lf 1946378251)) (node (lf 136351858475188) (lf 8855355975473992138780) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103322218715) (lf 8265123241897275113548) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 9127657480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830173) (lf 927820693310210064) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 109956800512040) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876133) (lf 1004393985764278284) (lf 1876133) (lf 1876133)) (node (lf 3293443) (lf 972854492306014220) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 6789140490831622602772) (lf 155655)) (node (lf 6509830161) (lf 702640709391581200) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 927853678659469352) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 1004411577950584844) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3260743) (lf 9002839860469435924516) (lf 109960357789828)) (node (lf 7315218445) (lf 98961684070424) (lf 7315218445) (lf 7315218445)) (node (lf 1071978770998050958) (lf 8855337974269622157364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 972882535221231672) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3539313) (lf 9002839863767970807850) (lf 720655664502898824)) (node (lf 134702591025331) (lf 1080987063388209176) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972287513) (lf 9298167921729048674362) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130791) (lf 6272559592575707807752) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 5637693480) (lf 972888576092618812) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 8043708243428550230044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218701) (lf 9150666036628746534988) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792886373586534460) (lf 8707836055084459556872) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3375389) (lf 8707691946493453205524) (lf 872488965)) (node (lf 98967120789636) (lf 9297996761853464100880) (lf 98967120789636) (lf 98967120789636)) (node (lf 12101532535098123534344) (lf 1008923970718318632) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751488355205487820840) (lf 1099000914557960212) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 7969903257133114802212) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 102260219002904) (lf 131403384971431) (lf 131403384971431)) (node (lf 119861130453138) (lf 8265105214304626065460) (lf 119861130453138) (lf 119861130453138)) (node (lf 16175194349) (lf 13288333382) (lf 16175194349) (lf 16175194349))) (node (node (lf 46730922074131) (lf 3391869) (lf 8707854088174666743850) (lf 46730922074131)) (node (lf 31339772698647) (lf 1080949679992406044) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 131948912214080) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643749955258445950943320) (lf 8707601867903835865096) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736280084) (lf 981884785264377910) (lf 129749620686908) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 900815587817930792) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 1135024762163740756) (lf 1827031) (lf 1827031)) (node (lf 1056831) (lf 738667308729532428) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1105927) (lf 3211559) (lf 8117540251321749930004) (lf 1105927)) (node (lf 1035923583015338118) (lf 9298275985030361579536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221707) (lf 819750795330633774) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187))) (node (node (lf 7526974222789667537028) (lf 3178845) (lf 1062939679261524004) (lf 7526974222789667537028)) (node (lf 102816485367955) (lf 109956800512024) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 1116992771199598646) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 852063) (lf 16309182643) (lf 16309182643))) (node (node (lf 98966516703378) (lf 89619862028304) (lf 9003001997752602951730) (lf 98966516703378)) (node (lf 9076653869361651826838) (lf 7527109337371195686940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 9150503904843137646664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521802424) (lf 7453286321284087955464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 990879889489035404) (lf 119857706909760) (lf 129756465823826) (lf 990879889489035404)) (node (lf 516151) (lf 900819985864507432) (lf 516151) (lf 516151)) (node (lf 942181) (lf 9298167937122211463254) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 765688909446594572) (lf 2023615) (lf 2023615)))) (node (node (node (lf 40133852209159) (lf 3277113) (lf 8707628904894762926116) (lf 40133852209159)) (node (lf 1400875) (lf 112155286634520) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 7600896326860307644468) (lf 14832738507) (lf 14832738507)) (node (lf 139104396091621) (lf 1004403883919212594) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706443) (lf 3342691) (lf 8707755006783841157158) (lf 13892706443)) (node (lf 29140480991253) (lf 1008919572671741976) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 102260219052090) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 1099008066416705644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759285257) (lf 981874339434151964) (lf 134152767569976) (lf 31337759285257)) (node (lf 31339638497305) (lf 7527172387765978988572) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725987057741) (lf 9298239987019668127816) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 7453376393276635529224) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564827) (lf 1080983768276009050) (lf 990910672257384536) (lf 1564827)) (node (lf 15369576581) (lf 112155286831144) (lf 15369576581) (lf 15369576581)) (node (lf 7315726437) (lf 1004403881100640264) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 108861046964236) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 6789149498030877360148) (lf 1106053)) (node (lf 15100813457) (lf 702640712344371216) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 1008918473160097832) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004421473555382284) (lf 16577781959) (lf 16577781959))) (node (node (lf 1812045835) (lf 3244363) (lf 990882084149493796) (lf 1812045835)) (node (lf 7315365901) (lf 1116991671687872536) (lf 7315365901) (lf 7315365901)) (node (lf 50033618231379) (lf 8855355988668131672116) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 1062972119954849848) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3309941) (lf 990885382684377130) (lf 5570453523)) (node (lf 101716973625493) (lf 1135039055815114776) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 1117002666804314176) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880247) (lf 81372987424776) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 136350381572136) (lf 852028) (lf 14698111123)) (node (lf 138001260109995) (lf 1008892084881096732) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520908) (lf 1008919572671791182) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719085) (lf 1098953083654569992) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 81370840268820) (lf 2483134469)) (node (lf 1026919682161262724) (lf 900799095949033488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270217) (lf 1008926169741606952) (lf 14564270217) (lf 14564270217)) (node (lf 108807751488355205353373736) (lf 860288694903832612) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42333143965709) (lf 3359063) (lf 120957285662756) (lf 42333143965709)) (node (lf 1966254) (lf 1135009369000722456) (lf 1966254) (lf 1966254)) (node (lf 51133264076883) (lf 9298140896832749518900) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986913395) (lf 1004423676470984774) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 3539325) (lf 8707691962986127622194) (lf 46731190542357)) (node (lf 101717107957927) (lf 6862999529118679597084) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 1117010363385823296) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445145505848) (lf 91268592222216) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86322065875085) (lf 918836589504331834) (lf 120959567364166) (lf 86322065875085)) (node (lf 4362575925) (lf 98960341893160) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517664) (lf 1135026961187029076) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457138689183988937637950) (lf 8117306059743079727116) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 747687702123823140) (lf 9597689991)) (node (lf 22542605918217) (lf 918820090991050776) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300426) (lf 918829987132964910) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584194667) (lf 1004411579695415334) (lf 7584194667) (lf 7584194667))) (node (node (lf 918820095555379332) (lf 3375457) (lf 765703203097755686) (lf 918820095555379332)) (node (lf 8929061901273753084066) (lf 1117002666804314136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441748167) (lf 9150503894947532996662) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867061) (lf 15839518828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 10939072536) (lf 972878680487854136) (lf 1237015)) (node (lf 31339772813353) (lf 8855274910680699322396) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 981894675970031688) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615731) (lf 101164197019656) (lf 8389615731) (lf 8389615731))) (node (node (lf 778273) (lf 109956800512035) (lf 129756868477016) (lf 778273)) (node (lf 1564847) (lf 1008906378532012072) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 9150666047623862812768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 7748461250260765179916) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926082057) (lf 3506491) (lf 7969795170742057713700) (lf 40134926082057)) (node (lf 129205167055019) (lf 119852807553048) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 9150422829054728552500) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007368016167116) (lf 1004418177570586674) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 129753513033766) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 123151745450008) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 1135009369000771642) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982863540) (lf 6272523563778688778248) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84626873552489231146975240) (lf 1134996726765027356) (lf 9002983986652628320312) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 8265042150715703230492) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132995575837) (lf 981896874993287244) (lf 51132995575837) (lf 51132995575837)) (node (lf 2072701) (lf 111059801817096) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 1135030262339436640) (lf 9003074076237361938520) (lf 1564815)) (node (lf 125358017413252) (lf 119852807749672) (lf 125358017413252) (lf 125358017413252)) (node (lf 7315693605) (lf 9127583752) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 120955675049996) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 93468420816916) (lf 1138823)) (node (lf 417827) (lf 918813493921382416) (lf 417827) (lf 417827)) (node (lf 1035941177416278150) (lf 113255335444520) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642343) (lf 1004392886789505044) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3457357) (lf 108862657576996) (lf 10403029131)) (node (lf 61026049810471) (lf 918834384642424856) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 8265069185507607035956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 1564732) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3424633) (lf 108863060230186) (lf 14161191059)) (node (lf 828761849185206420) (lf 837755296490520604) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103972048137830297584074776) (lf 1008918473160097856) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9150697582724241866934) (lf 6272631650169745866760) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 1135002774548742190) (lf 1098993765584617532) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 8043744272225569259548) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135030266232406172) (lf 8265123242996786741326) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1153060609606975724) (lf 666609714691473420) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 909808495569223700) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 1116971880478834704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829174300683) (lf 1080987063388209192) (lf 58829174300683) (lf 58829174300683)) (node (lf 7181262891) (lf 1004411579561197604) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3539287) (lf 7969939285930133831716) (lf 86321394720907)) (node (lf 1966224) (lf 5637668888) (lf 1966224) (lf 1966224)) (node (lf 51132995624981) (lf 9150666023434607001652) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 1004421477716131914) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371656237074) (lf 3441023) (lf 990889780730888242) (lf 83418980840616371656237074)) (node (lf 135802102669479) (lf 810733700471226396) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 1080987063388209216) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775325369) (lf 6789167505832317108232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506840682645) (lf 1008908582051905594) (lf 118760812511306) (lf 121506840682645)) (node (lf 8389140541) (lf 98961684070440) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 1117024657037197396) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105567) (lf 747674507984289804) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 8117315080136474017828) (lf 11208351879)) (node (lf 57727112241161) (lf 1008892084880637976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1008901980485746734) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1004421475300212774) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154239499) (lf 3490145) (lf 7969822193439333613606) (lf 3154239499)) (node (lf 1482805) (lf 963882476215304216) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1080963973643927606) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676557187077582389300) (lf 1004423677276291154) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159251) (lf 810737553593761820) (lf 108863999754296) (lf 12282159251)) (node (lf 35737953558553) (lf 918820090991345692) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 1135017065582329928) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255266907) (lf 9002839845076273135624) (lf 8255266907) (lf 8255266907))) (node (node (lf 86441664369572614215221262) (lf 117653516222531) (lf 134155183489116) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 102258876825640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 1826879) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 9002839847275296391180) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 828752495416639524) (lf 79791760605869319544422404)) (node (lf 1053937981793255562) (lf 138546786926616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906480269) (lf 98961684168756) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598604) (lf 1099000916571226162) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1224996691971784716) (lf 3244397) (lf 9003001991155533185062) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 981902372551442456) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 1080966172667183162) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 7453115184498247565320) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 102265520603176) (lf 9003074058645175894072) (lf 84628054252200188107210760)) (node (lf 136901614297269) (lf 7896125283639350624284) (lf 136901614297269) (lf 136901614297269)) (node (lf 105181121531399715726917660) (lf 1135019264605585484) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727329366077) (lf 115457848393736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214830105) (lf 810727101253746704) (lf 2214830105) (lf 2214830105)) (node (lf 47834058006599) (lf 138546787123240) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 1004423672310235144) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 7969939272735994298380) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 7969795161945964691476) (lf 1335435)) (node (lf 1466531) (lf 810727102059282448) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 123151745450024) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 1004411578487455764) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3490127) (lf 891802893152731172) (lf 13624270987)) (node (lf 11745452175) (lf 1080963973643681816) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 1008905279020630068) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657386792662171752) (lf 122610042732604) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161240211) (lf 3539321) (lf 11409358890) (lf 14161240211)) (node (lf 1098977826827436180) (lf 85767544438812) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930377) (lf 1117005965339246656) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306077753) (lf 90169080578056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 1008905283517022260) (lf 1098997064119550012) (lf 51129237020685)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 981902372551442516) (lf 778327) (lf 778327)) (node (lf 1153060609204256988) (lf 6125057699778824273932) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1155205) (lf 3260709) (lf 129752305074196) (lf 1155205)) (node (lf 127005875364007) (lf 8265123208911926280208) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 1135039055815114792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 1004418176631062564) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3359067) (lf 9002983975657512042532) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 131948912050200) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 900819985864589366) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 14496292952) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 89619861667856) (lf 129754318340146) (lf 99516339626131)) (node (lf 135801968320663) (lf 9297969746852769595420) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 1135039055815114816) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956054201) (lf 7969759126551875895304) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8117288054694580748428) (lf 113260637044800) (lf 1098989367538286666) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 1080962874132037672) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 9150566962934502342742) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 765688906493804556) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 93469494558756) (lf 13356032135)) (node (lf 57728185999369) (lf 100059182333976) (lf 57728185999369) (lf 57728185999369)) (node (lf 59929625468941) (lf 8264961099116549947444) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630988) (lf 122606955495466) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956871) (lf 3195235) (lf 990883183661121574) (lf 9731956871)) (node (lf 64325255864371) (lf 1135019264605519896) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 9298239977124063477814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641320629) (lf 1062972122102333528) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905047) (lf 918823944650850332) (lf 118759604551736) (lf 14429905047)) (node (lf 66524279136281) (lf 1008892084880932892) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 8855446071655795523656) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 945830694041911304) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564833) (lf 131952334995540) (lf 8117540285406610391122) (lf 1564833)) (node (lf 614467) (lf 1080966172666970152) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1004392885984198664) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 990868890009960460) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 7969822192339821985828) (lf 110510650499205)) (node (lf 2885984269) (lf 819754091852234776) (lf 2885984269) (lf 2885984269)) (node (lf 12322920488879339945998) (lf 1116991671687970868) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 12819300408) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956873) (lf 3441009) (lf 101166478721066) (lf 9731956873)) (node (lf 64324987297813) (lf 1135024762163740696) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 9150548933142830039098) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147447) (lf 630578721601978376) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 112161125400616) (lf 108858631045180) (lf 3959660571)) (node (lf 16644513974) (lf 9150503880653881835548) (lf 16644513974) (lf 16644513974)) (node (lf 123709890977949) (lf 9298140910026889052236) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 129751499767816) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797329) (lf 79170474541072) (lf 2214797329) (lf 2214797329)) (node (lf 98530627489893313900199942) (lf 981894675969933352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 860280996711710732) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8707836057283482812428) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155659) (lf 3293449) (lf 738671706776043540) (lf 155659)) (node (lf 6510092321) (lf 6641530507245635469328) (lf 6510092321) (lf 6510092321)) (node (lf 113812943986823) (lf 112155823800360) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 12818939916) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960827576454) (lf 3342663) (lf 891802890870947876) (lf 109960827576454)) (node (lf 4093943821) (lf 963869282075574296) (lf 4093943821) (lf 4093943821)) (node (lf 1071978770998018190) (lf 918833285667848244) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 1004421476508172344) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3178869) (lf 891806189405831210) (lf 3422724115)) (node (lf 99517816152213) (lf 1117015860944044056) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865689) (lf 9298239979323086733370) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130775) (lf 6789068426640514777096) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 119857706909736) (lf 14093533244) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890863261) (lf 9298276018015710412876) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067245805) (lf 990866691792273416) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 9002839851673342902292) (lf 1409359877)) (node (lf 125356406513826) (lf 1008885487811166224) (lf 125356406513826) (lf 125356406513826)) (node (lf 14564270279) (lf 1080981565829988392) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 1004393987374891044) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3342675) (lf 8707773020082839044132) (lf 1155085)) (node (lf 8781505959233624260750) (lf 981886979388424216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133055269986450) (lf 9150548929844295155764) (lf 133055269986450) (lf 133055269986450)) (node (lf 17248952557) (lf 14966898758) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801122323) (lf 3416479) (lf 1062942977796407338) (lf 46732801122323)) (node (lf 65424633258023) (lf 1116978477548240924) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354476007624) (lf 136347495596096) (lf 136354476007624) (lf 136354476007624)) (node (lf 113643749955258445950943288) (lf 9002749773083725561864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280076) (lf 1008906383028650038) (lf 134148204068924) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 95663149137960) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 1008926169741606996) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 90169349013516) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 8707836061681529323540) (lf 2617319431)) (node (lf 1035927981061849222) (lf 85764591550488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 837765193840148526) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 3277149) (lf 1098968476817358884) (lf 918813498284261508)) (node (lf 133603213615283) (lf 963880277192015896) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 1135007169977516086) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 1826920) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 1008895936393117712) (lf 891813885987225656) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 7600896313666168111132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 9298077857433082495048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315055288) (lf 97865662087176) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270363) (lf 123156241842240) (lf 134154512400466) (lf 270363)) (node (lf 516143) (lf 918834384642424872) (lf 516143) (lf 516143)) (node (lf 876647) (lf 9298276023513268551766) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 801717703512834060) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 6789203550022498926628) (lf 22541666230281)) (node (lf 3959808043) (lf 113254932480024) (lf 3959808043) (lf 3959808043)) (node (lf 15906480331) (lf 837768492375031860) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823949) (lf 122607492366386) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 3178857) (lf 118758396592166) (lf 11745222791)) (node (lf 64324987412517) (lf 1117005965339246616) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1008908577555349562) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 5460866824533992112136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945329673) (lf 1008895937198424092) (lf 8117513249515194957880) (lf 48929945329673)) (node (lf 66524279119913) (lf 7600959364060951412764) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555702301) (lf 927853679062138956) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250171) (lf 8117459179931387346952) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826971) (lf 1135026963804553306) (lf 8707854113463434182744) (lf 1826971)) (node (lf 15369609349) (lf 113254932676648) (lf 15369609349) (lf 15369609349)) (node (lf 7852597349) (lf 105012487749640) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 891789699013197836) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 91269397528596) (lf 1138821)) (node (lf 123156108116112) (lf 810727101253877776) (lf 123156108116112) (lf 123156108116112)) (node (lf 118211393151111) (lf 1080976068271767592) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 1004423672578670604) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3260747) (lf 90166933291044) (lf 5033271307)) (node (lf 1351139265865924620) (lf 1135006070465789976) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 63227757764691) (lf 9150503893848021368884) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040943791) (lf 1099000916973879352) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3342709) (lf 93465468174378) (lf 10134659219)) (node (lf 134702591025317) (lf 1135043453861691416) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426767385) (lf 1135017065582231616) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577781975) (lf 8117233999950018412552) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 138549404860456) (lf 15838576700) (lf 12550627467)) (node (lf 855786745484361882) (lf 1080949679992766492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008927827197264028) (lf 1117005965339295822) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 141304224653533) (lf 9003074032256896827400) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 1062930883168141332) (lf 2483200005)) (node (lf 1368103) (lf 918813494458548240) (lf 1368103) (lf 1368103)) (node (lf 118760746303624) (lf 1080983764853276712) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925227) (lf 1004403882979688484) (lf 1925227) (lf 1925227))) (node (node (lf 5167521805) (lf 3408215) (lf 11006705700) (lf 5167521805)) (node (lf 16107552912) (lf 109955995140120) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610195) (lf 8855446060660679245876) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801155093) (lf 3359103) (lf 9002839868166017318962) (lf 46732801155093)) (node (lf 101717107957911) (lf 810733699129049116) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 1008926169741606976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 7969741112153366380552) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506572230805) (lf 927843788759089210) (lf 129755660517446) (lf 121506572230805)) (node (lf 35738221977629) (lf 900818886352863272) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 1080987063388209236) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 738667311682322444) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 7305658340891777351716) (lf 10134560903)) (node (lf 57727112241189) (lf 927827290380009496) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228362) (lf 927837186387722286) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68726792478797) (lf 12819152934) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171471) (lf 3408225) (lf 828753594928267302) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1135017065582231576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415315) (lf 927841584434233398) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305913909) (lf 16375513183) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691192343) (lf 102265520603160) (lf 101162049568824) (lf 3691192343)) (node (lf 31339772813337) (lf 9150422815860589019164) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 1008916274136907848) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 7969822176946659196936) (lf 8389615723) (lf 8389615723))) (node (node (lf 221207) (lf 1008919577168183374) (lf 134154915053656) (lf 221207)) (node (lf 35738222010401) (lf 1080963973643681832) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892581) (lf 9298240000213807661152) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 7969822179145682452492) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 8117369123332002562084) (lf 79790579942186610048679940)) (node (lf 129204361715851) (lf 123151745089560) (lf 129204361715851) (lf 129204361715851)) (node (lf 130305886871693) (lf 9297996781644673400884) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416036) (lf 1004421476105519154) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3342697) (lf 8117540261217354580006) (lf 1187857)) (node (lf 64325524332597) (lf 131948912214040) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106603545) (lf 900822185693216826) (lf 48934106603545) (lf 48934106603545)) (node (lf 1117027414004498612) (lf 6789032397843495747592) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84628054144109948558278664) (lf 95668450738216) (lf 990893080071340088) (lf 84628054144109948558278664)) (node (lf 66524816023577) (lf 9298059818845317169180) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 1008918473160163404) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084845) (lf 7748542312855034740744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826959) (lf 1135039058432458864) (lf 1098999263142936668) (lf 1826959)) (node (lf 15302459524) (lf 123151745286184) (lf 15302459524) (lf 15302459524)) (node (lf 7852564517) (lf 14966390792) (lf 7852564517) (lf 7852564517)) (node (lf 1157563659344281824) (lf 9396092940) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 6789203541226405904404) (lf 1204359)) (node (lf 1351843) (lf 79170474672144) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789254) (lf 1117005965339246632) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500754985) (lf 1004393986301149204) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3490125) (lf 7748524313849688014884) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 100061195714584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102157552558725185994768402) (lf 9150512901047276126260) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 778300) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3449251) (lf 8707755008982864412714) (lf 12013723795)) (node (lf 1098979476296319140) (lf 85766202261532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622509769) (lf 1117004865827602496) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 6789140484234552836104) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 819754099167117364) (lf 990910671452045372) (lf 1286173)) (node (lf 9224227823600260169882) (lf 8265105201110486532124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 9298140911126400680014) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 81373255860236) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1122437) (lf 3178789) (lf 115458653700116) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 1134986279256752144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 1117015860944044072) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 12819136548) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 3178841) (lf 8117540260117842952228) (lf 112709673787531)) (node (lf 1466419) (lf 117653516058648) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 9298239976024551850036) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 14093639762) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 1098976173398392882) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 1117015860944044096) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283609) (lf 765686707470549000) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506840682637) (lf 1080966176089964602) (lf 120959835799626) (lf 121506840682637)) (node (lf 68723839311901) (lf 963869282075574312) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890961569) (lf 1135039055815114836) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105535) (lf 91268860657676) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 31338833158153) (lf 1116978477548142616) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625469003) (lf 1080959575597416494) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389533805) (lf 1004423674323501094) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301723147) (lf 3514795) (lf 8117396146029278461990) (lf 5301723147)) (node (lf 33538930286643) (lf 1008918473160097816) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 1135007169977679926) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 1062972121699680338) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 819744752848519196) (lf 7969885253729721565240) (lf 14429642899)) (node (lf 66524816023607) (lf 927827290380304412) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 8265105225299742343240) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 891787497708158984) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 119852807913507) (lf 15838576744) (lf 1319067)) (node (lf 11806492703664705601568) (lf 918836583665713192) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 1004379691844468744) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 891789696731414540) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79791760605869320014209030) (lf 3473729) (lf 7305739405685070168100) (lf 79791760605869320014209030)) (node (lf 1053944578863022218) (lf 95661806960664) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 963869282075672628) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399366860) (lf 122607895019576) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1224996691971784712) (lf 3285391) (lf 1062940778773151782) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 1008923970718318616) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 1116994970223018042) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147507) (lf 76974940848136) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054252200188107194376) (lf 4295295011) (lf 13288128572) (lf 84628054252200188107194376)) (node (lf 12416630964) (lf 8043699236229295472668) (lf 12416630964) (lf 12416630964)) (node (lf 105181121517887267174711324) (lf 8265105227498765598796) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 68727329235005) (lf 118756383326216) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214830097) (lf 79169132363792) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 918844280247222312) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007269) (lf 1004384090159480844) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 945832894541742092) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 828743699323617300) (lf 1335443)) (node (lf 1351717) (lf 7379508356586416799760) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 131948912214056) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 9932890132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476885643) (lf 3162451) (lf 8707755005684329529380) (lf 11476885643)) (node (lf 16040452267) (lf 1116992771199516696) (lf 16040452267) (lf 16040452267)) (node (lf 133605092909203) (lf 1080962874132299828) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723052) (lf 122610311200828) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161436819) (lf 3187075) (lf 129753781469226) (lf 14161436819)) (node (lf 1098979476296204436) (lf 963856087935942684) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159866687688) (lf 117653516222528) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528305946681) (lf 7969732104954111623176) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569877) (lf 1080962877555081268) (lf 120953259130940) (lf 51131384569877)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 1008923970718318676) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 6272631652368769122316) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 134150351650836) (lf 11074183301)) (node (lf 127005338427527) (lf 9298140877041540218896) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 1135043453861691432) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 1004421475165995044) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 3391835) (lf 990882084955062308) (lf 112710479126669)) (node (lf 102816619602099) (lf 136347495432216) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045589) (lf 918834384642506806) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 14967046232) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 837759150552727568) (lf 134152364916786) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 7527091322972686172188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1135043453861691456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284696) (lf 8117333079141820743688) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 990879889489084564) (lf 5637668899) (lf 9003074068540780544074) (lf 990879889489084564)) (node (lf 8389107741) (lf 1116991671687872552) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564909216) (lf 9298140915524447191126) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 93467883945996) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 7969759141945038684196) (lf 7305658333200028598407)) (node (lf 10920940888539839889416) (lf 102258474024984) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1495245658989871116) (lf 9150404814656219037748) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 139104396091627) (lf 12819185706) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745239183) (lf 3228003) (lf 91266444918822) (lf 11745239183)) (node (lf 33538661834789) (lf 113255335444504) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 9298276005921082507318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 1099000919121363032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 927831143905607708) (lf 120958627840056) (lf 963870385950048390)) (node (lf 35737953542185) (lf 1080949679992602652) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555767885) (lf 9150593976835685220424) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598971) (lf 990866690986704904) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826977) (lf 136350381572180) (lf 8707836095766389784658) (lf 1826977)) (node (lf 680003) (lf 1116994970222805032) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1004393985495842824) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 76972793757708) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 79174032212100) (lf 3162439) (lf 8117396144929766834212) (lf 79174032212100)) (node (lf 7315218469) (lf 98960341893144) (lf 7315218469) (lf 7315218469)) (node (lf 12322920488879339913230) (lf 1135006070465888308) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 12348809272) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3457393) (lf 7969822195638356869162) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 1008926169741606936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526963769429) (lf 8265123232001670463546) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986896983) (lf 8707493781512778776584) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107144219) (lf 113260637044776) (lf 1062958370958917692) (lf 6107144219)) (node (lf 16644513972) (lf 9298077833243826683932) (lf 16644513972) (lf 16644513972)) (node (lf 139103053766861) (lf 8855446073854818779212) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672658288700) (lf 134149546344456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346521) (lf 963849490866044944) (lf 4362346521) (lf 4362346521)) (node (lf 98531217785703672605851654) (lf 1008916274136809512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 1004400582834143244) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 9002983962463372509196) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p34909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c3cb4cbd955e32f41ac8be2a6270ecc988c56325cd4c3e10b803525b2173c114530d8322036c0f852ad8fb21674984848d117a22fc4988927119a22bc95681c9099120b643e882ca617069414681a2a5cf081c973530983021d5c246852ea60f1d7c1c845b38b3216ca982c4ff09da3092981c03707dd4c0628384ff09da2bda97fc6870d0a178297ec8d1122b245c48a52fb8b3207ec2b185aea5f34be497d8a6106ae297297dc36f06ba2f0a97cc37106b60db454852f79ec23bf40cd8f109e1f4bdc787819f03423b9a787cf0f03363bea97bcf091de206747af52f580a24bce019807ea5df0a6c13952b38bf64aca969c7b10f721e4a5e8c6c525dd2a7e5e88a9e969f4b4c5b0839b169d4bc62d2870f0812138a977c11f094d28d66108af100ce28d2976cabf07362aaa975c7e524d64ba696a85e0a5cf16643f085af24ea1bca296c17f091a14b2972c0390111492e01e924a87270f241c94cc588ca0fc25e8ccc506d60d545e84cc597e60d646624f039e563c0c0cd8eeaa5c7010c1f84a9f953e29cc1a98abea5c3045425452df802e01fa96ec5a50b42148296dc2d3004209ac0c78394a5b3014412352d78b46169425152d58c1e182c3e542bb842a0aea969c3a7076633aa968c115094d4b3e3af8392a4d71f949354a9395260d4c55752cd8bea08a2965c603009218a4964c075258f23b4403c8cb100d4b160198084a5870d140ac8084a58308242c592bc872b0f241ca52bf87921d7c1ca52bd830e070295dc645014609da95cc6930d1e17822dfc7ed0b7d4ade51580ab16c94ad62878d56a02313ec27a84f91abd3e4e808816b02ce3e4a808cfcf02ca3e6262fcf352022059c87f435186a24ad495b8c5b06de317a95bc35506ba31f295ac351151a29f41ab8a7e90331ee43d78746845b085c116422b8bf6010c11542259196206201dc03b044908b601d822c903721bc40d52b3808608a2904c61124114ac609881a4a55f1efc3dd87b9047a0d1c0f482a6847f1efc3dd823f054d4ab627f85ae890b16840708484a55719fc1e380d1052d4aa63e887510caa15643c0869f254f249449388fa87af1f4c1e08207076a0f5a952c7d507a94a8e2cc87dd0b614a5e10b8313252d4a8635884bd020e04dc15d885510294a7e94287e30f954a762d385a508314a6e0b384bd026d215648f8854a533195c32c8d82a52f00fc115529581c20412255c11f09550ca61e28328a52713a427a8ad2a4e30f04938529180ae03ac20c4245843201741518244a51f13a427a8af2a51b0264226528b8b4a19dc010818303e1213e43881ed9262213a0eec1dd03da0412944c5990b62068c943c8cf104f249c413488b91162262942c75b019b1d642f040c98192003c066528384320912940c099089d482610c9208a4ff074407a527d8eba160c3cc527b82fe14c2917c5a701d648ba93cc09908a149de2cc820724e216c493ac87911ab235c46a5273807608a2938c20707b149be01c9227004149b63ab8181070d1d9e1e4876724d71a143e552698b460f243b487ca838b1ad42f087050ddd070e0e181d70389499e1b58359197d49962f482228c0f181c0258400a4c701cc930c83910072484401525f81fe01fa92ec1970a521db42c947498ebe1f2a3a2c7490f621d1292dc03101fe031a92cc0c3035a06cc0f848f5922223d292bc5d50ba209d292ac7750db1494e389815d0685494600a800f0105493e00783eea49b174c925c47307e1492625b81090271491e389815d09c120be0fd81d50b5e20bc49888cca48b04e4921c83d102f23dc40b524182ea48fe396923d9042235c48d414b8eba150a0a2c14b00220512044c0970185021e044800d010d48ee2d085bea473489c0a052378c8a028c22752358ece0e42919c097053609d2918c1410036489c08080c2a44f044408781f09087489c421522f8d2a1212451c8a320b91e7614190608f371e6c3d7879ca45b016c010522b843a0c2c8ff48498b4e12123ffc7ff109148a63d686a1125e222e49888f890ff247c44547f38fe621fa913c91f11cd22564808894a44b11d485848a385064222440c8e7120e22023fcc7f91145488e30183fe91d311c41f847f78fee23a2440c6290b921b4a42cc7f910b1215e3fb8880861b085c1868224908b21144908856a4432484422521f8bee0fc290ec2170449486e08981488453085c1145219923e210a90bc217045948563028628a42703e4908c8d310232404408467782ae056c01046738cee1744339520f82b20554010520d8eba06242a1520b8cb602bc230520980ba091a903c5a3087e1212902c8671262248a379c3c107ad1bb637985d30dd90d46902920706d20d445485207a40a33141a78abea40b0d8c1a58361153d480e28084ff09d22bea900c3a119c947fe08986bb059d47f60ec81e1038147ee56d8d8109ea35e28fcc18503121142834c1db03c60702833d06720d247ea839d1f920e60b5c175906aa0e744c416c90889f8f3f1c7d282e71fc541a6834909305b244da833d06705de0b5c1759072a0d30b741799068a3f747ec833d1fd05c60be483351fda10a0b7c89751fba0ea44a41739152a3f344ac83c82df229147d601e91f4a3ef00e40a44f91a3ee47e401280291f2147e68fb8f01005a3b9a8fbc027005600bc77451f588d20fc28f9c20707a9) (ReplayFast.packedGroup 6 0x4ee60e893a0a76f48442d953b58eae10cc29853b387aa4ec64108174a75f483c1a253ad8ed2151a9d5c22f06554ea627883f5274f1c040a984caa74b174c16753a381a24e86379935d01e94e7e9b2939d994e1a7a9cdc82d12594e661458fbea72f06043ab8388a72b3f041459122a72706042985391887e32aa9c7c05125054e363e985650cb64e2e98685b0a4ff49fc0d353898be60fa29c3c15102e94e163ea86f28a5f15242bc8cab194205fc3a8852f034a12dc3bf538383ea2a329c0c5f5044d4dfe0c48544a6fb184420b537b83c604129bcc17f0aba4dde3a88530a6eb096c7be537383fe2a329b8c86f1255208e63e8207196a1f7c41185b2a69b4d349a952a1a5424d4a9b7c44301494db621f922ea6d7082c2c385bca6d3064c3b48544a6cf100c24152ef825a0692461c403090e1f042714823a5de2a32351c16f1046230a34ec6a30f461a72965d2cb0f014d960fc93638fbe1bca3d3c20d25961e9c54653618afa16f29afc68b0d514d764098878a6b74d4c9acc55f19414d162c49344a6af1f843795355806a485a943d287034d4d4e3f086f324ea16c29a8c0e126654d3e47f86a0a69b158c650534b8132032a9a4c75d0a89329e43d8904905308342de482586d60f423d3c1f5041a48ec2de84e70a2e15ec6508ca7195604b40a8817f091a06944148825116222f426487a70a5d4d1e99d85b2a68b082c2de4821904221e29a1c17f0ea24d06246852ea67f19f4350533d8b624cee46a8902a67315bc65042998d060a6299bc7510a5d4cd62d7930d8f024c2648588cea5f302fc0de52ef8a023282975c09b01462122909c205015e484c2d852db809a013c0f852cb8a9216f2961c689090d4ab600a807ea54b23dc2e652a18ac2328294dc6890d514a2620184e2a4f7034c07b5277806a4872935c8ff0d3d499608f86c505a1496610c92eaa467087496d5231807248c2911c03924b120be2cc882ea3e71bec9564a9f87964b0a49cc421259524de10a92a0926b07ec94448818bce2202296c59b0a5924ce013929a92630f0493b49278b464c32492c59b261124863ad926a923f08649774917a5f22a7a488c3c1254924062cd927a91af0f6c91148cb84224992460c21b24650f661e083d8852f0f1c14b443d87ba10f22d8c5990b610fee1ed83fa88030f6c200432b878a0caa11cc213047108d61098234846f084c11b4233842608ca14cc3c705310e161e183848447084411142bd842a0af243ec3c123e50f561e083d487a70f041e943d187820f4224cc3df09310ff61ed83fc87ff0f6c1ff449587be125224bc3df092d14c62cd853088fb167c23e487b90fa21ea411c87d1045075646b81d49157235c455482b91ae20aa44bc8d7112d227646b889c90df235c460481391ae204a410c8d71041002e437800a908321bc420480990de202242ec86f10b91fee46587fa9193232c46448bb919622ea405c8cb1015229646588a491ff240447f48539202214a42fc91710bd22c648b88b09113245c444490b924e249245fc927117d22a649388a89127249c4494869924e21a2426c9271099238649888e0917b24c445e48ad926222b244cc9311131219e498886691ef23dc48548c791ee231a432c8f710c92236488888c9173248445c48db923e236a3f8c91f0fe1227e48f889e8f5b24e43d6492f92661eb2472c9370f59238e49a87ac91c324bc3d645cd91c2173246fc8df0b99237646e85cc91b7236c2e6483591ca1732419c8e30b99075641a81d4906320cc0ea47fd90620752005c7fd00151fee3fd800a8feb1fd400547f18fe2002a991c04107e10e1e1e1838687130f0c1c445338b3614ca297c59b0a5d13262ce84c889971674265447b8b3e11ea23fc59f08fd10e61ee843888770f7421d443787ba10da24dc3df093516be2cc85ae8b5716642d545ad8b3216b2988c21b26454c1e1039310a5b30f24983414b8b46052a2dfc5a10b7d4b3e10c92d8a5830f249675271817e4b0201dc217007508fe3f0927081cf039c11f44ab8d8a12aa936c3c324d9181e1ed8606a49b00f49265235879248d2906c58324190c3601f830c854f0f341534227842e089a244c5a7091109c610d827084eb086c13a4273843609ca29fc5a30a7d47fe10e91fe8907169c24144818b4e1202243c5a7090d0d061e58340868b0f2c1a2434787960d1a1cbc3c9072d0e461e48390871f0f241c742478432091a121c2190485092610c824884ef086c13b42cb843a0b2a167c21d059d090610c824089cb169427244e38b4a138a270c5a509c10cfe1e5833e86870f2c1a142d3843a0b4a166c21d05990b4610e82d084f3086c13c44dd8b4a137226fc5a509bd4cce34492068a8f168c2a345438b46150a2a0c5a30a8115162d185448b7716842dd45b98b4216e22dec5a10b794cc62fa9272a577086c95d52978bf24a5a115c2170455491e2d29246a4a70f2c929532f8082487a996c4710ce94cae0b8932991a2207e48b881e848b1844122484b922e212a993c555194122ce46b88b290c7245c4315325830e06ea991c29d013609d2990c22512194c7e307874091d317cc474531d8cbe19942f0531b80ba184420c5319843a1d7c3ac82d2a62f039c0718020a62316643f085ae997b4bfc3544bc5873a4c42549ccbd1526298c1aa8bc495270dac54953158eba)) (q (ReplayFast.packedGroup 6 0x99c9cb5437860e4faa165c2d50596419aa1ac041028d50ce1c4942f0de54d5e103826707361d5c0c0935728630e24a17c86910e550b604b942b8c7a09d2a14c20726ad4e4e3ab9392a84f061c96052b182fe155c958542583c64c441ca526b8ae219543e881fb27ba49ac9c553fb91c24fea93fc1f7102620ac93f5211a7ba484407a4831906203d2a10c03101851bae2f886ea8473011c11c540980d205d2a02c7510f014dce9b981a4810300cc04053fd857249b2165c11305954fde0ae84e2a7171f4c9c553f3888a06442a25383887e4e0a9edc18d03e14e0e3d787b30a8a078c4244d018ea61d446805373905621b2935c8d30f5249aa9adc75112024dc43c053598072030a99cc1e30a894ca63fb88dc90471f94411520b838641a40e0920b02094c9e2809306a543082c9ea520b806601eca034cb9807a23a265ad227028d32c61e493f2995700cc96d802099434b6c03f4c97a61216ba647c03707d531f61d9941098db207c43a83d8988719144244bbf8fca19a4a104b3b81623f82511c1fb0a0204b499492fa90471a243d3c6690d5114be904842e81a303442978c7d0f4e02fc07f8c8f10464d146588bbf0076288c9ac87e11ef250644984a23977e31f42978b3b104703443d380ff18fa32e41da8a228f4f31f4068852f0412208c65a82a918861e9c95e81c118da06141cd826704e244223d3cbbf18fa14bc3d38b3ba68a32c43f08549280a24c2411cc7d0a5e1e9c9a28cb1040e0344104869716764af4636839b26ae21e446a882296771e9c59d8c7d0a5e4d1465880d1041215249e1839b18da061c96081bb022600cc0a347a798fa0344297820919721f541da8fd9192e32c43d38cab0ea2328465a82a90fda482c2de854926e64f32650ccb9192e32c463e83b50a5e1a5c32b918f264e19ca64bcc7d040e4a8259dc52f268a32c43ee80d10412041494a80cf20d2325c2c58583191e32ac32c93fc951b09ec7d347a7831215f40e0452f8a5e2cec0689339191e2a346508cb10fce31f41d987a7277932860fd940918f92a3699c8c8f167602c46508a8d028a04b47cb533996764ce41d98c7ca6a717442ed86eea69b17e411353399676034429793bb196207ec9a68c7ca4af3d6c844825b2319482e14582852112442490e8227001e495a297cb3b197214bc6478cb901a202c41df8fd901fe288e7ad918d177e00ec12d90888a5f14bc59d83bf267114be59d93831676288c9ee8cb1077e31f49c287d510f221cc437882b121614ba511c8d910f64e1463e40d194464f6c90593451962081463e93f7191e03440c48187195631b42a6839b26a503469fb920b18fa03449ad839b18da1d7c1ca8097284700f4063541f916223429adca2327b6482c9a28cb1040a31f49fb935b191d50762038486a3ff09fc8844e07851242b24d0d05d0512447a068d3db18fa50747ec839b18da061c905875f134203440e18e0b1c0e0e4c15a87e50f2e1e6435d91ff0d4a4c7438887caa83b288c0578c8f27ef0ad49ed8c7d1446482c9a28cb1040a1f949fb8669283d03469ed920b268a32c43f08a23040a15242c5858326a616c4647839b11a602bc636881101a2061c3af839501ea310c136826b01a611449178c96a7473fb48c59391850e42b2905d3db144632e463e82030faa0ed4a0e80a727464e8462180d3192e48bc9c88cb10416482c2de87ed196a195c8c7846f0ce5482e65c8c7d1446080c1da87d5283a029c9d080d3192e4e8c621922f272232c421886f310f2225c9ed85490b0e482c6475391a6a615942a79391191d507665c8c7d076a288c10193db25423f6465880af264e323a9f0cf7b1e3a093c79653db94462cec0fb80ab27c232e4a0e8cb50fca31f41d98fd9019219a49ed8cb10b0a50863cc941f8f761aa29edd3db26a550765118b3b015607dc34b8c7d05620ecc3ef8fd9274203240698c9708d248baa0dc5850b794f865118b3b01564f8463e541984ae42b2a0bc8bf119d50564378530a827082c2c393d4a64f082c2c381c1257a06246368cab073e4c9c8c554118de6069ca07c82b10f1503606980f4a7c3288c0fb938510f220ac40983b727c203d493f8c4301a615c42ae8c97191e4db46555339a672462a9a2c7e72689502e35f8714a813159c1d99352a51702ec94553d782fa4f5aa03c183030a00829ebc3ab27ad50161b58a8ca807053c0ba54018d724b429ffc1f1066e0a9a9fec67d08664ff2418c81110614ff634f888b911611f244dc8bf11354fee47c869e81a3081406880f5101a20440f688d30b621e8c3e98297197209941338c6d27db061c95f5329a65205da955c67f01a2233446981ed102223fc95593ed01e94fe63d887b90f314fde3f293f70cd21e629fbc5490b164d4c1da8cb8a7eb1c2c3e5468388661a0c23e53f38ec60e4c9f8c6bf0f954fbe3418296a7db0a1434f53eb807e485a950c3b525414fa631493e78fee20e29f2c87911aa16ca9f1c75d0af61e629c2c3b727094f8606880f4a7bf1f0415353dd8ad21f4c2d853db8a9215443cc875d19554f660be93d78ea60e229eac7ed0b794f4e31e827288c3029c23053d18bee0fba9e7c7d5279b1bcc9e5c7812793242c43953c7840602bc9d053c580d203da9e1c20726a54f069a3869ea77f10c423e53bd807a0faa9cfc7df273d4eee3f385851051) (q (ReplayFast.packedGroup 6 0x1abc084885d1f3e243c12d8223106e20fc41e889f044a23dc24c849b1266492436c86d7098a14a40cb876d0aba1c5c2c985231ff1243e7cf8fb1121e41c412e82551f463e74864c32d048d243e48792551f4941c67d886af1f3e042440d87ff1266492409b8fab032e05947d1907105a63e9492a819f120e3eb444f849909361314294851f0b2616d43af8794a0e30c841968f9d1f43181411c4f9f85fa0bec7d2485d90ba0ba417e8fa090bb1abc08483df20e2095412d8f9d1f423ec41239283042a0c8414d82bb1f3e215442e8633120e20d430b86d6a0e31abc0848bfb084241c424c84c5082e3f92838c8a71082232c7d34f8f9f1e3fca7fdc603084218a27c7c1090bc6008c1ef8ffb21923e3c12d907105ee46a2838d0c904223e3c032c06504453fee14590b29fcf0cb41674065907e089409b8fe700ca2fea7f3d4e7180d107e2e985cf00460044006903b083e3f9c8f890c70516400a7f3cfe723d642e41458ffa9fcf04242e885e30b9e008c83890c51f16400417e8fe7114e206c42081372492088c05895349fcf1abc0848023001e003424c849b098a14a420b8451236646ec024808f1fcd41c68388feeaa6b01b46a04fe785fa0844357810907be1fc40058907114e3f9a838c28b215d3f9e24c86d7098a1c5c291441f89ce122c20f8417098a491ca9a90711f163f9c8f85535a0063bf47f3c1671fcd41c6838816705163c8a838cfe70516431a7f3c1090d5e1264453881b026e0b5417482fd059e41c220fc41f1fce427414591b2883f54dc20f9534aa6f2b140b395359f163c8c1458efcaa671ee43d8951b8dce1e52a2fc71328bd488600d80ca9d2b488441c48458fb60f54a9587288b8b215441b42359d2a20dc11185c50b820aec42282349d2b486442a951a9cbf07e4a084dfd9bfa3a5271bc7911c2317c43784dfd9c6e397c13d82891bfa530c7084e5f9cbe38daa98c16700e954be31d86749cbf09ec72f552d8e761bbaa95c87b123954a615e885d1069549e3ed8729123a21ec1ec55258fb60f62a91c0392a4304540a1551f8bb61ba2a8ec52b0935546e11a85c905755466008801b018d545e00a80c6aa2b004400d80c4a4ab12dc3579254aa27174c2ed8674a9c31c7436b4e5fa98a397a237c46f29c1542e1e682b2a8b314ac21d4e4fa8b2393c23a87c90f6e1aa4a85551180e64b1c313550f885e0fbaa6ec169026d52662fd92729c9f393ca4c81dd29b954363018626aa170f3415655098d72129aa83c6b90bc154161798222a42f17e41899216aa07175c33a5501900e53daa7fc5f10dd2176c33654fd8b9e175c33854fb82260b4a91ed23d02e153e62f887910dd1527ea4f8ba8a9ef012403a5487805e059412b9486a9eb003400b81468c4b4f9c31254f38092059403a54e58c8a028c13c54599c9e0f2c1e694e50b9e090a994d3290c5147ee9f386269aef47ec6bb945915a953c61e58916a9df00441f851fb898a47ec27984fb15ad53b600683f0a9cb539472754eba64224caa74c7f911094fa62f493e9119528e627d850d147128ee51d8a0309ea2902a73c837107e1fc411280a9027153961e583cd29c70fc40068240a96f00bc1788165296d538631d9278a9bf17cc1f854dd879a0aaaa6dc16b00e90fee30183faa9b3014c20b54d78e3612f436b54d58bee492aa69c47507e1534635c86e8a99f047c36282d2a99b18ec33654cb806e0fb2a64c03d07e1531e23a83eca98b0f241e694b8a9870f241e693d2a98304dc99086d6a97f1aec1664c6f873a31ba1bcc73b06f152f60dc91f6a9772cbc596839f167952e604b8270a96f04dc92188caa96b17cc23883e8a96710843018049080152c62fb9302a95f00bc09b9243044552b6359810d093152ae08a8146a95317dca53c42d2605529647b883ca947004490b54a18d724b82a4fd49f06a60d6453f549f94b60d545d6549d806a526e2fc9216a9330f2c1e6949780a20902a38c4fb28e152561e1875311c14e8610193a0a927127c27253f18d864fc2a48c7530f01523e810916505fa41e2a46c7ed1051522e10685bea91302fc10481c0a90f01d4a42d261044548b60f894572459520e0c987690a85520606d80dd0041506e3f3941aa8ff4d741ec547d82fa1d4c1c3547b8a9a46de21991b6a8f3083491d540d840a5032a3bc2050b6551d6380815306554f661df826727b151ce2b481a6a8e3054437d84c8a8df1b1c18e546d8ad2308aa35d20f00420b041a154698cfa1a7a937c097043649baa33cf5302ce409294cc55d0aae36ca943d2870b5d35fe94c8dcf0cb635faa2dd45b22e61c7c8f8545b8e361c8c8ba52b589f6141c6cf5011a0222c1c56584f715ed404680892b51b85513ea278af109fa2b32278c4f128b5519630d8c3ea8c7187499f44f18a1613c2a30c6570f09517e0ae84e4a8bb153c52c545ba8b635642868ac6a8b713cc27a8acc89e314242788afaa8b314348fd5457823a04640f854558c3e1092586c6591619514e0e092bd030a09daa28c50b0a02354aa27c50909fe2b12a26c5650ace157c5c9544b83fe0ec43ea836107a951263ea87510ab24f32a23c3c9030e07c2a0ec0e90d125072a22c1870729510e0349402a883158428092e6a87f1f7432b87510a9e1e02621c2750d1a310aa1ec69501d6121aa1dc18526df03949b754398736) (ReplayFast.packedGroup 6 0x44c1684ead8b4a169c30286031cae4c6c756554baa963882aa9c5a10b46155c2b18d7aaaa318f4337554fa6761a7aaa6c52b0b4616946ce8ec70b4e3afc2638ea7263654e47288def04aa306aaa5d2971c760a1c74c55498d76044c18582d091c748ac73947258e4a24544715545aa9216842d295451b4555262d085a52569429ea6a85a103be079c2d1932f214d2f2e5f483551795551e3578aff2491534e01e85f329a554f601e88e92a79551627a8db0aa8716842d2842d0a3d55062d285a3094a4b5c00b85d9253946ee3da87c3069246ea97ed2fd0e594ad628692b4aa7f014c94e553d8f7a1ed42d085a308e61e542c655398b4a169ca9c55038b9e540aa9dc475265d54e60298429082554de23895358be64c8aa73c29301de0aaaa6bc5a10b462e4c6d685511b6551762d185a728b3028c3228452a82311949f7c5a30b4e1134225800f0ba20fc23d1c7a30b614fae9e4877c845b17e411644ab8b4a168c25553cda52e1e4a990c113028d2c0e09b8affa6421b62529ca53279a2bfc2b48b02a79b15442ae8b08954f168c9e68ab9154e0e7c58153cd8b424f34584855515d94f362a7854b15e54ee606c93eea6fb11640ce8b74a6f716942d1854f0ac236726dfc5a50b4636942a58dbea4bb49741ec534fa6761a8297bc7df07a549769a7887691d723dc47551f18b4a168c85251bb8e824b728d4c6b925ad429e0dd858ea14b045425250998e761482838c32105753fce01a92cc9f630bf41114e058e2e4b726fdce05263637ea7cfc5f527d53e3e31d844a9f131f4c3c24f738ae202b40fb87d1076e4ee4a084f5997263cfe2a78b8a9e471da40c983949e1f0edc1d58aa29e071f543a893cc9df701749be4a5394a6517452a4ef58fd21d1a3a4c7e50e913bce39182530c5128eea2b84a69473075c9bd49cd947228ea499c5e729ad0ffe047845928b10f9e13e8f428333172c24d410b806e3dfc1f3810b006e010c011819908ce11c478e82fd12660ffc1438f5892670a1c7af43ff896e1abc084819d0a56492424d889f102906661f3810b07c600dc0218023001e00340cc8f251f1617bc17e84b70d5e04241ff8837107a227c47b84990dae535c26287170a463e120ccc28b006e010c01185eb03320f9a452c8a510b5042e01b804102163c32487c7e90e7e24363e086a88c2f122c2a4890c87cf00dc0208f0c821700dc02183e70216185c78e490d8a7e14ac22c8d6c8c2f12dc357810900ca00dc01182fd0bde185c4879249102a089444f890d09361b6413e876d0cea18f431d8f3f0a563ce2487c617007a00dc0208f0e906b18f433a46178bde0bf425b8065007a00dc0208023001e09f430b883525ee4922453c63d0ce120d63578065006e089448686d90eda19d431e8f408c2f084441a827d050e0bf42f78223096e1abc1ef824f114e492440a8225121a1b6436b876d0c2e19d431788da914f3c0c79b8861853650aa41ac5ef05fa12dc357810910692176569850d1add0f9e01b80430046003c006810b07ce3c8c79285e70331211e36986550c450f9e1f3828b1f150f9e2f782fd096e1abc084828b07ce3e241ff8835906e20fc41e889f044a23dc24d924924ba1b621ffc2fd119609f41278f431e660a6c13a85d725050f9e17e84b70d5e04240ce9249102a227c24d85290a5609f47b98f4307cb1914228410b806e3dfa032c03d006e010c02085f70be60f9c1f2806507fe042c25b8ff282170ffc25b90b307fe12dc14591da811b0f7c085808d0fe118ce29386330fd21f2a3b7c58d03121652327c58d0b2a192e0c485468c67149c383851e883f1f8c2934065883e01941ffcf97207a0a2c80440a985ce406a032c5d10bc6173c0118011001e00347c7806501523c9477481998ffe3c62054c6af02120f7c10882fd01523bfc0cc849909361314294841708a23bcc77a86030c6214ac2e68efb11ee205c36c92490eda065c2c9419985fa084445387f9113e210448388cb0db21b5c30b86510b9902a61458f7c80cb1abc08485d30bc6173c42e806501520bf412d8223106e20fc41e889f044a23dc24c849b1266492436c86d7098a14a40cb819d0eda1c5c29185930516479a054c6af021217442f185cf07be41ac10a82e903320894452924920e210840248d4101521fea15ec603084201241ff4199921a1abca6b86d70e2e066440a889f1f3d066648686af0dae1c6438e871721621b643b794d70ffe04241ef9249026e06640b0890f0ff241ac42d821505760af431986170c4217343278d408c670e04423864b0c0a011c11b85cd052618cc13c905c8c970cac4308869050a0e22032c5e30b9e0194325825d04aa20d484190c920ad20d612a825d0bc61ffc84c85cf048e41323ffc2fb24aa066c48682252491192e2e785e300ca1abc08485d30ba20f7c7d882d505f60bd416787ff110e229c477849909361314294841708a2421c301842100920ffc31389cd1a8210cc41a864b214d1ffe19087ff1f424266826832d20e941c624c84c5082e42527d8c5cf0bc6019435781091f62241c486889f044a126492484c503362fec20b8421210d3ec62e785e300ca1abc2e894d70dae1c5c7cf88a7103649240cd90889f3f1abc084890f8932126c2628529082e114429190bb214a426422d84211a81019608483df04220bf412d806490bb)))) (q (q (ReplayFast.packedGroup 6 0x3ae2734c2fb1cd139562ec90709c9b4b343544e4b88e21aa2724c5a70b4a394498d8ea69c8f096c2f482f1296e0014a434ddf94de29ac2748a68806b00d411449d7821212c4a6e4855896e1b5a3fec30f293908b601880ff010504de2fe86050c0604dc1168ddf2a7e1ff46e589d710aa392c72348558bfa1814301822d1bbe54fc3fe8855294a392242ad53f10a91ff63028603045a377c09b82d50bfa39343fe89d726aa52742e98eaf05ea0ba472495451c8d1ff617282f11c8e1ff4724422d826e0b54116825b298d08b609b82d50c0618142fe822d1c8e3954726929d001a39e417482e51d5e526c4eb4e798c0a180c72a8e4d045a391c09b8dcb13ae0b7c73c4e558c0a180c1168e47026e0b542d285a7263608ac4eb8e4b85be3a426fdc5f72a1d08b672a8ead09ce180c30287b50f8608b4724874702d61c8c578422d9caa139c30186050f6a1f0c76b8167045a3abc39f871b14e508b672a8ed70c0a180c0b3813705aa1aec72582f713ae08b409181df03ce37ec0dd819b148d392e3028603026e0b542fe85a50b4e392caa2ce4d065a0b3c00b90c89daf180c302808d1c4237ec08980391dae04da723c5a50b4e391a72ac6030c0a3952a63c22b13ad529609b86031b96275c1758e90826f180c30281371cab531c72a5071845616842d285a3094a005c1238ea986ea1482734c19f0eee551a729c30f045537ae12d822290b75294111413790b6180c30281371d5e1c6c27387c30f6a1cfc7568af090b71f0c27387b5026e1cfc756954490ab39343fec051219104de3018605026e46a472941379d5a16842d287fd026e327427a8c98826f1ff42fb8ead10aa04dc11389d6826f18143018ddf084617dc75684e70b8217f4014825b044620fc112880700ea37ac00281371c420104a8748559d52180c30285c90bfa54e472692cf00a24324190822b1cd2275c08682bb10b6089409b808d1c4237ec99792f5017e051209bc02f026d1ff67568ea90c0618142e085c90bfa0c3c188830513ae1ff401781092aae04dc40a881710aa20f4111825b1bbe54e47268e6920e24b3aaabc1671bbe54e401b8e4d1d220144143807f01fe37eaaa5c7c70f6a1aa247ac8f50cb954a60dc81449d5b180c30295291d5a3abaa94c6030c0a12bc25e95291ca53ab630186052352394c25884ad011a3ab4a6a8dfa9d53180c30294c71caa3aa40468dfb2a96394caab84ad095e3ab4a6a8eaeaaaf18143018e491d52372c4eb8259298e395439187c30f6a1d1c610554b9d5254a68f88e209c8f39a498d8e469d53531c30186051caa39240b487c30f6a1d1c39185a1160e169457d84e915e1394e2d285a71ca64c6c7544deb8b4a169c208929d0836011403a4ddf8b4a169c6f5931b1bbd531e2d085a50a3e180c2138ea6a79b1ed42d085a50f864e963a085209cf316942d38e4ba636392a724c5a50b4e39e498d8e489bf716942d38dfaa51b0c0c990525fa432200290bc24f04b6377a4ebc5a50b4e275a772c09704e93b8e39d92dc9dc33b8416c82eb1ccd3b8673b82df1cc93a8640488869d1f3884046953b1c1539c6028803124bd398e2f9803d298d397615480c69c3b00f41f74df78b46169c234928c9b97388401fc03f19be06e42d085a30b1e00fc2398cdf811a382a01fc7bd0f6a37dc71093cd1c4237dc66f803f242e372c7728ee30ef23a8a6e5cdcb0ee61ddc7504dcb9dc21dd474f4cdf9c4200fc6fb808d1d8e1ed43e19217061a1d046e58e0f1dc23b8c744871d19be49cc2e888c11cc60a0c74f4cdf9d1207ac3e183451cae337c1918e7102260c1c9d294369b971ed43e1803f242e0c343a08ec70b42372c8f88e811cba38746e8854b1b7139767638ed10e3a12cc6dc4dcb861a00fc90b85a31b9634cc8f88e1d1cba3a3c2598dac9cbb168c1b68c329c5305c441083d49bef02346ea93311bed389e08686b32a5102362d185a7011a517472e8e270c76114c007954b259a38a2aa6c01b001e050aaa5c2811d313b762ae86498ad2369a311c6490c4520b641687ac9cbb023413e828728ba397276bc2d5028d37c671e8df10bf6529a746c605008e095411b4e3586261e52046c08d1c4f38848f88ec70f7a1ed40f387c31c4e3b5c75082871c8600fc90b830d1dca3a343a082ef0e3a0344183839325ba4bb476e84af2a89389e1468e98811b3884a9b808c9c3b3b6438e8e829c2f18f413b4dd5807e4b324ebc6050c06389c98d8e349103081c3f083d924ea4c1a046c08d1c411ff62d285a70c0a180c70b931b1c39185e6d58db10aa22e42046d1f11d72552c761808d09663b422cbc5a10b4a147a046d54b1d863acc295954d2aae139c0538ec70f7a07bc3da85a10b4a077c2cb87c30b46169c6d586171b4e36746c589d70e8211e41a485f30a3e2baca53841b084e08040a8810502e228c440f80d311a23b447538dd51bde1ff42d983f9004a019c04687711101555e8f887b50f86168c39f95571d7214ac2568daaaaaf168c76f8ed30966555aaa6cec32a963acc8f88e050b4216942d1954d1dbe3b642569558aa9b3b1c38d8ed309665532ab1d5630e3a1c6c74355639dbe1c8c7475561a3e23ae2aafc0d3040a4edc07b4e558b4a169c72a931b1d555576019955b80a20212aacc52b1b4e13cc6ce4eaf8b4a169c72c931b1d5d555e2958daaaaab) (ReplayFast.packedGroup 6 0xd12a21cf7d23ae10848d7482d8a1651da0d5c1d909c506a60d481c7035507262cc882d288505de3dd87b32a3505ce0bb81c902e556860e781a4ab3f562402e869524054ece3ed93b2ab3b0dc455e559b80b2091aaccca7117e20d545e7559789ee140c57453b383fe4ecaacac47307d5564e9328346ab2329c460f85011869563e6b886571ae94bf63ec92fc9a8f195c32c8d46ab1b15fc3c95583ab062c2c6da85011b99562e55f8d370a02349aac4c05d250555e602c9578ab0f195c32c8c12a47f1bf491f937a9087181474688430c4d56161ea952b0e59560eac18b0509fe2bbaac1c50d0a0e36ba269c05b09a6105aa27d451289d560613a957f801e0054042557d80a2013c1a3557b8fb2080428685b2aaf30ccc1235573840e55caabbc3f5099555d608982ce90fb4c1c93a887caae71f849f2887caae34b1c039556f8036030a97ec50925fa16caab6c6fd0e5955ae18181baaad3245447e55678d9a0d8c8a95565812e031aaacc117059d555e1ca9445031e032a92fd25f00e5554e10481baaa97303c32d8c3caa8f2fd41d48bd4aa8b0a4c746553f80a61052a9ecbf5077e2c5aa8ec01504e9543e0988934a9ef174c2e7832d2192005c1694e518faa3942713c3df1c4d538625b9546a8231c2ca0854878bce5382707c54b1c1d39a625a8e68a4ab0bec92a47ff8bd61ffaa39c2f1290d51863e89460a88707eca39537b83fa510a8f9c4f323e524de17489369dab07ec76a4dc3a602370a6f5c5e91bd537c625a8df08e930f243a44dbfa6f636fa94cc5512531514628694508d07036434153b583024ed29a1c557268520960fe88248a5b155c29654f387664d92a77c56d2aa53e8612a8fa0a9271c2ca49547d875651f29b0c20b26c14e160fc9384a7bb07ec9ee487d8fc221f201fc123007d537607092c2a41b168c90654c7830e0e5aa5bc01325fd529601e8469269522ae25b88aaa82b14d422854118bbe19dc010840b09c54c9e2a59326a417082490553f7806617dc21483eea7b71c4c9fb53cd8d760c1437743298dfa0ca29c1c57d25414d560c48542a5c7082c2dd4f2785e20bd4793529d80b6104a922c5810951480e3048414a14f015c0f84d61a14e35846d985051611429e8538d550a022b3a853c4fd0a162bca838c14703793d6610480dd03e1246e083891a815302a417282fd227d02a6054903e9d17393c127824b1d153b6e9f882d09db307fc0b84ed7843218449424ed58aa216ba4f8c1f9040607fc4f84eb5840e07fc5834eaf9d5e3ad463a812b15693ad6098812d14fd3abe5258b2f025e2d626e1d203160e480c2778dc29d3f1a342f04e918af210fc9c185bd03ae076c2a287bb109131f60fd87e118f924c63f089309d13195c3e8869e9d071aec3744e79812e09da72cc7e30e7d395e2d193da9cab1d7c15f839303c20cfa728c5590ea25014a24892b038e5052723c209017e4a52707c4e9124a505c2d64df783f606926fac4a50ba653ba553c5fb25c522ae01782fd2a8d123e216848e824b22ac75f91a91d722a9c7238e49115637d42638df70f6a16842d287c31c42049470784711b3e552c6d087dd183218746d18747069224c468f4e0f9c4204945538df50b4a077c0f38e0f037a2e240cd8e9e9bef429c7614df59c922a9c6fb84ad098e15242d281df03ce37d45c481bd1c8f048c66f4df5895a131c2d085a51bea15446cf4df7a3523ae2553d1a9154e3924a6a8df71d86391c75c852b1d65391e75c8df58b4a168c26384ad1b3937c6084951c968330642798c1c954f22ac75f491b805e491411148ab9156392448d8421154e049471d8e471dc63a02553ce8f1d9a22ac71d82891d31246ea548dee915722ac6e581252952394c5348def1b96059474048ab9156372c09292971b961ef40f585a10b4a077c0f387c3295208ac729830906860e4c29086e31d5e06fc48d825d1bd237d4553819f06b22d0248dc5a10b4639dc744819f12273d645c648ab915638ec728825b1ce237ba455ce3b04b652a46f482871bad200e45689128983176c33743ff87fe38ac17b8e6687ff0b941708e32833314ac0cc83fe891f16942d192d7094a174c00883ee886b5354a9e41278bf200d2092c1250ba64b5c2fb8eb9096e3b42092c125294e3afc25e84b11d7246a476841259c9237c472a924b1bde048c7c894111c760124210854907b604dc10885e904b60494a7b89391002202440187f311de20e415e84010c4e37ac27686fb0fae0bf417b82f1024e1ca43f8891b1156130424788db086a3a4a092c25b0bd2084409b8167025e0494111883710721fc43fb86290e2e4b7475a808f1c19395672a8e791d8539568d48ec3097e3b426f8ce4907e6010c1f7842f1c9239548d48e9100860fbc20d821f024616842d281df03ce394c290822b0dc63abc0df8e571be23a2412e8df49be316842d184b514a637c40b28e829caf16842d285210e2e04dc31488ed100e396425a8e569d5f16840ef81e70b4653540dd85909caf3a2472b8df49cb337c47418e57804e53ca72ace591da212dc25e8eaf1daa395c76d92d71caa4f32757c04302461ef43da85a103be079c2d1924b11d206ec756c7950b2139663da85a10b4a1f0c25f84bb096a396476f8ed925ae176483893a49d2317942f38ed100863a4476188e91d993a468d48e79896a)) (q (ReplayFast.packedGroup 6 0x11c4ef539584fe4e52b5ac0472d695ae62f685e521710a961529630ad6f1ecc3e0968aad6b17b44ef5263a016059483e49df8052498c11149d393be276c27989d2ad63448c13d919aacc30c143ca46c58d8a5982b3fc5ed044538d63dd87b31c6959d6b588b5c9e6b3cd413f8f16a1c7012402390e29ab31eec3d9879502ee59d2275c4eb1ab158d6b3f9634ad671eec3d98798a69f1f749a756b1874e339ab52c5511ad95a6e0be8e5eac8745cc145908095af2b5c6c0561f8fba5a929e0c7dd04024f02ac5d58b2c3e5a6ab1ad6432c692b5e56b85071add3f867f0911104fa4242b57cb730a022932b56cff1231e0a0488f552b8fb654ac1ec4ce1874e3382b51cd271a625a8c696848d23895aaea2b84a4ad530ecc1cd8b4cad4f004c00e80caad4b19649e05641ab6e186c9a755978c361a826acd5972c82354c2778d5892a307fc4a856a39a2e196469d4df782fe15446fb544f92d215444f24503a89e357c5658aed0a062c1ab50c7df07b15a6eb4d8abaa7670dbc1cd93b2a67756cc99d869cad3f07fc0b753e5a7ca08fab4ec11302855a6e27f8ab4ad331f749e0527583c202924f5c2070fc216cc93a942893c3177c25189eb13c2276c4b389e309da155c24691dcad2f0ecc1cd8b4aad2b11dc08256938fbe1a6a80fc167203d5a463d987c12d1f1b8c3a0568d9b4613d4578568b8dc61d0ab44c7df0d36329c9b1568784ce43eab32c013003e0874b325301a56a4c04b14d62915d95a1605b80bd241d580e96c960325815a0e0ec81e902095a063ef869eacff590c0ff81f914a959f6b3e839f076e2d2ab3ecd05073a2e7ab3dc55927694e6e9cd8780acf307fc0fc8a56acef0b4c18e56758dbe4ae2b36c4e72cd91fd63fb87f4ac7f1f243e3863f04f258fc04d81f0a76b1f541cf93b526e25242a95d52b0e554bbe2b792ee9c5313ec71456738caa5242b38d61d27ad4bc697885e0acdf1b7c18e43a387460e945b156598fb65962b36c72f09e159ae17b903eacd3458438d9164accf45748e7871d239544a680f912905ca41d2b32c1430629598e10385b2acc3047c254565f8af61e4ab12c2bf2c4a0e4a0d5c1ab247559760eb85bc9abf513c6af850f0a0e353ab2dc4f122b959663e78d38aad7061cab58392ac7f027cb1f56578fb60f52b2acb5d19ce0eac69c5653a27e0b7c8595651a11244c41739190ac9f182420c564d8d760b3ab25c0e1090559263ec87db1a69591e2a88d30ab0b1f6cac2564581ba017a124c059049146ae7bb91ab0842472ab21c20703f6080452556418a0e13ec6a55597958a2b1c2768acc89d713ac27c850f0a0a368a275d59715e213ac57d563f8c7e09e2b1ec5510ac63532b1dc609082158e606e815900bd44be170912e9a7b34f45af83ab19d140468a9901f05d244a2278c4f1202158de1cc83af07622d42b1acabb03ea2d72714c1511c51559e1d8956684931f243dd87c70f660922b19c095012607c2b18c63f04e958be2b38c06ac5b027c0f84249a5aa0922b15c1ad019558a62798ae8ac4f0afc960962583c20d0aa28c00d002a032a6afd4511b6214146af56238d0a09cc13a809f058d588601c80cb0036050ab0fc50d0a0e348a2c4c5892919586e1b7961aac3b4814a48561b8a0e5822b0cc0150829573628085632b99585e2a8817f105d55a6ab4872aac2b18fc13955a1876604b42b695a096671964643812d1665324632b86591921584e0968bb4ac2308741a3560f8d1e1a4c3e095e1257208641a3560d822652f2b05c12b075e56860fa95a107a948f60ff87db0f761ecc91e86c70f29582609681ff076e15bc48895a190ea21e440f882b2b4148f60a786fd2479581e1b080d0ac0b0d0c1a081592505580e0c78274abf757ec1a342c78f760e4c10e82c725fd58063348792abff14649ed4e27842a389aafec51d28f157ee0f08396abf318dc33755f7830e57d615f8392abe7086410e8340abe318fc77255a1ab4205c2af7c7bb0f661e529b9d47d075605f49b955ed8c6e19c274fc6911d3d57ae2c38828abd31f243e392270285579e1b08e28a37f10cc8df4e2983fe38a2af2c30f0f2955b630d956c9c5304ac1d78e28abc700e40a155e1843a1b142f055df8362032aaeec2c3068555b61ab956ca0db0ba4836532b8a020804096932b25f51cbe33b84e28e571cbc3d0872a8b571f4c2d555db8afe15122d5c5650b551b3e36786cd1845570e27195c309b9361e04d82749137361c3678c908d074ed444d8682abb304bc58e539ba7360692aebc6d101a1575636686cb1769574e09681a8aba3160c9bf523da47a1ca2ae7c01b002e03b2ae6d32b0b59572e15f92529f1305741a34c97992e3e22ae4c15309912ce6ae595c91671572e095812d193d57260978b8eab8f08040fe8a18815302a4859900905d241aa750cea100e5358eae38d630a0a36d2ae3c50f0a0e354243ec569076e21f28adc48d22b5571628b93daab87055c25455c1857e4b0249ac1cf126956fe15f92c12b7b07841a34329829e0ca2addc5450a7e063425355b98df6132aadbc7dd0b6556d62a98d2eab671f742d555b1a54a1b62ad7c57b0a89521648893c9280901bea42806eab5b180c9f455ab89ea3682ab8c0492ae25432ad4d22702bd569e1c581f0ab4b046c0f852418dfa053c92055a38326062c254551b82ba) (q (ReplayFast.packedGroup 6 0x253495982c71f5601f40bb83e120021a2cb1196d082ef05dc1f85221ade648849ca8d16a4430db41b88ab0a1a74584869824f20f13f4e9cc8fd29f571a941638ff30c6e2784b4887c12dee1b9c36f87910ce24eec7d596c301fe03f408182ad24425a34b148429257208744e9831509c647f4a5b56d983125222b46c7c1122e57cc1a082c3257158a683e8fcf04fa43faaf2d0eb049642ba86bd0d722de093c83f539586d62b6a95ac011002e02126e1cdc3256a5a346d852b5a56a58a24f0d6d913c21a2c9ca95e52da60b1ab7ad3991fc15b6635289e0a6975c3c7f8827d216111b6236934aadaf0984425887493c30b1c4f095e501fe400691096d09dff431477f9000ada703fcb68d3992d595b3e1278feead8f004c00c8084ad8b014c9015697a156439c12791caabdf42ac7f5827d223127861638ff313c157a60ff95aaa89f100c9ed4cc3998636ba4f0d6f513c128ee8478fdf04fa443a4f0d6c32bd21ecca3c86370c8e1eec33c87c10f2e1b9c36f86e30ce20df4b8695bf03c207640f4815d291228ecb1a8543055a4ae4b6789e113a6513caf791e4acc3348c5ac85511a41513eb4c944eabdf43bc12790b6abd31ecc7d595e90f2220a4b6c55e9858e1eec3d995b30f2d48f686c923d211156ce01b88e8ab3f442413e8fd8a96f00ccaf4523d849e46328f7c17510420f4287bc55b0ace369a87ac27d22113eae21682c69c6b3e74140904a9ab309ec1438fbe8167067409c8007016526368f790c3049e43d24a6c0ff058f2534b6b8d592d0643dca4587c12d8e1a943458687058e26341a289171c6a085cb694e359e5a45745e2d6c92d8926363e096c72b3e182c9ed96272c0a13c4b0a966112e73eacb4b42c79ab21a943dd87b30f323564b6b894d25661a1c345842f2b1228e487b948b0f825b1c35282c70b1605dc9919552858f3cb40bb96d3058e5b3a4a6cd592dae1a943e087c90f8e28e4b4184e70d161a1c87b9691178a554c7ac95ef024638d418596e92da23cb4b02898d129a25e44b9891724792f166ac96d721ee1a9451c9683178a4eec0bb96d324b3004c1f84bc58f761a94273868b0f66496430581770f2a0b1c36f94b7178a08a479652598f821a94aee834502ee4962583c36d160d43de6ac86a50f761eccad990f706f956ceb6b8d590d4a5a0cad982192da55c3e9cc911eab670dd4b884bc5978a5b4aaa7c20d252943ce0969028a0ab1f74aa795b29e633cc482a825b049a43cab86d70f06f9182e3058242ab575c34b504cc399862bbc57cc4e915f1330e28095aa957b330c1ac8abc99b3053c0a88cd8a67b1f7499e869e98032f8c600836f14c55beeb7d96a0ad7b0afc96c510789de3092881cdc314d230842868c1c9ab3441c6ac92212dae4e64b5e922122055c4e9738c36ad7b5c4c37187bb0f66441c3ca5399ad7a09fc9cc56bdad7a3e9a4efc5e9084201244ef5713adae5b0cb4191072e231eec3d987c106fa1e54b87c305068d2f1e5328be506aa2f1ab78cc1117ca0d5c5e34d59842e3562b30c7bb0f660c243ca5221853e0ab2881d6d7220e5b0c8818fd39fa6420a881c7c12dae5a449104fd39fa609f488155e58f761eccaf253958f761ecc9ca55cd83f604b4ae653958c7e5854b3096029ddb5bc47764faba72a417c1428faaade30a141458f14ad2f448c7fe827d217543de37187949e673ccc87b90c5049a3e2a799d6971e4a093c799569784b65bc2b3ad6972ce95c366539692ae170a1c7f5570981be0412b83cbef07662c8a910d68324415c16b7d9362ae0730ec5f8836f14e15c06b488526adff01b40ba56fd8c42187c6da56fb994e5a028f1c4b10976478a821c4bd097212bc8214fb3850e09ec7d94f319e623c841278f8694771f243e38a3aa20f18dcb6b8a392dee1b9c36f86e30f2219c4a4493bb2df53ee67d7824d1f713f5e883827d1fad5beeb6b96c314725a0c3dd87c1055a0a7c95c8395042e0874b6783472df30df4796525f808e497ab7bc7bb0f665bd43cb4eeb9dd63ba41408f14adeb11c477ec5f32bd93bae775827d1e513bae775824f1df942fe7d782551f39415685f825520a95baeb75837cade72994608836f17c95bc682b825521895bbe18f969d062d5bb618f96eb865a0c72b74c60b25055b9e30582a325055b9630296e3849e4fa2b5dc24d2d755b862728520a4430d1448b4f4180224882794cf41049e3ca236cc6af0db13caeb708f611e32093c79556e1adc2423c12a904cadc3093412d90dead6b0934b5a552b8c3a54aab6fc14306395b76281915cadb73d3c83e824d21a9355e6ab84ef15955b5ea6996d6adb31b8c29356d78f761eccb6ac79529aa1e626accd5905595b4637396d0a4b31f243dd87c70f824962b69c7bb0f661e540bb96d18dbe4bfab4dc39d2d355b3e4c18989131a13fc5e2c983131225e44a98bc512e95b367bb90ab049a439a796d6cd2d9e3cb478e56cf84a2095c82856cda1a641e41268f4cad97458486982551e993cb61258f2cad935b24284850b14e55b26537850f186d5b1e3718e58ad8b30045fd84ff17fd5b0e15182ac9b0b188430f8d84a7c35b049f050cda19a095412d904aa19b418c12690ccad835b0412a825b20a15b06857824d21d5274e6e189d29ddb3bb413f8ee8ad7f0a2cb5ec28520b93bfe13e912687cf3bfc1f38f24ad77) (ReplayFast.packedGroup 6 0x5e7e357849aa99b17cca66579d841616fabcdc555124922be45f88aeaf330f3434987caa50f07ec9435793af2a17dc2dd85b903ae1faca689792af2f15f497157958fce15ec2dc57938a861ebc2dc418d83220632bc7d78f0d515e463f2875d0f315e3e3f487e50dd15e3692986c5248d595e10685ba8eff1dfc9e49656af17109c348466d8be219b2bc4c6b70d724d5257bcb97025a2bdabc3c1930ed20e4abc2c5f10d515e0e0ec81ba8d2317dc1f4440d8d2210342435781835e050abb4c5f12ed14a263d987b125115dbebb783f0831b063401053cb84124a5291fc35d247d0f569e583d4aeff120424187c103d21392b2ec1e30a8d4ce624084830f764ce29d6c1932759524e3f3857b2cba524abbec7610eca1782bbdc68910915de63ae8796ac031f94b00577781c2121abbac04107dd5dceb4184e4aee30a6c65f576f806e10babb6c7eb0b715dae31c863b0a7d4e6e096939aaed318ec2f046358d4a1f2a048c59f0b36024431a843caecf167c2cd859d0b3236ec2018d94aecb19ccbb1c7e728f15d863f385b8aebf1a24baec7e90d515d6e3f487070e7d5d060299740aeb3005c0a15757885a021aafec037085257f2baac0ef2ea71a5c15a4d5b8b3616642c085871ab5541612c9504aea3003c03f574f8132031aba6c2fd1bd55d2e01c951502855d2600d84a8ae7f167c2cd973eae8f065ca9044958b3616743578494ae8b4ad40a1422d80a608b2ba1c017094d5cee2ce859902ce12c4289973b113e22da049c0930132212221bc59f0b3618c421b5741885202121fdc59f0b3a0feab9fc08f08715cf60ce8572ae77166c2ce8109092d5ce621c887f11895cde23a80c8a5e30f8497857358fda16e21fec04907f95cce02085f30d67119c1f842bb8d660aeab98c6310875507eadb941f09954bae34492eb28555cbeb0a94e510915cb61e587090f9548fe287923e87cb028c1f2572380ba5c8ab95c7070e815ca63f686890b7a076c2435727802600740635725941e01a452d4a1f9502019c50f57238c2210524fac06d00d627d2b90d3f10599575e36595d68d7b1b0435e87ca8e171c2c3e586c109c948166ba8c870d9a35ca561d205071128ae5618a2b00ce2fdab8fc6b70d6a1f2a0fbc1f7077e02ac0d3571d8ebe0e5ab8dc2032e330ed43794e87827a04fc98b429981b20a62742ce871d0a07c29f2c7e127c951de43c88d528ed4f9610393e4ae2f1c1438185e0a8130f640e98875103e50229bdc20306aa31b49bd57158f521df2b88c63d1cf15c3e3f4931d0e061b6c3a0547f840651fab86c6fb09f61cb2b80c7072513100c94481e9090d56e6101806728ff51fc07b472982a21bec3ed83d910ea207c45889151db251c425b8728a83b054427d95b8a81307f4a04482190425a823d0c7a107b14b163ae87590f72146c72c86e12b86102494251f98fba51da73ec7e30f253936201943c8d431eac350446f86de08fa03cc7e50d121e9c0708e4d29ba01e4029846f0d1221243f286a90cbe47e496295529c9b03fc03cc46f01c21a2442494dd0b4e1f9410481051c8e02ec03c8e4d0b4e1a2473e8dfd814e37f203cc7c50c1a50748fc927903e201e4906541d8fca18ec354446f8d121f9423786a89cfb1f9449087cb0eba49e2237d4dd080a100ca0e868901c221242d387e5041219a432f866508de139cb8085e1250a5c343e583cb09420df448b8e7c89431b6c72c446f8fca1a2410486650cbe19a4a6e84050806507407088490b4e5c042f092852e1e041405a80bb08de0084250920cae1f0824215970d1d761f2ab86d1f90f8a1af438681f1241a057c00d8450ae031a24a6e866901c2212432f8403003a114490685df003e129ab7bc221052113663f286a880f3136402d841680ef1c1c271400180f2000403b56f38fd614742dc40c1827e03040e155ddabba2feab46c60d0f951b3e367968cade3174422956c388f25ade2f983eead2317ec1f7568d81a230843688c3eacdb186c5de559784320a9aab4c61b2ad2565a9efd3df068d59662c392e280af015c2095655874a0ec4672564984061bcaacbc7d72b2d547e2f8951f0cdd590635c84a2a40348041d6839b18cd48069008c74ac53186c39656238b9e175c33755fd80a6020aaeecc210c36307aa95c36d2a55564e02083eaa8671eec3d786a8a73b1f5cb20485182ba4f6c9238cbf2b250a5e1cd82670fbe19fc428829703960744a19485190a207b443488710712071c9b14903824a3b1a09dc7eb247504d63ef939d07a5000e09d800302691a66219867d0fa219542ac87510d32240c437889d0a6257460e8847c962b0e7c58a476f8ede554c2ca4a9b86d60d4c54d43ab962e2fd41d58bd497430e7c5d055afacfa59525adc5630a962d6aac4c61f0d3922ae2f788aaa4ab17ac92a47ff80561ffa8f9c54b23e5548e0dc9522aa371f64b2c54b78fae5922a49c75d2b5d4ffe38695dc86530d741944deb805237aa9cac7eb2bf9345e3ae95d0999b1c4ca8d4cbf8c2256224f0c15729250b1e1e693fe82ef278465f96b702ee0b1c3e0957f2d8e00dc042805100a62a7c48b8c8f277659b48ae4cbfa72a0b1c0bb93bb191d0d6eb788cbf06b6345a65fc35306da33321adc35b197d4e560bb89e12e014d3e9a795b6a00345a483e824f21a93eae3c8831e929b0dac1b68af082ef))))) (q (q (q (ReplayFast.packedGroup 6 0x5012c11c647279d37de0958df68fb31f6476a52ab840a4aaaae8c1511db151de1b2837101a14dde3e994772e3510ce44e886f086657449bb58218c3a5c32914c3b72f85441630e922888fb2354437847ca10b4214882827d1fa90f4e3ea83d2834b07e40bf81a4b03f50bca3e581d83ce1f2ac0dc28b1f9d5a2e1888146ac6f1c241a05491830e0e3a1b9c3c507820dca637d63718dd22a615f8341067e1ee445454178fc65a2a9cec7b90f291a0e2a6868288fb24043cf97d888bf154c219847d08bd4d0e10280f4a54f15a40fd87d309d24d0ca0b85aea17f0cd41234fb99f7242fa44ad2a71d11224632b94908f4719f4b4c447d9122225444c88d30f4611f28d0c2bf062d1426284939ca24b07840ec81bea183076c153479d8f3a4684886827f21191e76892879d2181449613d8289224960663448480b02f0afcbd84183830604f40df58158a365d6ac09d3bd2b2606f2c08c655267958de1db83a298df0e8cb1b8c6eb01f0dc41b68ac0b01b459485982eb2321602e1ba95ca8a771f2c29d8400b0131e3c3c587cab00f601c28785091511601e641850d150160163728744b0070afc1bf528782fa159c1d380b1250d60061cf9490afff15342b3855f17154e2e2b481fb27155ff62b2855f18455b1634496c48277083409d434f86c20d3c5e155078812541cbf157fb8c6e18e43e557f98ac2304a64bc36917591b463688501192d412635c86f0a03b412480582e72039325e2b08c96ab4f0cdcad34d0789fe341abfbc31106fd34f63f187469a0f29a42868c20974348bc4834b4d9a7a2e845a683b71a0d2e861ce8ba0afeb06e497157eb82ae1694a2b97eb2475047e7c4811f248d37062808dc0afe7055cbf157f18d7212a2bf7c7c10f661d1abf6c6db0dc21782bf5c7b109c15fa6383871306f55f9e3218392afcb18343838418afc71c1c27057e19d060c5224fc40902ae138424f85e0afbf4e5403f57dd8d12593a032c3eb00ca0fa2bbdc0e12ef55f6e27a85b2afb307ec2a885b0afaf3f6487ad0f521115f5632c856726795f4e2808c74a8ab56dc468888928a95f463f5851928f13e263898f88af6f100cbbb430f861e0c249294ef38c0a3bca450c0471141536e39986e8920f5edc98d48a184a2536a42bd2c70c51211e320853908a1188e051864504e9100635e84a88013131c30183db0e3612bc35788470012001420088850fe6215c47b88e711ba188c36948478d5e180c2f584c70e361264450889f0fee241c42357cf8bee1bc2a80d501107d58a629a84a88d9f0b5436744f78df613dcb1457cd873a4d92b97c27101ca5cbabe5c5d10bb61bc2a01c355280552ee20d83e8874752ecb1b83a3168505ce3f08172a77f11cc991481390f2227433e80d3277e034c43c8877102623fc07a9469014e191c23c53f58b4a4fd2be4d3f105a55f1e0588e5e870b09941c254c18d5e0424a6057c585424a0ab25d42707261d8c37848c38cb25a0207cc0e11186100cb4184692c9503ce07981cb01f11a863eb887510ee245447f86a10e5922a60f08392898716bc26188a9119d5f0e3ea817f0aba397abdfc70d068a0d1c161837eaf7b16c4a0b8530a8630e749b2817d28613ee612d8fb8ace71f44b3957b98b9e1764378551d848609042eb951cad470884844567b8b161e6ab16c271013658b2ad4c7090e8d567628585b2a5571f7495591f8a40b57545e0489ba40a575c44d545b8d8a517a9dac42d191d46fe181837ea36b1874130417382e631b60ff8c6c8577043415d45c5821a171415d51418c7611426e9c1ff0e5133f6ad481f0846b17742ea867484174b8c105979724761ec401b82350b0e33f26e3c6c529420c5a6c2c6571e0534ee27081f1022a5202680cd851822186c6074cfd991e0fc421485d32b8508d6971858729164d14339823496170db4ace469996160dac69d4235846a10a4bdc4235af7200dc105923b0f6e1ecc3d787b10f9a4b8c2c3948b2f2e04ec9a285a12eee01ec2a4976f256617dc2e885d30baa501c22584a301fe1a64156829301be07c4570922122ba0dfc1be8333065e0b541908cfd1ffa477c8f590bb21e24504086802d049e08d267ecfeb051642aa570d1cd236a116c7f5469981fa5ef46e981f11a020d241bf837d2bee33f434c8ae109da141c57e4ae19b4a13ec579469995c21a6427d8dc715691a666d08c191b3a1a646c44dc7954a2bacb3d8ade95c313b428386cb15ea46fc5704cfdaf7a374cb5193b519fa371c1cf949127920f4a6e3cdc709de2c3a680c2ad2f7a374c8b1945b122e5a8c90780a504ca0a6c1358341056e4ed467e8d01187e58761b58b0e9a033404b0e4cfd99fa13bc555561d873e58741c253b59b1e36e46d593b519ed374e6e997bf2f83196432d8db69ba7196432d8dd2af7f13b4283865b15f95ef6bde97bf1af213bc56d57bf89da141c56a57bd95a635ac27d8d72af770a9c15657b9a5c6161c64755978436565abdbd24724111a6630e8698af6b4f6c65f8cccaf670f343f6868b0f9556961e581552b4a5ec63848342af5f0b0419f57ada80e06ea1f6c0430bf60fb2bd5c6050c4d5ea60ff820314015e9e28687d928ed5e965b98d750ad235babd1cff302095a460219690aea30054ba854b3898e52ca42dc5ef10b61b62b8ac7d50cae5c5409a4c978fa6325abd0c109096e) (ReplayFast.packedGroup 6 0xad23d3c7a701a6262c3f0821704360e6c9e193a1278e029c4be96d10cd2263c2b089828b6325bc07b85b08f4f24944bf45b1b0d225d2229c21704360a04143905c826b03dc4f3898881ef279c4b78925043a086410d81350d160a9c0f181e9128a03dc4e789c70406114c4088877133e27b4b8e89b507360f441a48353067e269a229c21704325b0493d40f7928a25bc09a84530432086c34582a7019e1f84abb82a901ee61a410b821b2da2029c9d0839b129d114e4b7813504320aa410d868b054e033c4a280f7040a249410b89bd2da2029ca06881111a6086c15482172da25c9c34586a90f4e1f3422989ca81ef081410b82192d82266c07b83491022610c46989470cd2272c3e9845388a616c24a3c217043226ecb9380af1f6e5b3c7d349458432086c4b781350d160a9c0f182a913ce08744a3894113822524b8e893f07364f0c26c86691286157c4a249c1855225041da93c30ac225124cfc7d52e3503c69ae80f08f4f1f943d34135826a085c10c986327c203fcadc499b9336085c10c90d3042e0864af2499b842e0864869825304b241424cbd06b20f20b6c8044135826a618a229c56113810bfe33e96fa826b17542ee8453026a19bc17f44e393921f844f789b70baa17743378217043625a4b7a856930bd0bfe4b784e305fe085c10c821b2732217e07f8f2a85ff0bfc271d8730b025b6217fc2170432086c84890e1049a3d8c07f8fe0826b114c4b780df2b2e1eec3d9821702ee15fc3cc864709c661cc3cb86c7026a5a8c4cd413592de61cc06f95970f82279c10e821905fe04d41a4835f06a60d044cb413592de61cc06f95970cf204d217fc21713d225a44cf942904420d7c43a8873211a217c42682ff033a5bda271c57f12de037cacb817709c52676b498ca725ed138e05f820903123612229c96f01be565c3dd867913ce085c2ea85dd0436276c4ee80bf0412279422989ab139227144e387dd0d3e5b4447c866f10ce05dc2c5899b07424ff46c293df1345114e4b780df2b2e1eec4ed89dd13ca02fc1048105003a1774492845313ce1754009899d0a9211e433781771b0a07849ef83ef0f82085c10c842d0852138c1bb97ef13a60d448004d85803e004c83849e5843a086ca63499d92de037cacb867913b6279463e896f01be565c33c89db13ca36144f389e3136a1d5c4ce89ed12a24f3a4cec9e712de037cacb867902ee26741af81349b0b279c4b7986918fa0e6c4da4c7d840e4cf24f2c96f13ca61a4c3549e593ce4f0c4f449dd92de037cacb867913ce61cc63e8d851c9607e492c89e913ca50a4781887913de20ac0bb899f2562277292cc96f01be565c33c939e9c97279c9e189669b0b279c4ec4c7d93ce27244ad89c5138e15440fd933c93b7279c10b82191b0a029c07f80bf18fa3cc44ecc9d913c6276c4b349d993b225942a5896093b315442b189d898fb25bcc3980df2b2e279c2a4859102ee392c92c89e912d227940bf8c7ca4b3279c3ef93c313c661d44b34e4b93ce27244ad89c5138e27044cd817f0fba543a6c2c21704364e624edc55713b5279e4b785d50bba496472598672776083406f866f2b2e1ecc414936b247615242bc98731b0a529c0829681014e279c4e486571395279e4f3896913de5f0c4f249e78fbe195c4b689e730eb05fc72f4d8592a6262c4bc898f130e07e46c2525d83fe0dac92e5873b0d261c6c37895b074e26aac37c39b076625629efc21d0432086c0f081e327bd61b64e583a9135561ae4e4839b136d61a610e821b071e0e440f187bb2b2d619e92c896f056a392e10c821b0d160a9c0ed87ed1c9616f2c32c019002601fac31c019042e0864009807f27c161863f585bcad03085c10c8f32ab73085c2ea85dd043619c4b6852598baa4962abbc36b2b71249607586952b2d22be45789249fbf19f4b40499381563f624c8c2192aee3ed41278fde92df0aac4c882170432264c84490d901fe25bc7ad55778432086c13e90cb21eb093c88749939322085c10d90f5132526561039704932726447ec496f849a25ba4c8c99307360ed44c895771329617e053969ab0bb087410b91a3a34642341739134b0b7159c9e158598fa2195c3be48918fa22242c1dc193307555de10e821b25b151f634782a68f3f1874c284785b05a1d1438483768f071e143cf8782a6e707d4a3e856910da4dcc46a81690e9d22661fa8899115a11fc3d5957685930b241cb5857947202eca035855899a3beac29c393071e190c7725851840e613e33e925cb09b1fa465e4803ae1a200ca0e556d8a1e55b2ae8c4f52ba1612e14d82aca60b1cc439b87ca96834c145a058498c0a17a41278628b08f1f043d9873eb08b1c143094083806e020ac21c7e128fd61062b48930b07f155c2b785631b9160f67ec918b033a40a2c1dc21d04361da41cb58398ad21e02c1bc5470a821d742ca5835a5124a6ac19cc1d163a2fa443e8c22a4bb1f7c92e5831947206ea410c1ff10423b62c17c24727c160b63f4873e9e6b3cd47a953098e024c22b47c7910ce93bb63f1968e87cf3bb41f3582b8caa415246ec209017e4af23a7c7d30b5d1d363a7874d11b960a624684c9039e4cdac13c0af281960963dc8796af8f05fc2ad83b32f8d2b0e0e38ac2ab0b1874ac24fb383fe5a8271acfb31c694c2624695c8a60f1f4c1da93072612)) (q (ReplayFast.packedGroup 6 0x145c4b0896b09ce1ca44b14295843a086c0d492d930e1052600f8013029108c60e481a904624eecb538327043a086c96c8531135a02c414a8217128914c607b8267074e2702193c5310392087410d81a925b203dc4bc8975127a61bc13393bb064d08c6298821d043606a496c80f7003a004c49f80c3046114c600e801301de14c4061823101ed14c629880ef042e007400980c301563e9410e821b03524b643c048538fce4f8a118c267046114c61d3821d043606a496c829489c707ec95143c78aa224020e4c1c901ee00740098267078e138c13e853101863f62298c21d043606a496c85310f0326444ba453181fe087410d81a925b2085c10c8f2b12e9138e1e3821721110f1e10e821b03524b6407b8267052b25641d989aa8393087410d81a925b207244d5986f043608740d492d9138225d20e4c295074e072407b829304360ab44e08979131250a49ab8871130e07b49dc897f26a20c9eb53897d01623ef214bc2e520250a5614a839b12b50a564e089528393007400980c30392256c118c1a901ee0a4c10b821b074e5bd47de80ab0162250c33482ae8393087410d81a925b261bc88441a981ee0a4c1558231035215240e4885f01ee0a54a46829704ce27744ac42978baa177433782310392252442f821b2222195c4db896913924f5ca179384852b08c40d481c910be03dc14b83c704ce0a5419343c792b215a44da429792b615a44e3429590be08c40d48295078e07244a48296878f08c44a4821704365a9c4a34327846207244a4885f0baa177410d866f2222195c27189e8852f03dc3ea895110e207b443393b926a226bc9ec895e846303dc10d8949046206a40e4885f052e26b42b589b0852f072442f81a90baa177419382970cdd0c9e07b81c910be06a44a48293042e086cb7a80bf05620a5ea0989b50ac226c20d4c1c910be03dc1498217043606a414b83272732196c4d680bf05550c9e4a48327046a463a193c1c9052e26ac0d4894910be462c2c38581136a26cc1038f02852f252407b821b0463099c88441a98392252442f80f7042e007410d80130352256c4ac826704624e6406180ff129e260c4a942318ea61f54c008ac3279d06a611881c91292217c07b821b035226ac133817d27b24434436886b10ce20ac429892303ee22444a089c9078e0c9a0d4c94910be03dc10b821b270a21c443981ed10ce21349ec829703524e6413f96a708e642320d4c0f710be4e1443881ed10e6213443393d9052e242c43c882b0392252410e8217003a004c3c186c70f0214c4061896f03523f1c4cc47819292217c3c186c70392085c846985d04fa06a44cc4531839225244cf847104690f1e4a482170436004c070977b266611b44a34297846207244a480f70baa177410d910d277226bc14b9111051e19bc11a935112dd0a5e0e4885f042e007410d80130cae4e644db80c308da5dea118c85f1292072411880f712b625944ac875104ce50e40c0829710da21ac433896910de214c4388531277224ec218977b12bd08c60e4894910be03dc10b821b046227144d987d504ce59c4b4d828b20b508c60e4894910be03dc3a8817f046226ac13393d910da21ac433882b10de214c49181f70a6222444a0843113925dec193d3b9137908c60bf894910be085c10d87d503f20c9c72f41c99292217c10e8217043660ec1c7899b030e072411889a512ae07e42ae97c3064f5afc781423192da087410d83910f5e0e3c0c3983b10be08c42a48829052b0f1c2b482948463087410d838f030e0c9c05380f70392217c3ea817907221d2c4a482170432397c3c089530462273a3c0d3cf03fe252a193c1c910be1f5410e821b071e075c1c887af0e96061cc1d8949042e4e6419393cf0f0207e4496895310f60d4c1e943278faa15242de895110e6242c193496d8392217c3ea821d04360e3c0eb83910f5e1d2c0c3983b1292085c00e8013018624ec9cc887312161e042a485bd064f0c9c1e3c9650a9e259a193c78130720a562ae89e28393086c4cd89a31292085c10c896d0392262c07b823112f1072610e821b071e061cb5380a712b6217cc1d89c50aba266c4d181d702f20e443d7874b129203dc1e3821908ee16f489a910d21ba271c19382950fa607224b6c94901ee085c10c897904622644826494990be087410d83b5077e61b4a48895a90bf087410d89cb10be0e6c1d989b9292225b242fc0f7042e086c4c7885f046226a44cd89b904ce269a42fc98f194e252410b821904364134865827d10be3ed2653d4e701ed24ee3ea9649270a24ea4f7c2172cc906a610e821703521e0c091946e93db0a4c15549e78a0222024a8c6f3285225424f2c0f705260ab24eec56f1361276e37d958493a707e49e749cfa19609fc82649c1842e086410d90cb134f43d482d499f81ee085c10c821b2dea4384848911101fe099c7b1824d12e9266e10e821904360e441c787b92b79262e865904d04fe43822d8c07f0b61260e10b82190436432c126905a92df2564055893e929f03dc10d83a904ce3cda4a3c2352de925164c88fa48f4f094482945b1842e0864795413584a6096482b40f7826a03dc4b785b1127a0aa406f959712f2262c33c87b30f76081cc34897507364f0cb8285490c8e195c3cc898e8b6316c407b89788b6316c44b780f7026a5d543d3492581de) (q (ReplayFast.packedGroup 6 0x8bc1a287b505ae1d0496e83490f8607ac117834505ae1ed4567874316ef16842d28dc285af0d249158ee11c560b5c7194acf9dbe0bcc71f419990fe227c0cc46d38eda1b4a176c2ed159e38641758e1a959f0bc417b8e7685db38bc70a82ed1c652b2e263860729d252b2564cac91596153c5674ad595aa0d941af8aae95ab298c1b08be28f8f07bc0f581df03ce1f1a0a0c0330281181e263860695875cc4003979e938337a40b38e9c8f8f3a146f981651c45169e56187c70b4e3b1c481825304aa27647298de48f8f2b0c76389030f8e093c2d3cad50b4e16842d189c08f8f2b0c3e387fd1c751f1e3e387b50b4216943e187471493370c75f49d9845e485c12a8ddc93832c7460e855118351f1e96e8ac30b2e109c481822f0f8e1f0c30989c1149216842d185a713b215243de87b52fda198c3cc4ad58f7a29243da85490f322b0c8d48eb9096a270423a8cde95871ed43de85490f2e29262d38ac31492535a561c5a10b4660fc561854b0aaa2e7a561c5a30b4260fc5cd856117312a362a585550aae2e7c3348b9c9493169c2d085a314923cfc5c64a498b42168c76e4a3f805e5b8a518c6ab0d5e1ac496b8e6c93d3003c00d81468b6319a4bae45a783ce15240ef81c1138227a45188dbf014e52242d185a70b6215842a584e91b2e27bc10280d3147e29242d94a3f8fc234ca2d8c1e70a9227044f48a311b7e3a64a448a3f0a9e28dc2d38d9101a6079c0ef81c1014e4a3c69485b11493234c4089342947f168c6d683b51a4128c674c89e9149228c43de85a1076a0ea4546852b0aaa28fc679945d28892a362d085a31a5d29262a481df03ce55840df4a3f8b423a4c1da8d22946316842d285a31b8a37242468db293df28c42b08a3e93d315240ef81e7138207043de87b508ea1e624e2c6fb0fae44124e0c9c10a92077c0f389c513d206fa4e2c9c50b42168c4f2c9dd13ca35ea4f6d29315aa14046b549e98a921ef43da95350f3127966c185551add27764ee85610a9635f24efc4f5278127766ba854f1ad927064e285a31382273e4e785632d49273e5bb854b16e5272e2ed85d30ce127164e293ef1d661164a698e0a9393011c0248e48938f0034a8b49c5a7de3b3422b8eb2938316842d189c1171a2de42a98b98938316842d194ef039235ba4ded8230d5126ee2b289309373153495149b78af620a24d9c36d0c3a267249ece8b127926c671a90cb1f6a09f4826492b9e1e29241cf8a4a925324ac4378929116260a24d7c7012b9118d63538634935b198433385e09357168c0bb86e30fc61d743c987cb134f198c3359716934b00c465049a38dca1b742f049a19342341c610850114e526865378c370a0e30724cfc1130616051a4cdc2f502ca53024cccf2305a526460559210931f15949e1498b8eba56324c4c6552df507de41381f692df16040c4896e930f384439f498380b6429a4bfc0ad24fd25f60c9876929062f441c949798aca4a8a4bac0ab274101e6afb82bf241e01e24b7c20925f125b69a2852092d719f432c970488df236443d846e92d303a4010496587664f0a4b1c0bb2aa525862a78bfc92bf1f5432d83b52909256e65f922f2e45256604b942d1cba229a4abc469250217448fa4955812a58aa4a9c7d10caa50124a8c1fb2fa9253e3e087b30e81252e05b81048c5b1594c08462b808252aa2e0c62d0b8218aa4a4c0272a611826304968c915f22bc984477ba7921e0a219c5590cfa19543e88751086624ac3bd401f803e004c0a34947887e08c24a2cf9d20ae0a148254943a19a3ca478a494183fe47ba49fd75b06f924f67278e4104a638b249dc7070a363bd2496c1e530392246290842e90db0ea4448479f86da1e7a1e9c3b507a511f62a8847c90d700ccb45485f8402567227bc7d709ed1e062f495048d07146cb8042958fb60a52164c18b059117761ba98168b631f84b3145898eba576a298c2072f5112862d097b288bf0554bd7445388ce5332193c70309410a5e14980f7262d02ce01580b2852b0dbc714426783ea4bba10bc3612c1507262b690f68353096c4ef4149897a478a03cc7b9068d006607b801904ce086c0e491088033087410d81a925b201e40e48019002616c44ba407993ca052403c80bf0392086c0d482170cd25bd203cc21d043606a496c8079136e26b40e485d50bba19c432c899e80f3087410d81a925b226b40e48149003a17742c48079136a113c4d58d17136615349e141c9852e1a5c07b82170baa177410d832704ce072433889a08393072414a8148864f07240a48327052b02fc14a4327852e1a5c10e821b03524b642ea85dd0ce226b432c8217043642c413d911e852f07240a4821d043606a496c801d0bba0a5405f934508a601e4193844f1a2e0a5c4d582071369114e07b82170baa177410d89b70ce2099c4d04327829206a49a281c9052a02fc053821d04364b6407b801d0bba01e42278d17052e26d44d789ad1366036422f89b0852f03dc1cd89bb138e26f434189c4852b085c10d8453151a3efa118c0e1109107264f680f6829308c414a832712b6052410b821903923cac4a94149846208744aa821b03524b644ac829502920a5c13380f6852f087410b821b21f20a5c82d4327852a08c410b821912a6619479541c993de08c40d481c906921f9c00c8013129602140ff939528f2) (ReplayFast.packedGroup 6 0x1a24424922f1b0d219604f81ee8e5718741b8872a8c83351c6a1865b1ac91136227844d0c82150a42bc5f11c225f2c35a86b70c6a19ba417c7070a361d1a08fc71302ba214408f80212902063c0f74817902e206e40d816b02ce401240dcf1702d23c0240bd2631e3d00260048982901300244d246098012182231ac0090c69201600493048ffb0024b9047f180125fea29dc0090a75100600484008f970024c0447c78012569a3e1c00919f91ed60048cb48ecf0024b164749801234ea3a1c0092f911c8600497988e170024ad246ff80125aaa36bc0090e151af60048eda8c670024b19462980121af2303c0092e3d17e6004972c8b4f00247ac45a580121d222d1c0090c65168600493f08b2f002491645918012511a263c00924dd12ae00494568923002465542c780120b1a247c009196110d600492da87ff00249114373801224821abc00925a90c96004929e864700243b342d7801248e215cc009244d08e6004923083e300243e541ef801207c20f3cabb09d22ada09bcddf026e307427a8c18826f140488341338012260c20a4125801208643c3878d0cc64ba206ac5e70dae23ac314403f89221bfc264400b8a023292004c03f0b4e3b0c01b88e90b4e3b0c00484650266002c7688ecd1d663afc2f58631024a035475c4133aa8600fa092c00b1da200fca9c8ea7098e12bc76384e700163b443da85a50f861c6c39f8da281ab00fca9c8ea707b608e48f884ab091e38845188e6b1d7e08547638137254a24ca004c03f2a72002c3da85a50f863b1c06a873f024a3b447538ecd02663ae420e871b0bce131c0048d788267002c2d38ec323e210d41ff41259d7e03569da803e811b00c407f804ba55a031a005d1a9007e52a475c8ebf007e54e4753803f0b4e3b0ca6a80370bee331476383ef1c160234258810907be00ac4818213083608e42d286070096131c500888700163264735881b011e0c144eb8e7a807f37bc09280d5007e46ea06ac7c3024a0d243da803f0e8616842d28a48807f00fc092825701aa04cc0148239008217dc1f7841b1d7e3b1c09b81ee826703540998ebf007e08e496e8ec71206388438b8137147d04ce2d085a50836147c75f40d5826600fc092816b01a900fe01f8e3a824b00fc71d8def0052049411c8ec7026e096c96e81e70b2d07be70293e883cf106c38b93e8824b3afc6f78e8116ee07bc0f387b50f86049471083110e7d049615c8167007e1ed43e18ec70e7e04944ec8a688573079c01f82b91c8a46a41888e3d0962388215cc1e705720c4476842b982661ed43e18e2102ce035439f41ef8f6a1f0c363873e83cf1c5c099803f04721ed43e18ec70e7e04dc09291a913b207ac71e82b902ce12c40f341eb80524fa20f3c2391509077e6ab84e90a022b1a0bdcd4f1a9613d4562413388463b1a06ac2391d8e240c16b8dea807f03543fe85a10b4a04cc0bd803f0a42370c71187c71dbe37cc0138ec70bce558c12e893915e23aac25b95411da505ee06a87fd0f6a1f0c3a0413381aa1ff43da85a10b4a1f0c9d280d50ffa07bc0f587b50b4216940ef81e70f861d0c6e18e8481ab3b1c3fe8e810ffa05ec6f791a91d72049412a8dcb02ca27240138075100248647d08323100a205c11782390b4e3b0c2d085a30212275c09980d5032e17942c887911ce60c242fc417b88365a4206ac10907be059409282551392009c10981370472169c2d080751002201440492190fe2205c43288ef1f423a3406a813306e618a4192835702f61c844178aba8ffb00fc3fe88571ca60ffa42bc5a7086a3b0a3fec5a71d861ef602188e887ff077c0f381bb0b4e3b0c3de87b50b42168c75642d7a4c2270211cc2d704720b542d38ec307fe1ff442b8e9905ee3884046886b022605140dc8dfe90af2b3c71d47fd959e08e416a85a71d861ff46f48ddd1bc20bdc6ec8113297a02346eb47fd8ffa0ffc16b823905aa169c761885711c602347108ee31cde583470648e387fe0b5c2d085a505ee426474e485787fe2b3c16b85a10b4a426471f47fd9d8e0ffc4818255159e08e416a85a71d86215c71582b90d76048c71b87fd0bca390a42bcec708460ffc4818255026e08e416a85e90ffa048c5ce8e8f10ae18a447392191f420c8414488e290af09542d085a516811ff67638423139204dc2d085a51c422524980885687ff2b3c1ff8e451d460bdc11c8e751c4a044c16a85a71d8652f40468e1287ff0ffc3fe49c18052011c12680748ffb08e47338acf1c660bf470d811305aa169c761808d297a380a1ffcacf04720b542d38ec305f20bec7158e1502260234a5e8df885db006c13b42d785da1f0c3da874105ae16940f781eb0b42077c0f38dc30a423a12176c2d7047239940f587c3120608bc1a2922b05da0b5c11c8e650d760b543e181eb120608bc1a282cf0022526a11cc2d504720b8416f82b98b4e3b0c6e58e21011a54a46fc4239856e0b5c3de81e717fa0ba473b83ff07263a8c8d487fd1d3637a40138ec7120604dc12a80471dc63a744e084b1084601d4400921904720ae45524a01883a2b2a4ffca0113fe13cc5014bfd85aa2e7670d85a71d860234a948e0285af0b5c567c2d5045517e62fc87c303d60d1435d94a3059d0b5e16b8acf1c8a0bbc7194acf85ae0bcc1758ea285af240c16b834905d90b5e1a487c303d6)))) (q (q (ReplayFast.packedGroup 6 0x1794301803d1e7634ec2c8838b211241ac7818e272b4642a285cc0ef0bda0a247a5918d20c700a48314f4b85123d6a5d2cee50bae38a4a5c809701de42fc01e90b9122e2e94868907722b23d2c84cc5ed005235b25d2ce29213241e2427cbf9174a2f8c5ff884f180542fe12187c72c09426677285d71c5252e404b80ef051200f485c82431e5a463485f8029213142fe48b8f4ca173086cb0287c7275d414e20d803d2566415c8298ee4a0af415c853d11504fe425282bd0a704fe415c5b150a796c6108488e4d6d84aa35b2838d07125663fc284cc5e52ae13fc67f890b1050e463a54fd55b153d41c6959905ba0e2416c7d3507185160a34844484fa772213c1eb506d851a4632831c25b2ae1416e1448fd8a0af108485750538ba20fba4cdc0271335412e13d8f62a093447c13d918e9e870dc41b58b609e77483c1be4d0d86e20dac6864ced81fe3d0a5b1cf3b04fe3c7252ccced14b22d0c1d48b629f7f412414682831f7d41267ec82852211411e87e8fcb050a458a811cc8b110231ca80fc7130a41407632181f0a00329845379313148d3f8685591cd05163faa583cb0715753f1e83c8fcb0516458a7decbe327ca2ffa761c3c907163b0a7dbc09f00413ed612e82571dfe3ebe7d7828520c53ec661c89eb17e93e961c68e3496bf0dfc5af4f9d92e65ed42784f9394b629841b18a729df33c7c1458ef89eb342e412e8f1e9e7f45acc0d907c9dd33cac7998289051a3ee4774493d9e5a24f41ab82429e5329946068c1108de2f925a8c15d0e260afc1a34a5987360ed45a8492b92562962676c3b3077e0e9c6764f1584e609c42eb96189e271f943ca4ac7877e2b1a787c6070b420c72781c3ad07720eec5b14dd98cbe19949428ea2995737646558eef85e640fa72ec9ff0685392672e8e489dcf0104b5b4ee38c721daa770c9ff068d127ea08849f13c13b7e53084f517d53b765ed875318713b6e3eb872c9da7181c3774e778a0a32724aac03912a90c8e1e481f1064639da452c8a529593b46b8b873e846b02fc05a823525153b363f8866e9d8f02d49454ec383de045c5614ebf8fe21daa75cc63301953ace335866313fd1bae30386ea9d5b0cbc1674e37802a38da755c00908313a9e31484a69093110c42441bd841206f25ced5bb09450b261648b9c9d4727fc0f84e67879a07c43898e669d3b02ec6f24e9bb08e5fbc4d183769d331c241ba8eec9d271f8c2fc4e8f86aa2f4a745c357048d3a1619a81f09d033484688854d1a4539ee31c8e778ec6178273ad3f50e1e1782739c54f260d2dde80e8b7720da42f2737c5272e56147a0f3c1e7156a347c27a8d229a57102430941e783ce14042778d2a8da308043684d2f8aaa34ba699c68b052603dc1e686651b0928de2a585611a6527be4f7854b0a9e28da736c20113ed39aebf6894e9ccf0f3430492909ccb476c38e91d69c1b383478981691f0939767c98ee702d23be2729c6291c9712ac2534e499f263bba586c65b161939167a6916108424552721d02322e212dc8b349ff8e221c342f049cd939a27fa720d77d0a8b06342a24e3f8e661ce40f84e3d934618e44024e3b8c7a178271bc01b02bd38d639a873d03e138a677285d124e533a60bb95f896bf33342924aff96be0e9c67443dd9c520f748d3871f23310f7638e87232339084e109860507b904e657f8138819b033433a4e2b9eb638ac8c64e339a9e58f45b44e2fae2e1d02504c0b1015e2822715c42122ed38a68a9914f0e364532712c7f10f9619d2711cdef1c431ee47764e1b812e614c1384e19998e0d745604e158c1e42fa709cd850cdd38360b58165208d382e7a4901f229938161178e4f0b420ce43f885e09c07024c98d4dff812a577a6f9c4d11be537e6389815d0c6651aa6f9d8370b1d37be3718de98fc61e526f2c247280e483c0f74d0f83c6076c0df4b6f8f721ebc3a04b5396de343c5a94b6f876a0ecc5b74de1836e06c40f74ddd9bba0ed41d98b929bbf17243134ddd9a520efc5ac4dd9995640226ebd6eb06fd372ea9e83b3076a2ca26dfc15f03dd365e2f8968e98ff31fc8c84d85ae2e0c926c1c78d0c0d35f601e8475018d35e630385e09a1f0efc6874d75aaf24a0c2c894509adb011c30295109acb18cc0634d579dea1d142f897169a8f044c0104d3b820203ec0f74d078bee412267ed80701a1337e33b84e4998b06342a14cb5aefa14fa658c11702bd32ae17882f521651dde3bc877723b51efe3df8544994f1fb429244978bde00bc7d8400790fe227cb988007092d3286a4194e498ff0bf48144ac38b420b3a46fd15f22921de48b14815a16242b43bc908883335df42a2402b821206740158199102a04e2295c6af1be10f762f5863107ba14ac35788df0b9a22343fc8ac297fb063422280a4973b063c0104b77a03a0bf4172914285b32ddc17882d920352dde81082e522552d062228540959f063c0c580209597028422841558b4e5142090c15502412b1e1d98c7e949313d4b0f4a318a164f92500c39b13d52766a40810488df11bcabd49d79e461b123b2c20100da5152244c4470eca597424449c9a80a4dc499b49c1884e61524d2c297054d016602c805503dd260e2f3921487ff013c03d804d07fd24e608181ee92670e2c0f74921999a2f42481c1ad03dd238e2708157028d0b5e01982d690d7) (q (ReplayFast.packedGroup 6 0x4c741be81f10d7e1ad418b4e5b8046396c2d150878be233b272dc07d29be008a71ece3d063d38061e494c314b238c4700827d1cb541fe07f8103003201ec03e920b2a6e5eb2832cbf506b2331a5cdcb9b153641225cdd2e728524f245cd4f519ea245bc12d907e9d371014a6e4b9b8c8e3cfc3f0877d1d3636b42b18b9a9b932fd466dc7d32669333e94c887d1b59294e55c8abb156e2b049538a4a83db191c1e8887911aa336c5298f3f0fc207b499392fb053315845cd41ed90e207b443a88631b9251d466782991889372662882991b11336e1e88875116222049e78dc919b637149848db2837b02fc51c81bca0c7006442b8e2ea0af0904c2250538c4a232a721caeb15da153c5794ca79f2242143db98330bce329c25f8e42a09753b4bf2504994de2fbc1aa8bcc9d5728e40ee92951d553b7e76f8beea01b447413e8fee985730ac53a84f518713e7615c81429b7f10d46df4f578ac615845944f3f9e7e2a34c1f8b989e7f36cc7748da69af7273c6bd8d6f0aae2de24e7d7ff139d3c5678a8b1b0abe2c7278ac5632c5d3be63ed969a9dd3153c2ae8a8d17193a6e5469299172538a6b4296829ba730fc53a8bf5184630ac1b78dd29c4f4baca158015083133b630386e896c72d8c00487c2994f40346b68f069887106c2178f4f22da45a483e92090bce00a46b690d496c7255451c47b7a2023f4413e908086cf51dc3db835f06ce2afa3dbc7b701a125ce01b97408e1f1c3c30948a38e1e34aa3e4cc1728f630c23dbc37106da29fa2d1c5f32995014e1e481ee80474acc02982a900461fa435495f1023e014c15480230fd21aa4af88134898f006471344158fca1aa43dd96d480df00a40374373994e4a6a139c7b70f921aa2099c54b1735008e9598023026604d682490b08267008c08fc8a304fe0a24884402380a6040407d80ff121a0aa40118cbf0d2e03bca628ee5297238a41b9811f083604cc02d8ced0b220df448b8f2d1b9641d48a790cf22a242647a4413380a60aa477285d701f6025c62194c5043604044868023197e1064099813519da0df209ac2a900a652e4a6280ff0436025c08f8ee50bae03ec6218023083204cc69d838b02024a2c263841b121a0dcc7148cbf01de333479689171b9644a483a90cf22a25ad47a44133807a19da08fc05305523b9448694b9298a0dcc2eb80fb012e310c714810101fe008c65f84150266016c0c38ced06fa245c7968dcb2291014e01181350fd24a6c3548053026a1fa4354929b0b460aa401196832d5a1a1410d9631002a593c901851b1df26052029c6870d0a0aa465f810300a65b14b27807d0856605400c87c91346047c74d4135a566168c9a5813506fe0b541be85a31eae5a0c1548023197e243479283cb01de33b4b9782730206082478a83730836296484891a521c23d8c2f496ba826b168c48682a9004632fc4278ccd068a5a0c02d97dd0d521fb45b18eff1fa63ba42158973026a440a774c5251f392d8e48682a9004632fc427834516c65a0a486c7b11219168e95985a290bb21746b945a3a732412cb4185a30d121a143d987c100460aa410d9631002a480cb278ee90a361cfc77cc5f72a0d3ba682582a90b46008cb0a96830f8232fc792837d109f245c7e345a3a732412cb4185a30d521fb43f487e50f6e1ec41548023197e188cbbd884f1e7e0df47748cbf084e03bc1bf8ced1e4a0b541048a5913423be484596b521b53cfe15480230d521ec43f287e90fda168c82586232ef6213c2139683197e3cb41a2891713423cfa427c2652d0632fc78a884f1e4a5be2825d3991eaf008c5b1c42916c533b679287668b4733b4b68968308361aa43f687e90f6e1ebc3d882a9004632fc311977b1e2a3c9448b837d1e5a5b242d18f3e9e4b0d14c01834699db106cb688b6380460aa4311977b2a7e175cac040238552008c354907116c633b484395f120c533b6959907101fe2d8ca2180230d520aa4af8869701de33b47928f57209533b6077906519da35d4893504ba09643125b1d2b300461aa415490712be2429c34b907101fe008c35482a92be2415c0778b62a09f11a49404fc584fe0a2c7e24f6b8e8252a43a34e27afda1e52011c2a90d2e1ec43db87e50fd241c407f8023209e414c8438f6b2366510c08080fb01de00a42f4825b1ada43947139063297216446e5917ea0a7413c8299087a566427a829cf6b2366510c08080fb01de00a42f48d6d21ca414c831d11704f645fa829cee52972175c85f504fa88603bc8278f7d25663d5c95990c5224e412e13d91a49e4b412c792504fa88603bc7148f7d23ae3d5e8588d758bd2418a011d07101fe1fb43f487e50f6e1ec4a6e82a90d2e35d49598023214d35d634b82a929ba1ec43db87e50fd21fb483880ff0046414c07792b316c72d8c451827f0bda35d278dd11d04fe42ba713c33306f935d61449063221d2e9615c95e28047414c08080fb01de086c04b8ee5297238a42eb85d10bb62e947138f57213a3c6c2f280231a7616448438dcb04aa413c6ba84732136377437495a3214212cc84b4023aaf23cec82780231ad93d5e1a48ee50bb61744a5c809704ca086c08080fb05123d5c8be825b109e10bc01e84e71e7634ec2c88eb908e645ec37495a33066460425991789c4f42e4a5c83811dca176c3178e29012e086c08080fb215e) (ReplayFast.packedGroup 6 0x93c83a904d04a6423a127c24f04b2092c86f4b2f807a11cc6ff4acd9c9e379c1268e308a7b14f429b96c2958f18d43f885f10f0e19d2128ce4f158e09441258dda958f393c6f1824d1c592b0e83e916904b63d3a557c9ff0c252a3601997449477095c1258f2e8f8f5c3c3828eec8f7f1a1434389a3129d0d5e727835689b7243c370984c87bb119ca9742a98faa1df49e4944a80474acc01141dd9a1a2abc1b68acc81bb27fcadf40238046037423a81dd00460374333866905521a5c3df87c7147211c4a46948909b611c41ee49bd88423c723e3c1dd0046037433393028f7f077401180dd0cce0aa4beb84dba49e50aa20cc20d0209093e867824f229d0a6600c81c1038600cca0341dd8046037423a81dc848310242058e4083e706342a041ed83ca1efa0eec41b0046037433386610cd21a9c35282a90032191c34b80ef08ce11c4a46920b1c02077465f81ed13fe18d43a582412d0610bc273841928564f4c6c38ba900364da44a58e5d080207cc1a4945f11220dd414c8b3d137a42347af825b233d10661ee8a3b211210646ba8fd688333bc413e8f3685330a6479f9661199e2e4c7748b8a8483008c06e86670cc200640f689ff0552077465f866908e2482c700948d0d4e040c07e842d271e4f6c2ec82410dd2370caf7942b27a61f1caa6831d16ee2b1c8c4424196863daa0f6c2a903ba32fc01180dd0cd20064238920b1c025234233977b07c6199c33086a70d2e525c1208243147210bc00a80170bb20d5c273942b0e96050c1ee841903da1ff448b9063263e0c54363899917360a64b3043dd94b23774791829907ba3eb4140906087bb0a1c13d8fc283db090402c81f309ce090c2ec8017045e0d241be851b094e150479f81ed16b659820eec02301ba19a400c847124163804a46846707c6199c33086a70d4a0aa434b83dd13fe18d45468a392d06136c1a386131a562ea421381dc951b27fc01186a70d4a0aa408180fd00f625cc84d86131586029419193d287bb0064238920b1c020f8c23383dd165e372c52c8ddd1e624da414cca8d307e0a6479f4b2f88ce11c400c920b07c638041ee8a3909b63cac597842f0e1e61142904b2f8bb200649058e01084e18242048b2f28562ea400d84a7028604dc81591972266464c7ed918521160b94015c4b500552cbe09b95ee89b700642f08199091e4f4c52c84db08323cfc5978baba8da2c72597ca8d0ac230ca1eec07b12e610b41ee870f308a370c48b837d229a41f41438fce87bb00642f08e410c0e1684768891706fa0c5c83380d107ba372c6ee8b2f307e435a5d4c38d27a526f65d489bd25ce30e25d4cdc917dd2d8e0f080a5241d2cf67818ac7958e2cbe7818b2f076a2cf25a1c375130d2b0e0f0909d0d860d1a1d0d4070f85037601194d301b906fe00c9857037d037601193890046396c51c85f301ba0f2c35386a5055200645d58ba90cbe37644ff8e9b0b4a18d43e593d30f0e1d74a468f8f2fae2d8ca9a96ed15860eb41d083b916852b0e561893d176f0e9c5974b6389b6184c6958427305a2d8a5d4c0231cb628e45d585f30cea2ea431e8639072a29625d5c0190412482ca9b81ba9753008c2f986750c7a5f5a5b1d1032bdd2cb61cd83b316891ede1b783b514e91afe1b7971289b73cac77590cd05023ee206ec02301ba4e2211acc03076a2f8a0eed5ef27c204da06ec0dd1cb637f40ee40dd8836396c01186a70d4a006406e82350cbe199426d842f0ede1afc3c3879103e2523473a85208d7f008c1548e5b00321dbc48b86bf0cca197c35386a50d2e1edc3dc94e30c252b0e6348c6318d651ec63249b1a28e3d2483a81a9229d24f61cd83b316591ff67e4907504fa43ea3dbc4e7003203bc0f88357127a1e5c73a95371f561484a6983f1041a3e440078011020a50ac561942513621edc84290670bce296c5d580d117522eb46b6814f27651afe00c876f09ce199435386a504864244942931d1e5a07c435f860727ea419c52d80d1175a2edc0ff872917691dbe332865f0d4e5c5c71787870c69136e01186a70552006434b80ef084e32fc26d948b1e5a245c3b784090c12440c3c38c428edf199432f86a70d4a00648489285263a07c435f860727ea580c8338e2717562eb45d1839b2d0d136e332865f0d4e5c3c71787870c1108d606e841b1cb6008c35386a505521a5c07795032a26090c79685f30cea18f43f88235085e139c26d89170e2a145c26794d307e254d46768a3912c61dbc65344db8be619d431c863d2a064e5440294d32a6a28e45b183950ff908d601185f30cea18ecbbd86a70fe2396c06e82a92a06090c7969513084e522c82587150816136c71e810101f600f411a8eb89c7b17cc33a863d134257ba3fec7fd20ce296c5d58bb5175a2f045dd839b28812d8e00c8e3c883344347ee827d2119037601186a70d4a0aa400c837d06ee037432f86650dc6424476883f1084e003482b40dd8046037431e909681bb0ddc1be80232a06544c72d86a70d4a17cc33a86390c761fc471f8e352ef61c1c2178419001a005c06e90a70202555c5b19676a14f008ca8185f30cea18ecbbd841900b618e472d8a39072a169c850ca592fad427e2f886e8a13b06440c7876aa1370f2c907802103de046c1a350998502452284bc5f30ce94246332865f0d4e1a9400c8d85250a))) (q (ReplayFast.packedGroup 6 0x1ec08180fd004625cc00c82c9309618f4156829f075e00641be837f1f6e45b4b6f43afb08a17cc70943a3804619ca16bc5f32edd0b2603e80fd02060b241bf916d06fa050c18e82bf2dda03fc850802302ee5eea164c0190c8e01f403d810301fa03fc0118973272a10b42f9908d308e121c35988e907e2119c260837705ae17e47498b630f9a07bc0c686ff05920ddc1a4806112560cb40548e27074642148c443a398de0e8c1d78a2314a524ae4959189247a04da260c5f300fa25cc01180ff01fa006421686b3308e01ec081837522da00840a18dbf063a063c3a182d30fc61302495c02307562d34b4b95af2c6a079cb50887910ee235447f8fdf1692410c495856313192d26ad78b4927ba3642359c70700ee1cbc3599274a2fb31cc192517b85564d7c15a5179b09a0ad28b8c023055945b615c81170639435e15690d71d99389e63a8c671946327459a8c6f0ea615a47135167822e48ca8acc1e7076a451e6d9928f1b49450e27a8d9ca26b0b0cb3751338f1a1e1c7514125865a5bb42f891332cde0492899c7ef1d9944ae1f2922e9f6f0cbc08b8fb703dd3fa67f482872151446e7f690ad04fa446a894cb05054d449e353866719d9447e6d2854f1b39445e0f09782a22b1a9c2f88f0f158e33b43888fdca2234a44a3e510f9fba1aa2886c7eb0d1a16f22a3c18d0a8d012e018804a9ceb1c2484d4ba1974232fa08bc1171ce92bfeb548afea20f491c215945ea20b008c8488672a203228c94250fb935a43e63438612a1ef1fac3f386ec99871facad4473f8e121cfa1a5ca5d069629821a7c365069d2be657c8cc2a1eb308c2808a7498e708f4c224ab1956231ca872cbad27ca2eea680d4150bb658a2639ca8306d631ca029d64d0d76046c08b8053059932160688d01175e18746424d018c4259b25fbcd0117ed43864178136a1bf0d941af834d1521437633c96fa9f271f8c3a04ef19a0e150a558c36506be2ac2359c4530d66396264bc49d2fc51ace2fb86b298e332744408c7496bb0b8c17c906a95ab2d7456a8ef118e10d9e1b38f93192e0dbcb034c97992e2fca745c5f91d15435e19392b918d1434600c8324a19f1b84192400b89de002a866c483090250f40ed81e92c7d432eabe8376a18b190c31f8e3ea17f370431150b98f524f3a717c7e31c5d429e3f187969d470f2c751509da3163fb40cd9038a12f0dac1a98aa0a12305dc3e55065908e07c2718c6730796385483296ec9bfb38c471e4b0b8e123cfa54cca99178d1a66b818b0b0d312a6eb0e8d3e9533079c09b8a9b06d60d4c2748a989b8350f491b4b058c8637f413b4af99b822be45824dc189de3702847c18704f142363dc87af0e7d2f265338bc906aa2f9a5e5c39f17b52f1e5e58e5d19820d6455a43bd877a2f1a496c01900fe24b42f050858292410c818492b92561404b3e4c698fc631a25a4cb4917260e7c5ac50758ba619ba6a2ce9f090d350e3dd848697ef2fdc6a2861d1a8530060ee8c00a0df2dec30e8b7c87270afc1c987b91e4941962f8878d0fe219c2831cd73180e18746b8506180224b7a82bd19d205612fc8cb4f5fa5ea3d7a825c1e92f7e26b27afd751006601fc74d91bf2af90ffe00a83fe824b19ac09241eb84b607aa4bac3b312e9266e25b899a92bf15644af49298aaa24a2699c0192f591ca60ff8728927b0eb449e4ce98cbe34ca3b2c50b0ec926660118ce892a715644a9494b8d76266206dc0db12952d063ef8f5e8d1b00f4aca44898d1a12220c8c191168126de3f389b6935b00644d645358a6a11942e884510036174c2544fdd8cca197c00c85e086af08bc1ab4fd780460aaa7e7c1872c953f0e1da97148e5313b43944c7d8cfa31f27dcc7d728c53eb63ef956c9ebf187c99f48518e262142421c25510853cfeaf9946a9e6f48bc65f4a3f8c0a28fa797c1b703622022716d2ff0c25379e6f38e2d171928a61b88a28952b32aca4743bda4ce2a521d7c3af077a0ec41db8b369e330be4171906e9e270d7c1b28ac09e073c0c1b0835f14dd3c0e544836b17753bc61b58a809dd734e468a856b1a453afea8d87d31a7d2c1e5838ebe9dd330845f4836f14d134de1b6836b15cd2c1e583836b06e234da75fcbef186e0dbc5374b5d95aa2eba1decc7b077a2d721d7cb9f1a720ebc659477f8f9e1dfa74dd5f3275d0da61b48d269d1f0d8c1b08af09ceb046c0f74bcb979629a254acab106a62a5272ec36b06a62a5a72dc01929012c563f4874087570eac58a4e3da0ca2b02718ce8f14e90eae1d583b7073a2f8258acb29162a2c5a716c56d0ae236ca713c1f907ab1f541ea4e239b6633cc1cf8d2292231f549f589109c0333c42828cf29bfb0e3418e4cb58c5232d268cc5611a3116ae2b285aa84f3027c13c4de78b525134bd285610ac62dfa2d5c7d3261a16aa6f1c5650abe34a26edc5650abe36426e4c7071a7935d633287e5263a4a149fa4d6d9ef2059481c4d2b98c647f2686ce7503e1333e75d8c68994f1f943cc4c69ae2e3b443c381f098cb1ae418e4c63816a02ec01041e5831207920adc15b1d8d310e3af8f1298670dac9f247c78f8e388a5cdc13d027e0082496c051308907960f2892d030e3afa5c5c209017e04125bbd489017e28e25adc7e110bd2d0e5a18b5b211e095c7b04b5b84b2097478c4b43a29e41d412d8f48849f) (q (ReplayFast.packedGroup 6 0x2c3a286c7008a054c26f8a8b14fe2b5454787e3150a13a44178a8689bf1d149a681531e5a0ad4c2584df102e094662f827b1685002e3a2934d008a054c5448c7b001632cc1e9887510e6218c4858251195e24ec77a8ca50dea1c24796815127563172005c7e3193a20bc005460fa5720aaa128c7df0d8e32cc32b83b50f061df42a487510ea632a46358d07290501160a980451dea1c243a2934d00e314bc7964045856a08843a2934d1e2e094440d8153083603bcbf788191e5a42043079005004e241c41785f91d164824022801720ee01c4a84880120f61fcca594907a69a3cb4c2582510fc6215c82c908305062d0a40dc81b0e8923b6c278d8c903708840a9934d10360ad4307d34d1e5a137e217862b265e0514723890689bb0eb4973415382a60d9c0a996dc874b491c90484dd09be183cacd4153874a054c672934d14ba2b0c7de423780526124023860511ce23b490c8807046e4aac0394a5d874a298c1d28a5d0442320a56ac23f15234f247e14a5d99ca4d340a99078941f1c1c77a43a582a645740a98f4d084645820a9cce502a64d3424483a515a912267ac825704b23e0a1d2c34d074a39dc54443a589fa0e921a6d34d069a0d941af97ef10322a447498f1307762d0a0a9cad51c8637345078e430032373475d8ce52fde20647188a6f13e6054c53887e91dea181c2fc87050e0e29745358489221e29d2244c9f3040a1f4c2d988d111624e9c1f991aa82a7081440c97ef0d8e47e446888cf11a622c448588ff1c4e29d469e86e11d261bd4383971714d2297453593a9135e054ca0f930914ce122c1f9848914d9389e1dd8e271d1138c640c97ef0d8e571c1b08bef1e5e0d3c71887e90bf138c65fa83bb1c613d7e32b869c9c87008c6e68e431776296c5de82012b6e236443d97ef10323d7c5e08e93293d3d7e1eb8bac9c87373467297ef1032390c5378f5f14ea3a4c1a54f5f877627ac5304e4390325fbc363836117de3cbc72183bb17e93cbe749834e9c870d8401182011c632fc45fa95b70cae233cb4c890b1c4f1ea4c2c4e139c26108c95990809c274acc78b4a0f941e296c0348f769907320c5408501190137366e68a6394c62ffc2808bfa9b9b373453784fd14d13736282850b18391e9e3d38f1e9af3037c6c34cfd82360e52642ccfd190a45a2168c11705a13426ac3954a99cb1d14281836722b931fe8558feb050e46225a6ce9f090101e69598078960b612cadf4ad1ad420f64a5b8dcc826760fc2b08132949f31ac1cf8cb2856750f4159407980f224b61e682aba2e20aaa29ec709125902b656880ad149d0ab672184f5223d01e603c8087020603fc95a957f2d8e25cc01b83eb2d6e0084aad8435055a0df429e93db09d6021c07f8fe08a7b148c7c4945f0a7a1b12156c079010e040cabf96c7256a00dc0108435009e4c0c2e9955b2d6e03fc156870906ea0d1c168838b2da10ab603c8087020655fcb6392b5006e008421a93030bee1744aad8023055a03f407f8377160a611c84682a704ee0e2cab58a8d06392c1603c8087020655fcb6392b5006e008421a804f2606174c1f5897301fe1cd458284e50a7a12a2582c73d06ee01e4043957f006e0fac98185f72ab6008c15696b701fa147c9b58a8d160a0a7cb698086960b44a471a492da57245f2359c75f1d2512962ed9074874b142c542412599ce0e9469c407992e601e40928023055612941be837f060a1acc03c8973024a008c15584a52fee0dfc1be868b0be21a9c30391150e731a2c00c8661135a27fc11e86128d6700dc486957d00fd049639c837d00f20dfc09282b500321acc2f8863d2aa226648994125856a03fcb68812500f21ce4bfb837f06fa0ad403d80fd0be20ab44cc82a71c624eeca8f4125856a03fcb6880790e725fdc1bf837d056a01ec07e85f1055a26641538335024a38c239cc2ad00f225cc2fb87390e660a4c07b892d218a0a7cc2586131af10b9689882e5205124b603c8739056a03fc39d87330bee0a4c07b96d10fe2435a252c733006e17dc03f84a50dba1aec86544a580fe0144830829700324ae471f82a70c8624b2250cbe527ca303203cc07906fe2d34216878485af0ea466d42c985f259aa109cc7f211101e64b9807904260df421693da842701e4164981505690376552939315d501e616482ab05ae0df41648b4d01ba24347af943320c25d4400c834926be1a2c25087cd0fca2c140188e710096508414b82a708aa01e479792bb085a4dfc6e184a519ca466486d91852336467482b91930426465a672cd091c2633941d48d289c2724ac14491e723da12cc8ef4d098a620f641cd83b51a0a342451297a715592c1626080dd859225cc16b8b4d05561a941be90612ea2006458280370be601fc14b8051054e18f413b80dd0ce92c1635386a506fa5d4400c86670cc23f5c4ff8ea31ebe2c14b7682a70c26412a668d3911fd90b5e5a68cd112e610b416b890e9b7f19a415a4cd180322d343f4842d07c2243c3308ed098df053c6684b4d85920ad25a4ccf32726369a529c70702ee1f8c96281f0839307245c64a3f947e294c27684fb1569294e55f84ef1a4d28fe6968ab70a0e347a511c50714d5263651f903c925742d480584b721791bfe5cb84ef14a91ace07f84c0859303fc16484c1a0b63fc21d7c5d7259e51f2164d07f00fa) (ReplayFast.packedGroup 6 0x114107891705561a2c58384e9069a10bc1d282a705561a2c48b80191d763f8445486a70be618f470b92bb1d4627fc007922f068a1a0c33a9221158e38943ae96670f911a0e3348471224e47f4b7744e9808a002c16a820f004600f415589170d16117c14b82a7012e35f44868e9a874b33340f492910e220d12128c54925cd083e20d86971e9e41f486a96db22d217a46f5860523f501169598251008a370a0b4c015085e5f74701404584a205a400c820f09d20e9402286a50d4e17cc28183d7885e10249048e0524a50e9614d97b515b901164d080451fa5083e496825102d2008c00c800b007a0f5c1d2830f041e548c4d085030722534cc1a81ad0366371c4ab8b4300b237e49b48d17122e562c47183b507363cd40338a24841f05a412883d7007a24b4011801900161a0cbda823b0e2637e479f820f0172487c18f4683801600f49048dfb063d13a612883d79e5a2682187c29b0555094612881691dea1c1c3848a9884a34acc0b48ef50e0e08e409b416980161a0c37f84e91b8605a4187891682d313a46e182510d060f5c0058169122e572c5a1958b06da4bb2274d2b30dfe002c371881904a20f5c00c8f2d09d21c2415a82ab01be08ec5a183152c4a29641608c63102d238e1da839b155913a61eb868304a23cb437f800b0dba2b749048a990e0e0e9403b95c30232252c18a42518dfe1a0c12883d700164a5c1858b4311c6494c6e186e303ce45641b583b509d22bf2471c683122e002c37f83d7252e3cb43418add300a4a5c7968019125a010499783ef0f06238c56c46ffa5662c243a2868307ae002c5a18317057e1bfc976836b2b151bfe38f87230dfd2c263418745122d2b7614d951c8e2b07c4304871495b30e440224ad5801a5d62548c9ff06810656add8194951f0aac15a80df054d2a1e7968b4305ce5dc4141828920b129f6959831e92e32b6432b8adc92432484a67460b890248bc305481b925a0e46af1954d0222043c69d9358811302244968390902f082408247cd822e0b4a3bdc097019509461288b070d0505a60b5816914fa205a37fd0c704ae3e32341d2b304720f5a1c8c10101f62e92128d2b300160f5c3a286e304a22c245a183b515750b9e8b98f5304b6420a128c00b0e8a1b8c1eb868304a235fc3bd8657103634d41b587cc84a31a0c40c874507ae002c37f825112e24a5c796830b16860ed41d4984b0722339a128c7450dc66014aa8825126624a5c72482e702d605a478282811e110b9e1738c5e84a360143a286e32aa219bc5478817150e205c3a286e3300a55441284a8f86162d0c91a83a91c012a1e0b5816914fb096478846ff8d060f5c00c800b25663cb447186ff12e33834a3346ff87ae4acc7968745265e01045a18783077e54845c683a50dfd238e3a286dd0dc66014339866f2c4618ec23883e3085e01745d092091c825d24585468380161d1437183d71ac236cc2778dc51a720dac3418d7f0f9b4acc1f18f2d0f060e94c25952118be09fc40b46839b6613bc6e28d3906d6373c7d9887711fe20bc3e68dcf2fde1a0ca348d98903735742828dae8f070ad415580df17151dee57c86571b6613bc6e246d19e6e4c6a1ebc9a100161b4440d95910e8a1b1c371813721ea195c3c18a6914c215841eb83b50ef51e0e37190f50a0205ac0b48bc70f062fa240dc6d1001629bc0b581690e8a1b8c09b8c3920922fbc3c1d80b24a60ed4aa48f088da3002c3a286c70dc6564436890f515aa1e0c53046d1ab2229bc61c8bef03fe2a44b5044dd90ee23fc7af42e78502382a005c00b06ce4574005836700164acc4d08239a2c23d3412d9078846f0be48a4419381f608e20a9d17521060bf417390252aea44b2005c1930e8a4d34005871702a6106c11b86971dea1c2426e949f22d23d3c83e84df8b824f9c6f544dd846e3bd4384819300160d2c8ae434f935a5d7211bc19310325fbc0058153069e2eec5de8237175a527c7498bc1076a27aa11bc9710e8a4d3438b841b22d23d3c83e81eb046e180c86a915709be48221a7c8192fde002c1a784dd1d260d2a26ec34f03261d14005881b0da229c45308a750cae137473985490ad229b4be79789148d1b461b08bf117ea195c1dd86d090373c0c5f747a787e6507a1a7d15d0327002c40d81530016064c49d813684db09b4155419382a6002c3a2834f0d8e064c3d38a6f14e2298453a83d710e621dc48588ff1c4d1e9e1b08bef0f0714045f4434f8fc643820c9c7450d8e002c0c987a714dd064e3a288190016064cac885010e8a1b1c00581530f060d3c4718a5d8cae308a471c7070e8a3d4c0b390251a0e4cbc1f188e2869f1d14154c4a51c21064e3638c3517de30e432b83ad03fe5a8415488731dba1d444858c2d28c2064c2a48ef086970d3c1a546d18da22fa251dc097120f0a7cb18481b9776296c2808bb48f4f29c45308ad514e91e0e76f8ad51855002e0a9800b0e8a4d3479680190a5e137e3a2934d10325fbc3848e9305563bd411d829b05420ad4af781010e1610bc6318d07294a2e821acd0df06b229fc1a98a7c86b30dac1ac8c5a87cf417c141908a869b28ec3d340719d3e08c2022cfb507cd002e00587452fde20649a68071008a29fc1a98a7d1d262a3c1da8b4280e3002c1a68744808b0dacbe98c7a80171d149a6815300163bd438480708017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a653a8a6d0a9e29ba072c0e512d13586109955516b9357608b87429a731ecc3094d378f62609269ac6fd2a4d2d765ae96509a5f06d40d781ee9a3b029433b4d13a41209147514cbd997a157c2a58d129a33483c1a34d17966a321c2ad8c9a9a2b1a847d94cff8faa4dea5d9c7bb220110ce0688bc1177a2ecc5d88bb92baa10ca67cc51d0a32104a656c62925a1304ea328c3c96532ca42b7856d18252ca6594856b1635322e651854f1935322664d854d190d2d8e33e8d9087335954694839919f1293e2a5856119590ec65b18c890a96322a092ca4f024a0ec41cc8d0497572eac60e41c9939e07246bd4a2d958a2fec0338a2c99c30df49238dc2949f293c63d4bcb98722f2c5f74cbdab6a3452652c61d0d39320e6bd85530ada2e62632c55f1a31317e10087a298bb06242a04c2b873e155467f4c019a5e34e25cfcb9f0aaa2e625dfcde72f492eb660e93e517d12d8e2af855319512d4e5a991a287af0f5c5c84b5d96ba594a5a9cf1921860b7c8a247c58f721f043e28d0c959718ec5654b43a87a48241a749d793ae533a164c6c518ca12a2109c213059242cc17d900891c734dc68e837111c5190e0d98d6485db190c1c682ed0e852cb6367920501a10a5e14b82aa96173034bfc8c0696132cb46708b54944b011c3028a24932315bc59142f5840a264216ecbe318062ffc9bb8a1285b70b6c17a82dd20310b6e81882db226d21961e48ea72759026e04d886491eb09fc80a483b91ea20ea57ec0112add282650492b693371c742f3899a86c72bc455a836315092b6e0088ea68b0b16145df495785862a421a6c95706991dbe34285a48d0f24b43b7468580321a143438e6a95b31fa400c86db0dc232f256bc3b528812b1e69c839b1a091a0e1c686828913122458d80ab1429286600c87bf2eb92846508957314312b0ea62901d1cf12ace0f48b62813b02740f74aad84f63eea304cd830f0e18247ee4a9998724f945fa4a2994522fd41d68bc0950f184c1914933996224ca53ec2e305f6405a517cc2317d230749bb8a1694530eec1da8bac90bb008c8bd45ab8cb61d4c2d544ff90ba2b5c28084ff15b528969648626941b58dc0b44a039eaa0bf478349f7983229a427d8c2088030fc4008840093e73ba44a68ab506e2349a4acc6290945255e4ab836b1451255e4fb836d1405238e69b8ab286970c5ca7d831e83bf003420b417b83be05ea0b4c3590696527a0a9c0d109fe141c544400b8016054c4718169296a5db20b4c8e30be6054c00587eb0e8e4e5400c97170c7a0aac0b482b49297198415a48e38016054c3f588e328f20ad2471c15300161facbf786a8915338f484b8dfc8f931f2405880af14191f265b980ab145d1e0e30181ea82d324b400586a50b7e05a4860476b942602ac58c46838c861daa320d6431fa1123e106970887af13ec5c44395837203220a9c00b072a083415580df02a60412173d7230d05054e1ca800b0556037c1068023125a00642dd976305ce02fcbfa80bb016a06c40f7920f122e4ef433987c9256653549268d09063e4574a33815314b50b9e0058395041a48ec3d787b12ec6008c247867305ce0d9c48b86992442589432c8a59233646947b1825d07ad0b9e33987830f9219048a4915d1c264acc14482e68c832d4c32091508f9310bc9598a868f0719cc6e58d0922a1123e0058395041a11cc2dd439580160e54bce82b4872b002c1ca87e722f6002c15a82ab0d160e543f3892d0032197c33285b90f163a8c6868917091e13ac8ae448f801648ec0ed81d70b720aac3458169085e23a41538715001e123c70b43d78e4605ac539439587ae002c15a86a50d4e48ec2dc81d707ce11dca9b839514fa0d9a1cad2b30be611c433a86390c7a0e5452c87fc88ef24b484343e788ee03221ebc00b056a0aac142c7ed26bd09be8098f95050a40ba0cac23b055505a635383d6808b09bc153400b832a05a4022800b25660f9c2f987450dc6534c3e443e7a56601147f0819500161d1437192b3008a0f9cc028169007a0fc43c18dcb23111f26aa895ee832b0114959819518fd1bfe4ff83448d073334208929d0c1a0d12244c0b1015e28120cac489061e01140ca93312156462413d9118891306540b4803d0be611d4af68959151d083e187820e832b4acc0228fe1008a1bfc005804502d24574244803d1d760b5434c82ab122e0a4c666845f01ee1a0c32c9221016e02fc23484732d0a3a6c69d93ff067e1ee415f81948913011424486ff861e0e92244c169055e0a4c005804507ce0b5434196b921563ddc87391cb005212241114683a3d63e1487890bb09d337ac244ce951d190d3e34a80ea82d30114959801902d23bd400598052e2e1efc1a787e90d5218f4af7434f82d200640058ef50f7e60143818705007a0d3c1f84169a56605a2107c20f0912448c140919a89130a34142910a841f3f047fe82831fb505a6022820f061e05a4af743e789122b0a1ebc019085e17cc3089209197e0f5c6ec931b07ba48ba0b4c20f061e05a473183e682d3083c011801905561a2c27486a70be635f41eb816889d3083c18783e7808a0e961d296b1051209fc88543a587ce42ea107c04518fe083c02282ab1cc600f41d240eb81d60a9a1d2c68b121a4574600891723560e9474d8097054d0d364f98a1b06de2842107c00b05aa) (ReplayFast.packedGroup 6 0x5bc40f88d10b5e1d3c3ee8c3c9cf7607c9c248bd917a4e4a66fc2d51cf52eae3838cde85d30ba45d54fa5810e002a7ccc63d10d53e5e751837c9f2b162c0e1433586fa3e941694243866a090a63dc30f2d992bfe32a8b0e951301cc9638ffa94ff29fc54481ff18f5162657f96750f4616227c7c0bf07213e3633f95689f0f1eac97e4f858032396484689a71bd13e0e527911a9eeb4e548864f6388ea11cc3cd4c7998f247227acd009206640ec0d48f0c9eaf0ecc5b44e13841260c2671cf7f23b210848d84c5b9c26316a02dc05b02bd2d5e2108fe4858b006c1628e1694ff08041038a7e8ecf445c3b38b0da22e16424b8c023161a008c4b84b478e0e39622c4c589168e0e6c5ab4589874e0ecc67141998b12588c0cc4e4b89a2392a341c5a10d0607c27aac7cb0b1e133cc1b4e5b9cb634ba7a9c4ad0972471a700cd872fce1d9a3cac7e70f2935ee0e48f4e8aa3154459349459c025772129cfd31af6094c12c89449c035bf47004f51a8b6494a7a7d1d11ef246b40d490ac8f3f342c6a78d531aa21e7c6a44f35967a02a479a4f378cb2415279ad2d912793cbe8d78f7d216206a48eb4f21a24209fc8594f198bee5dd2789c65926753c2618b90671e113c462fa88a687930f247a84f0986a24392742cd410cb23542151c2a31d093c1e17784e49e0b584484d49979ab2554216cc2d9132d3c0e77d82a7069e58ea75cc92d1d713bfe08280df055535ee77f8d7b1f5d39b62f988a69af73f1477f49518cfe2542172c2e520d635ec8444abbac8e2d82298c5311cd9289e2988abb03fa289a55dc5311cda2aea778cbcb17c22fb42a78bf497c30e6c1da8be09ddf3efcb5649439e66250c1418f2a9dd703240db8d64955f199432f8aaf0795378e63a893119392d362018b4c98cb3bac6f18c651a213b366dc8af3283a3692632cc651dd539b61028e6c87ab0ed41ea4643819200e4321444d889a150274ec92d1d9928869008f2a943b28744408a209d0324b468640f1840603c216bc75305ad381638887209b27003400b8e0493ef16642ce859f1b25264627789f685d30ba44c88c389ce75fb4b8b87208907109c2414e498e12390a69cc7b11a7138ee38f823701a12e7e0a394ab1c9127765cf89dc9a8b3c24816825b200d32ce8ce9193096e40aa3a3d7e1063d097612990ae84af1fac28e8746847308e412b8f7b04b23c7212bc25d04ae42ba1e4d4191f0e096479042cb859639cc83383c90b4132a62028d449917232c2f491fa80eb465c8c98fdb230a00ac8154005900e001403a466da9fe19b439b87310fe1293e6458a4f196615546544b9f8a9a15946d643cb87962e7a0aac155138d0b2e1658a9482230444bc04c738d2631ca394c36f0e51325e05c943a81c71f54b8c404581c601120abc157192d351e10e8d469be7086c71d4de584123a72667c7e3199d1afe1b586be9bb308646f2449f8ba6127a65ec1e11be527162ce89c4973f1f946ec41bf841206fa3dbc36d0f6d29261008a48935715fc4d544c78fc6131a3e3c0190f8d244e65e8e808267244c0998b9e9d2b3a547f14c8b991632722a8cc310aa230da774c90705d93b7e34a88499c0a212276ed3690eba4fcc70b42e385c6174c9684ebb9a3634943d18d229d2b444c13e90929cf72a5499090669cef2a5490d90669ce72a54aba90669c0b101c7024d1d83c207a468e4e6b8be633f6aa8828095fb2cd41df8ca28383501c0e042cf95fa47da166c2cf19fa0b320cfc19f2139392608784e49c872acc1a14e419c2e0a02075c3e501d5356631e960327a50bb617681f0991344ac1a74c61801e50aa04ec09d1c6e45025dbc6c5094612a47c482a10955046e16782cd02364afa140c2811ab2567a49ec93d176e3182565c7e70af65de2503c0af140d0276565809d22810ec61d88c8919391f1625b918685033e9c82e8281211103ae7c791410d2a03ac00a824685df1ec43e24237846e603417782f321111c7eb33871f2cd108dec06823720f11c7e38f872323b138f61788eee85b70b6c8084a239f323ffc25b8ff489df288c61484ef14e5288e2768a2282173bdc0858f749bcf120424187b31bcd32d621091ac985715846158c00830b061405241ed8bb207b465a4e3187960cc43f84e139c2612fc2599036810701440414e27a312463438d919098f3475438d91d08c17482430540e9a45e32fc07444b1896212f48ca419f833e60f263bd009215212dc8594c5b9c26470c25b9038915f318463c8c5b115e31da709d03f238e12d48ea4a33a08a47a425b91dc85c742940c482e28987158426149ef93de28ca706d1c9239e12cc8e04e0b879239ec71a4e0581ca121a424c02101ca2122701c60d281538066a8861d1aa537f6c2290d09bf7076c91d4df98fce20a2641cc830385379e0ed85bc87af0f5c5284a3da9ca43320cfc19f03423e5a172c2e505ee0b7c80d42e99eae2eaa170c2e1205246441749130946728f45194dcf8a9e36aa521cc3f186e15a45934a3d9486155451e43a1827e0e825d9cbb31a193736181978684f3070495e82789b8b16d48324d99a2660df2641c147022207024e7cee106f907264e78c83039103a6241848101d25ba2171d2d1214a17640cc42e185c2406c17d913e85c30b84171903e8377078c0ed81ba9aff27a40a3920f02260d1a6bdc2e12011)) (q (ReplayFast.packedGroup 6 0x3b7c471867d0992277c58344c9870a049c55f83a900461a6432b87d1003201ec03e89f309922d84277d4070b0e5222264c75303ea05f42b7939a870b049c1a48917199a34b455f80ff0752008c34c8657008a48843398385160e0d5c59d8b60870b0ea427a85aa86af10b410542c78ad659ca135c5712ce503566668afb0b3a1d4c43c887110de219ca4a979b0dea2c041a08bfd056e0e1204dc127122e0d9c03e834908be01ec00c8021038e011420d809b187e03545ef41c784d60aaa06aca7317e607fc1a48917199a30a42ce815100461a643e8836705aa01843a9839f0de621d44388873103e22c4485865730b221b412982c701aa5a2433c867d151e071c60b40d58fa2035433d860129290b1e6148a7302a21abc35886ad099239ec273910304162c9a129c4ef097e5a7a04dc07d0692049c48b836708be01ec00c8021008a026c5fa8349122e33345f586fb0b3a0d9c01186990556195c129826b17aa0ea40b7426b9fd609ac15f87c10f7657ea129c0230cf219f45478be7038f028c118416f8ea61f5ca4a88f912461a6c38e877c8137008c09386990fae01f41a4891706ce117c03d80190042011466683c106de29d4535859d0df60aac3db865701362a3c7f580a314be08c43a98a670cfa4fea04dcccd14d616741e087c10cf20d0415b82bf14be1d4ca4a892f10e221a407181c7070d01160938367004605dc022821b151d01160938367122e0d2402285db0ba6255a022c12706ce05dc0118a8f0556049c1b3817700fa0d2448b845f00f6008402292b301362a4437383168137040c03e8349024e245c1b3845f00f60084a78809b067603fc0bb8ccd085a5d8c6e1816f04a607c20b7c12706ce05dc03e8349122e117c03d8021014603fc4b9861302de4a12129c349122e333405187e70a4225cc69c89a902df0f842f98ae12441049e1a4810301fa01ec0118019125a0aac09387e30a7a20bc0b48eed02ee1c0c6398357151e045c49982d2824f0aac093829f058e4acc0b78973308905be03e807b01fa040c07f801902de0b1c129892d06921a4c01082b9022e0c52349c07d00f6040c07f801902de0b1c1558127053e094c1a4804513462f0a129c019069249dc0b487091afe34cc59e824e824f0b1c0b78019055624b41a480ff01fa008c547947d0d26253c09389a310ae094a163c07b01fe008cc2582c7261e091cb1196d0858f008cc2582c7024e1b92163c3490046612c155823d058e31f403e807b020603f438580ff125a3bbc1a480ff02063fcc6cb4c7d80fa006403d810301fa0d243858021125a5f7c07f802324ee5b4433984a517fa0b44724976908d6337c7c142c780fa006403d810301fa0d2438580210556008cc2596e7031e0b1c1c74c7380320d243f1853d1d1638840b4416f82de317e62f8ff30046612c07f8eee98bf008cc2586e581fe0a020b7c019055624b41a480ff004605bc29e89730dca174c252803509811b961a486e5178710b43a24b1397e22fbc62f8be68dcb0064155807d00f6040c07e816f1cea31cc4d483492c6e24b409385f10dca0b4413596d29353178495c80448a7b1c247c98d3d0db61b84215853c82df0064155892d0692040c07e807b00fa05a40b78eed06ae1ee4381916682df2f1c011959900fa01ecbef9049055622a432b856102de29841da8c7d25ce2f2416bce4d026d05be0b48bc700fa01ecbef90491152158401195990032195c07f810300c2080428089a91786053c0b782d7024604b45ea9325162d0d5e496810301fa01ec03e802302ee1b8c5298a8f06ae008415c83189353140449680ff020603f403d835526262c4c56b89a914a60e847e84d97862e0c7cb7783371cb60a621abce370135090e3dc87b106ae090a42ac6af10a91a8e03681ff0fbe187cb6b8fb48aaf05440fa85571f8204b435146378f22365ca8995030c6e3fc4a7c4ff5863e0c5c01c81b92d393fc62f880cd10093fb6233938895b72b6c1f840cd8c7203327f5c01b001e09ac4d24fe58bee3872180c30100753f8e01382fd04b6216a338c5f308ce19c27eec5f3294d0b3e0c982ce9fb71c247c94b15921a2c527ebc4710ce53a3e6ea83188007490c001493981fa24e253ec1f1100a4d4c0e242db85b629f4897902686d3139cbc68dc286c70d8c7eb8e8f06d13f5e068836f18e9039607293669fa7384c7e8c20900fa01ec6994fc5a5c2138207ac0f52686289a7e1c7b1273937ee1bf95c106f9378e290915c942b01a450a4cdd8ebe1e620efc3e907d6173c0ef463f9c9607ba138c27704e2175c31f83cd06491e4e5b7879282b700640ad91fc99af1cec9e646a98fd21aa2663c73f06ed2f4e5278de295435dbc1f441ab835637ea4d4c2091542335c2808201004633743ee89a900c201f403d892d01fa501c0f7814d17a62a8466388a927623ed27e0c17f2681393e1178e4f0432433a7ddc1b9174904e6358810702713ede1f987649f6b0dac1ec474183fe13ec37d836f2a4d1aa63a086a90e061c144d64faf82a213e4b7f4dfb8a2e100c9448dfb090d262633e89889a2b0dbc68a489983fa01a428787db06de5024a3f480d81a649ec44c880c919b1f749a38fb88357100c3d987c10a2e06aa45ec8bd11990deea55924706f65fcc0a3439183720e42558cab117ca29941b08bb0941b28341b3416f8402) (q (ReplayFast.packedGroup 6 0x28455f80ff045e0184471861d1f723fbc88e88fd04fa212c12f40a5808a01ec07e96e7014a25cc24340d99fe60a02052c07d00f603f408180ff024e011406a80a100461a6400c8121157e245ca78940703de483c19b830f014a057455b86fb01b22ae43ab83c311c619f44e240d98c3a3b143eb83c317fa112491088e30cb219f489d911d07064fea050c12100fa01ec07e810301fe049c02280d5070200640118699122e53c41b6836b0142295ca0381ef241e0c3c052843101b22c045fe84492442238c33e92ed12d6230c0e5888a81b3049c48b801900fa040c07e94f100f604841b6836b0142295c1a480230d320d9c02280d502de2bec0c087df07024bb406c9345161e27cc32b848d0aaa272206ccb071d6a383c4f940a182420db4093836b00fa01ec07e8103069253c448b80230d320d9c00c804501aa05bc57d859d0fbe0f0cbe6887910e221bc0508021241e3cfc72b86f50f621c44580938f0eae238433e8ae7287a48bc215843124760f1c58340a18046049c34c807d00f603f408180ff008a0354be6887711fe21e44378871073a07e40be812106da0dac1a494f1122e0d9c00c816f15f616743ef8381078602845808927029a07540c5829b2ee2028c8668a7b01b2238a0c5c18d06d6008c34c87df06da2ff405292210892616c4718b070cfa1a7c4db8afe8143219c2ce83c3122e1d5c9369397056e09940508ab3086214b44f940a1922e53c41a481ef0686028437a80e911c219f4471416f8e26494c0ae8f3f056e07bc4938179280e2c040b78a56824301f403d80fd0206049c02280d500320d9c0118699122e53c41a4818b14c20484535871324a6057479f82b703de249c0bc940714da291c0b7c757073a5f34a1783868243008c0938699031629cc3eb8a6100fa01ec07e810301fe011406a8019122e53c4262859d0df60aac14d823d073605bc010920f1bb2395c5238a6d2f9a1d5cbe388790242488446a899127761f64583416f94c20e6c53981cd148e061421881e114ea195c0b7867d14ce112464b8a6d1ca248820f0d345160e440c12881c0839b006c53987d714c207e4be68871039a299c91784491dbe29b4be39220839b29841cd8a730fae0f0c33e896b11c248843ab8bfd14d9062e093818b17e601f403d80fd020603fc02280d50032245ca7881cd07520e9c5fa8b17268a501c0e08b0703de160c4f9815d17da47cc5f541cd8556049c0c58bf300fa01ec07e8103008a0354011869903c2073410081f5160e2c5c9a2820b17ea10ac28b8657287a2fac5f386fb0cfa05ba0f0c0450046612c093869903162fcc3eb897b12ee01f403d80fd020603fc06a83c300320d9c16a89170642094c0a6920f02ba2acc5f584310b3a13ec37d81e124422ff42218bed17ce06043ab867d125e239443488bf11660e241c38533283a00fc13482bb07ee21649fd86530b990786093818b17e6245c129815d17d61bec27d859d008a008cc25801900fa03fc5598431241e01ec07e810301aa1a64030865903c22fb42248be7162619f44db816f17e907865f984fb0fae06043ab81e1162e0cf4583854d2f790cf65f986fb268a2fd44f9892912a507863ab8bf309f60782129c127003201ec03e810301fa53c40f7818d06ce245c1a493ff0556094c5db910684a701f403d80fd0206049c02280d503160064a7881ef031a2fb43ab9407162e01845f5899103c3155c4f9418b80fa01ec07e8103024e011406a83c30032008c34c891706920dbc3ef818b02f207840c6940718622c9c2cd8757073a5f3443a88711162219c1c382b724a60d0c61486f50e220544470938f0cfa305ca1e83f31322132a0c5c36f00fa01ec07e810301fe049c02280d50032008c34c891729e20d240f7920f067a0cdc0ae818b30960e6c32b86591c8630fc6088445277626446188b0713e6152c35f418b824e01f403d8045122e040c07e94f103de057419b833d0032483c0ff80230d321f7c1b780ff01aa0d241cd984b0de6390c43c843110de062c61f825306de4e4c61889b722061afa129c0230d3203fc08185491bf20a6458385510992112460b418b80461a643ef81ff07361bcc439890b10ea207c48b810301fa53c40f7815d029a01843a993cf30b2094c4f940d581aa062c5ef8bd506de297a0c5c01906ce008c48b82bf159e0d5a090ca6114ea29b452386570aba274a06ac01906ce245ca7880d5057e0e1401082b90956062c090438586ce245c15f8023031e0d5ec25838e81372afc5608a4b15721f5c04d41c786d60dc47a18d3f1a621f4404dc6570aba4d6a022c12700320d9c48b834900f601f422f8021038e026c02280d581aa0dac1b88cea81ab2aac1b68aa2808b026c03e8349024e245c1b3845f00f600640108045199a008c34c83c301aa1f5c30e837106da603c7628ab70ea61bec1ab89f3147e1b2c392435786da0dc433c867d0cfe238c53b922f1092112464440d5813601140938a9b0136049c02280230d3203fc3a9865707520e141b580d5244219cc2778357160e3ad49c644ef9676295a06ac09b070a0dac09380ff05560ea401186990cae1f4403e8349122e0d9c22f807b0032008407e8edf11c619f42648b0713e6035407184ef2cf1132633e8994870b008c09386990556195c04d8349122e33341b3845f003201f455f8d2d070a) (ReplayFast.packedGroup 6 0x804280874e816f42bc4de909481475c4495d83831c2d027e15a80758c7a036403a820d014635e404f96952cad028e03a80d92b66595a04fc07501b25d9203ac0d906ae01d405b87450146554402294c31cda55fc95a8ff30206385c938809f02820d9c54a8c84816f01e403a40a381b201d41ab80a300f2011467240a38bea01d4022863d1af2530c73683570146082405f945300f20c7c09f8d2f009e0212051c07506ae17d404fc045298601e4abf92b502060c7c0a08e1680eb17cc0b7863d1cda03641ab821b2aa226641348f8500ea1e2c3c78f9680eb554473683571a6e09e404f94891cda55441ab8d3704f2028c76e80d91f0a09a405b809f1bf605bc4cc823100364acc16a86472c6a55341648ce10b1201d213cc0d906ae55447368f8504d205bc70b8b0506f909a606c800a82df05bc06c8377001505be736821b04f219ac7598e290556530c31e821b053e0a6c37f834706fe1f8c749875f1c2e006c35e40d99cda09e49dd80d904d2149a06cc2790cd64eec13480d905560a6c14f83570c7a086c19a82c502de0bbc290416fa776139c19d834102de3c2219dc0450cd64eecaf085211ec6109cbb942c5a7760b1219ac0450cd64eec31e821b06fa38a4bdf82c50bc109a613c83570c7a086c1348e6d0cd638ba134c27905560a6c14f83cd1c6a1cd43af878b1cda385c00792bb2e2219ac6fe84272d85036619d82ab09ce036419a86472c6a0a7c14d92bb0462162470b800f259a09a4795433b85560cd4b888269091d0cd61ab82ab079a0a7c14d827904d21d7c19a863d043638d479685f51c5d0cd6155827904d2534c51c8dfb0ebe0a6c79693812bea245cb6542c591461482134c045055655fc70b92b51fe6040c03c827905360a7c06f83cd01b20d5c0a0831f058a24e49608269066a107c76143359fb62d7a134c7e704d20cec76142c586ae3fcc02282ab2afe385c03c80d9079a040c95a8141063e0a6c1c58a0d21a5050610d8141062e0e2c24842798be6554213ac2ef2e2e149206cc63d0436082413c94c301b250b4847827527a6361caa981ef001e00549389427257a27a488282bf09aa035206cc27929864d1416280d90f160a7c3e58e93203d0b1616280d9841218f4a2980bf01b10b1613c858b114e17d44e580df29860d5c1b69711017637846ff92c12ab20b147fa817706690db61ab8279268a1e3c1b680df102d0db602280791cdd09e613c82090c7a19cc2529623017e514c05f80df0412086c2c3969508d60114917957f256a149c28f953f1c2e49145d58033161909e6104863d285a0db413c86730c7a4c44b4a436d98c20114b5b435786da01142f8863d0436229c07f94c32aa20d5c9dd87910f0e1e341c08df3070a0a7c70280791a1a245c291965a870b09d43118383801e5b0a1c0d4c31b061aec14f8d5886db17c431e821b2aa20d5c1b68381053e36621c0c36d0be255441ab93cd132d0db61b685f12aa20d5c3c68787114e4eeca61863d0436360c0f88d0d1be6183400588910a450db614f82aa86af086c2f887e30c7a1e1c73982aa867b2ac49108e99077901c62f9818100e10b1e2f983dc8533195c6c842839e42476a139c029005e3c32102c4b71fc503d610293b701e909a63f387cb0b79097e0a48a3284a7108c77992c7114101de28c807684a33bdc5ab8fee8417181464541e18ea2153c66d40579df60d3c02b8f0283ab199c71689ac839b056419f41cb83721e6a0e3d3f92d660c9204dc033038e021c03f892d07fe026a0e3c0ff0135063615a82ab0d160a9a04dc0331e32011403f804f009a026c69795370319026e0198f19008a01fc02792f5133e0cfc0269751265e4fdca548019038e4b0c04d86a70d4a1984334892d1aae421a04dd659003211e4a19890d0e5e3bd4a008dc3122e4d54a2c809a838f3c6402282b4831b09cca85418b8c3e2fa20b7c5f51d1e089a090d149231a1c748c840d9804639b206ac3a11f39011603c804501fe3f2c0908ff301b20114011816f043618f4496842d0be60354337818b21a626848ae418bafde31a20c0c63b0ce105be02290fd008a4262090c04501fe0482093d22f055504867e59163051a4522074c7bb151d0366011984b01fe011482380ff01b10356011842d014b5d8c7eb965681435bbc59e409ba29a45ac14190fe80fb157c82a407b80f65764588407b8256584a022c09b024e04840508f4300fa01ec07e8103008a03541c08371169e53c44f98f9d21e502860938917008a008cc25869902420294471867d01360dc4050807d00f603f408180ff01aa0064a78940703de057469680e9268a34fc4f983a902de488444a82c682df03fc0818587053103a60118699160e080427a8fbf0f450296090809b06e2028403e807b01fa040c07f8127008a0354b73801900461a64a7884872f6e03a41f9842b2ee218446968151014a501c1058dd926de2c1c910820109ea29243d5941e814b10c41b8838106ce008c34c891706923d0c5a780a5160e51e4bb187b10302071a052c1f50fba13d49439221240e2aec69888bd0b5d026e050812100fa01ec07e8103024e011406a96e706ce008c34c891706922afc30e80a514960aac1d3816f1c9a121c9178ab70856026c58384f32331026e21894792ec61ec404d818188923cfa0b7c0450046612c09381210d32)))) (q (q (ReplayFast.packedGroup 6 0x8c6928d290cae2ad41008d1118ca4a8c0b688cf1a16224c0228231252a10c423041e1804634946948657156a08045ac8ddd24d6078468889471a41106606f80231a4a2ad420c8d2303ce08042858d0b1c9a1f6468d8d290cfa14dc1c98b590ad218b632b933c8a6f008c692867d1a522ad469182010c5a344220cc4e7027507d638b802301ee312469281f51a16186c55a8d0b17d201b44f9916100f23dea0fac0231a4a1f5c38b8ab503ea347c4f98be90c3a5c34401891907e623fca1e8fb91a3507d606f8e4d124e011438b8be906fa05740fa820d11f2145c20c95c50b7607bc3f38703248e18cc20581b10a6e008405e859283eb008c6928d1b0e2e07d455a49278e2e008c6928e4d1a362ad45f4892303eb562c0fa8d229247011428b800a920730640d58c14857b0af40248ea087af4e5420d802301de2e3c5288b5917220dbc3ed81ff12062e040d583d717121bec0a88fb30a6a21d440f88b1122a4e1c265970d0092009c15e861d1d41240e5c88b5914a2008c5c7867d163a187492e48f98a2e51e247acc1914d21d045f445858b0a23e20a4c8f50292410c81f48f9a7760ad247ac149146640fc259904091db37ac014950091c72fcc9f28c36919b10b42d148bf80f20976869824b84ba092c12c90ea84bb0974828412b925a04aa235c92d08d50ffe49683fe878f24b41e347cd925a1f3206ac92d01a922f64968f9c838f24b40e348a1925a3eea44ac92d15b5222e4968a7c8c6f24b431b486d925a3e3a0adc92d02b50cae496832a832724b40c94401925a1002434c92d1749219e4968f548d0724b434142a3925a0a8a336c92d0cd921664968ee8813b24b404e42ed925a0bb242bc92d195921564968dc4909324b46974825925a3572410c92d1765205e496895884d324b41344809925a3782402c92d1ac90d5e49683568e2b24b438a47f1925a3a9a168c92d05a1045e49681168fb324b45294335925a0cd23e8c92d21211f2e4968e8a8f8724b46ba47b7925a31a23dac92d19d91ec64968f0e8dd724b43754219925a08623bec92d1c7d1d9e4968e348eaf24b46c24059925a01623a7c92d1c49055649681548e9324b46ec4743925a34ea39cc92d10ad1cbe49689aa8e4b24b44044635925a18d2385c92d10091c0e49697ea8dff24b43f8453b925a14ea372c92d0f951b7e49687c28daf24b43da46bf925a1d2235ec92d0e851ab649686d68c6724b43194629925a18a2303c92d0c0d1a4e4968e568b4f24b42d345a1925a16822cbc92d0b2d19ee4968926886b24b421a4325925a0c9215cc92d057107c649681f083df24b40f74671925a394a078c36b04f609f44a0882503a603c2324ced7070118fe496863e801324b40d68b9b03660022321c42f1c39188e6d48db71a4a48a45c7413382664a64c1f86491b5918260fe93c48c0308f415545f583fe500a14fc29f132d078e49681e3053a3802284c5090c363e1a2edc6df0dce178218ed2b306391736234974e8b57018400545898bf600d22abd0f70b79153e6888d290caa3492098ca470262296a29ec83d11ee215229acc6d1db1001617e800487bb11941ee4533899a5422298c0512aba0114979452f8a3610ba296c7e926bd13be023852d0e3613ba296c423129113be96384ee8a3f28ac035806d13f113ce0118a7089df09544c14107897a059c013810689ab304c60144ab82a231ba24fc93111d9097e5778adf156a6144576414984be052425f84b523c112460fc952480ff011403f448d88420124544446b9bfe34ec775445f80864b32222cb31150204b46404443801e006cabf809713b110ae32b8bc0865706ec3b3411f823e04d2167d03d11ea4022139c2732012009c78e426f80ea0a02126d18f05ee40f20fac201119905b630f8f12825702d40d6920f1a7500ee01d8b4b2cea008c6818ce729e621d440f8aa917b60dac0b6800b1e9204ac036815119e2146c67d416d8046340c022914f0c3e33c2095c36b09ce093476c403b969659d401d8c6b00f22aa40fa8ce7025605b49599007049b04b4679416d95520dd465d814f00f22f6c1a480231a06339cb508875103e048c186882102da139c0368cf1049a08bc795424d8a5e4132095caa918d60dd465d814f17b607d41a480231a065a8443a8863103e26d410f8acd0256048c0b6806d04b609346789475065633ec3d58a53133a195c682412b843e2f6c679812d1a8900ee5ed82d515522d2c0959675044200ec1378145200d09be9c0921d044e0c3400785d104ee09ba01dc03b059e401a20fd2d31cb10ffe2f092850fe21e621eec53507e2003c0088d00800b00bc24b94af000a20fa1e6c2892319041e08386b116050bee08482fb29d649521e3c1b71c963782164c5db0591007600e89a8872324b41c843c383fe3ed21d4c92d0c850e9e1068f74874324b41ff40f9808a03e20a0c7e7028103662b080d880ab0154be2439d944e16a42984393808a2e2a06dc04501b501d60118074818700e40618389836624b448142cf925a0b3a1c3c5dd07250e164c88dd2843308646f24383847e2b42156c5a905590e0610c8d12803f007c6bf436d85aa35821abc5f71da50cee3338738866b082476342c98bbe127a162c5171979070600c81c084f328dc60042698fca182210dce4712e65dda0b7d7ed1cf905063ae965e81b3) (ReplayFast.packedGroup 6 0x3ebc131822f18aa36346cf821f04420d3c06f8c9d00ea04a46d980dd00f2434a094c34f081a48bc95d864516a21d7c09484c71b61037630f86571f15035e01f80f70556083401180d706920d7c72e894d06d62a1438487eb15de2b1409d814d10f221dc43788ff03ce1a5424297d10bf210c4a1e85bd0a723bec02b854901ba39543418340829b038ca798af3268a294209dc02306d62bbc4a687eb079e07e452893452bd62bcc4b88ad32b1223ec485895326c22baa06bc0df03c2053406b81ff03f2079c5288905268a21ec1e98af281af1f7c01196a110ee23fc0f3813b01ae352433e81f527765f446aa89450cae5a4a06bd6a110ee23fc5a0861f037a035c6b341bd8c3e5a8443b88ff1682079c43a89150fbe4eec14c97d12b56363c3d581bd0e59079e5628b4115bd04eeb50887711fe21cc4268875103e1f7c106802303ce352c6a4867d02764e1c0308105014e07d49dd8b8b1aaa377432b829104b656aa0fac67d1d0a1a7a09dc4e7027613aa0f3cb411f5e36220a6c02315de35440ff836110ea207c0a68faf1b4105360118aef03c207d410b8aef03fe0d8443a884b103e354403685f502ea33540a695ff0e262514130822f199a3c9403c81e683eb008c57781ff06c221d46a8806d04d607d21b0c3d101c60ecc6db9345171d09ae0118aef042f139c09d8d6283eb207cb91802315de07fc2fa817519aa053417380790e26008cbe889451e4a079e67a839b1ec107860118695090a50f41f981e115de35440ff806d03ce3684be889451b6a358c3ed924107b2335443a871302ba212c130822f069e3c9495d41e783fe05447d784f9103a207c45688750f42132a0f0d43d07e6083434a848508621f7c0f0805700ea110c95d864503ce07fc7d98875103e22c410b87eb03ea09acaf5936108a109ae5b48faf1711085e011894509d6148cbb191eb0cae3b320fac1ff041a1fac09d85bd09ce152410b81f51a9632040a893a7270e132c66480610dea1774714885483eb01b47d78175193205342ee84aa83cf0fcc1068ac515d2079c52883b326ca21d443c88b1122a21bc27b8af10fd604ec2de84e70a924e9c54b87090bf249a43a5890115d5079e562861f268a2bcc1da865723490786a1e8695090a037c01197d1081e25140f081ff03f229449a2833515e64f2c1e9806110ea212c0f341e180465f444a2943d081e1f7c34a848501be0f6443a884b03c2079c030954f066a52920f3caf104c646d410f8221045e2a140f3834e83c31f7c01183d910ea212cbe889450d2a12140f08d5300da1a8c131822f043e08841a780d103cf01d495d8b5106fa3cb407f864083c334540dec20d09ce143cbb185bb1aaa15241da8657217226ca0c5c6db0dc24ae4371934d00161ccc3be8377064a1d7c11e8a2082db196427f414f84122e6c4b1831d022e0082094caed1a9e3eb466940f999ee2e441358db8819f03e40678c4a81f329e401f850b13d628041da83b3188e31649388b2a819f008c62b8a79007e03dc02280cf06920d841aa8c41188a1c2474c8e29068631642ee82b70cae0ed4623937309922cac7238c4e819f011401f802318ae1f7c53c81ff01ee0f6443a8879103e23540678c5102a213d4ae88881024615240de8b2b10fa3b54af38c5918a61cbc62040cf807e008c62b87df14f207fc1ec887711fe21e444e88d5008a03dc28d852f01f20fcc20583e3189e19f423f8e89126211ec0678c590a9210c41c992c50a8a2cacbec8c5281af196434e403f807e312406b8d2706c6037c0118d25156a04a40a7958b1a4608042848d0b0726344432c816d1c9a3aea0a7c1290412349c1b180df0046349463a93450dda34a41dd86cd0cae053c03a8673017e5e8c74a414f86fe45d2094c12918e9035e63a80d702532d640a28eaf077240a206bc0231a4a31d410480d71a464e543f595eb268a3444694854f0776053c68d867d255234840c4857d3025035e06f8c7501ae0e4c688812902db008c6928659156a08042d48d1f03ce05445248ebb0f5614da094c0231a4a037c1c98d110cb2011455a82010b52082428d8e4d0016346c1bb867d02ba4cf40f781891225035e0118d250fba2ad4685885f11a2212c5f4861f00da0d941108262807f07d46938c4901ee106401f93951a16008c69281291a52195c06b814fa72a342c0118d252fa250f402b807517d2187c8eb4129a72a008c69281772776344432c81292fa21214a1e89b707ca015a094d3951a16035e0118d251a365f4468f818b07ea008c6928ab50d3a23f4444842500da2fa201fc0f703ea349c55a8c490832037c0118d251a4608040b68d1b0cfa1e8cadb934f0cae23444678d291162209c74c8cc1007e062c685403f956a053c1e280231a4a348c10087a30cae34a433e961f1a221cbc690864d0ca61f744e189bf0fb20e4c68f8b592cc24e9c4d7803f02fe585c1fc83f7092620cc98580d702521fea0b6cab51a46080420c80231a4a05b40f08d112c3e1964adb87ab11a623fc74c8cc1029e11847268d1f0a6f1e9ca1e44619a1656245f441e18d2a008c6928ab52eee0fcc0f08d0b0eca2fa20f0c6952eee0fcc3978d21004634943ee841901be39341c98d1f16b23b544688e9911624e9c660416d8d2a348c06f80231a4a2ad40f08be902da0e4cbbb8fb71a1505b669181e10412)) (q (ReplayFast.packedGroup 6 0xee06b87e3007e03dc02b8119017a037402281290076146c38387d9258a055c005837703e2191c32c815d248e03e40b7832718aa0f84b07403b82da036c07b803f00ae046405e80931b1a19f401d40938232196407c8647007e03dc02b80bd01ae04a402280cf27ca24c427385490316107a01dc17901ee00fc02b8119017a05b44fb80db0cb203e406e80d702525a8443880930fc61f7c02283c118aa2e346cf80df02f61c14390874b0ebe238401d87012862334c132823d054d05ee95983e104724f84942931b0ece10ba0bcc11901b6196407c8647007e03dc02b80bd01ae04a404987e30fbe1f043dd817702de31545768b8d1b3e3274390868f02a25fb4af384e7308d05be3dd87c10fc600fc07b80cf12621c84347854902dd05b608c80db0cb203e401f80f700ae02f406b816d0d2a033c62a416d81c208c42438441080a05ea06dc03f023203dc02b80bd01ba035c09496a110f221bc04996fb02da19e407082311b26121c20280db02f203e4220817b87c21d5a0bcc23108621f8c22a82ab191207243e589310ebe2d2206dc0e1090e10146c987e3008a1d742fc92b3305d024e06b87e3007e03dc02b8119017a03740228209029a03e432c815702525bec0b6867901c24a546c98487012619c4202920d01b60aaa094c34906be39741b58aed02522a120b6c0dd0fbe5a84b7d88790cfa23546c48d8d2fb62b7a0abc7e30a361c1c962800b03e20d2486e414d8412011405f8efe81f3035c07b803f00ae046405e80451ade3134569836b27ca139c4f6818b168d036e10c8c8881af00fc07b8057023202f406e8045004627cc1c180d704123bfc05f80db0c3a21dc47f8ca502da1a8206dc02301ba0e0c43b88ff1b6235cc32c88c327ca3f7c33c8dc32f6e363a06bc03f13e6008c07b8057023202f406e838310ee23fc43a89150eda011406b861d01b603e4273800b06fa513c12f850d1f72363207cc03f0046015c08c80f7017a27cc06e838301ae187435040db8c3a27cc06e87df26021484a958edb00161eac37d86f70df20dfc34d89d113aa0b54329864d2b61035e06d803f13e603dc02b8119017a36c45c883b330b635cc06b8dc327c9035e6d8804527ca24c42738617085e1d741f1840b27e6035a06dc03f13e603dc02b8119017a152415580f90a9227cc01180dd070621d448a861d01b6393424f40db8c3a036a07cc9311b61036e98088811db61bec6cf40bd8fbe011410693951dfe27cc05380bd2ec64d146fc89b70a2e0f5c2a483b326ca397c43a817f122a36ac57598211b3902f69ca89f3008a083477f8023017a19cc07d82ab0276036c05a80bb01f218748b9837d25663cec0f7940704763cca07ccaf11ae636e40ff898912be363c6d5943d26c206242be85970f5e150a06dc023027608340228eff0556029c9ca87df07ae37740fc936510ea21cc48a884d12160a3c132814d2f8e036c07c8f231b55036e022820d1dfe029c6ee802307ae4d94439884d02760a3c1328291043e21d448a81f92c4203ec155939513e61f7c30e80db1366002c3d586790e4e0a9c3638dd6829b27cc3ef802315a6418c6b9970d2b5635ac33e8e4d1acd04ee32c958e81b7139c4ed813a817b01141068eff014e4e544f980db017e0f5c6ee81f926ca21e441580bd09ce145c0a68ae913b62bc20a6c51709ce4d94439884d10ea245440f81f9029a368c6dc93870cae48a41488dab04b63a44ad5867d1b1d05363ef861d2e1a04ea05ec20d1dfe02f405396570016152479d81a701f605e40f7413b89ce145cac28da50f56195c4d9411980ae0114011803f01ee2bbc62b81ff06d6037c09d820d272a0d840828db510ea029c458814d023235c41c986230af220a4b2b87af0a2e3684a38848b08d214fa08cc023029a36dc1da8aef06d607fc1b08873109a21e4415887510c6037c022820d020a029c9ca8db52f82257cb7b828f1b52327c1328157171e4d8405a80bb031215f4bcb87af0f6607bc2a18517054e483c08c805902bd055e1da81ff0ae2069c77c83d502f233d43a58397056e0afc1948cd4829b008c9ca8db50fb64eec9a289b71ae20f5cbe38da88277008c62b80df007e2bbc1b58057008a03dc6d793e509ce560c57c8707029a04ec6db414d804626ecc208d7107262e3a09dc18b1cb1035e010849d1989015e011803f01ae015c5778daf1aa20dac5184057807e035c06e805706920d7c72e894d06d62a145768ac50c3e04a457984dd01c504a638494172c4e139c5008aa481bb081c0ff8aec80af035c01f96a110f221dc47f805715da29e456281e70d2a562432c8ad3128e08c410d8aeb086211f45284057804600fcb50887711fe035c07b80dd1896353c02b879f1a924f9433e84e702f63a243838d551b92396403c818a80af353cb508873121621e446a86950252355402b8d41254626e49f285490ace35342738d5f02f62da40c481572692052c38387e30a75015e34a886f0fbe251c1188d4d00ae4aec09d92711ead015e34a82310862251c6a6977701be008c5478057168608ec0a68e331c8e0cd42988f94829b353c44093931abe1acc677413b9a9e20ac46a807525761d7c9388b691bee3b546408def1abd04a61da8979287e35044a38d4c81bb00fcb50887711fe21e446a8875122a212c40f80d700da187c3518b5b1682) (q (ReplayFast.packedGroup 6 0x16645b38b6d1d222daa056c0ad08e23b2c0d0969102e1068670f859f0b3206840e98b8703363a5a0e9c465012217dc0e9840309025dfc00c86b91d3d074e70f859d0b322bdc6cf41a18b3616742bc81a1035636745ca812d15e906862cf859b170a362c0968ae2815b02442fb8e1f0b3e487c0d086910022004c01b8ebd1bda059cb9d8eb70d720f74bf895091d622d340e9979529a25f4405689fa83a702442cf85990b2a35a43c8845b1d95039604885f71c3e167c2cc81c301ca487c0d086910022004c01b8ebd1bda059cb9d8eb70d720f74bf895092f2e2d3457240e5812217dc2cf859b0b3a16646ad84650b02161c1f189e31b2a36ecbb380e513c22d320d0c091295237b42fb8e1f154e5e2c71c8ec51d4a17a41fd8049110e51cc4208e7f1bd61cec9e682e482f7382404881a1265e3c649fb8455084e37b47628ebd004a077476081c91c7207840a2819703a6231443f817b03cf0a2c76541e184b602442ce859905aa0c444658e7f107e1c8c0b588bb0a29077604895371d960a2c94b8e3883433a94048932f08aa3b141fd88851106231c446817b2e7e3b2c75884651d82068474b41d38122166c2cc85730aea12b43b68d071d6d06862cd859903421de42ba41c9a52e02420dec88d086d069e2cf859d07f905d6027804d071102460488ecb256638e41448e9682e30a2c71c416f811e167c2cd84592e7205d2048c171083605bc7678091085a109c7048ec51bda3a941fd888711062104446817b2a6a387cba68aa71c7105ee22a84672e7e3ac2048c17102de3b3c2cd85991c123af4048845508ce11c41f18eb11d825cfc25c888f0ff2231c24a81750ae63adcba38e1e81233af40b78e090be605c4767817b1d62023c0d380910e363b12048c41b0b3e166c2ce85990a2222dc45c887f1212024421e8e610b86172c3698834834f12f4a9a8e1e82f73af40b78e090be605c4767859b0b3a166431d8181058e008c3f280191d8a3b4438d817902f65e5422584031b7905ee6c080af148105e62f98aa082eb166c2cc84592e7905c67f6816f1d9e17cc7048eb102e252d476041718b36166422c973f111e231cbba8e1f097e5cf20b7c16f266238e20b7c16f1cc209ec74b416f80ea025c6be41298d160a4c07b87070fd260540f8935f2f0a033208cc1692f620d9a07ec0fd025201140b783ed049503f607e8129008a008c1a481190d32077430f816f199a05c429284f1239505c602285232cb105be62f812882af3fbc88e827d215d04660948349008a03f43848037153d03f6094815702320114549861f01fe3fbc48b835901fa0064155816f20da475a0b7c023069201d41d7816f0be619ba0b7c9a71dd9055e08c8129008a2a4c30f891706b2008c1a4815723ae01d47f9867327da05b633989cb0dc60d2a094c12904123bfa0abc1190cb20ef209dcc91191a196c65b41298692526411c411980462af4011836b06a62a7207cd029096232ca071ce41098103766fa84a281b70a5c0f740d7873231d4633839f1945033e38e86250f0102c6149803a812701a40fe88d111a6207c408817503a6182202bc6650cbe1eda01fc32709b500ee01f80f700762e9c5348057183a024c61180b1075a0ecc1cd8bb5163a2f643af93ed00ea37bc2378c208163307453481ff0046307c3ef936310f223545ad8bfb0162301c4b585b305ae3052058c023183e29a460e81ff26c621e446a8b5b17f601140498c230fbe037c1c98b1d01623054abd84c90b665f64610864709ce04dc60d87e3258a262c00583270dc24ae43be40b181be0e4c58e8c1d1c9a4db409b8ed51835024e60e8a6903fe008c60f87df0eda0ed4071865710f2132446a8c1512f22d6c0678bfa80af00fc01d8a6903fe008c60f87df041a015c049887310ee242c47f80b118460ed432b8f5f1d1225143d487eb259502f633e939e8163008c60f87df27764d146038b1d2f8e26dc60d409381c653cc61193451639015e01f803b14d207fc0118c1f0fbe2e9c1e09395184227ccb50887510e221dc40f88b1122a23fc02b970d1832240c47c867d0fce2974b494057a72a27cc610841b14d2008c60f8981130a03bc30a861900ae306447a89910b3a0544a0e94710df61abc9c38171009204240138073057a200433e889f11b623843aa849a80af01142479395041a037c28b89232cae0df4597815d03dd00ee01f80f700ae046405e80dd0076024c62a8db3076a195c0588d8d0cfa5c12058caed06d63ecc439884d1b66195c1da80df008a50f49178695080a101c21880b1171a4f2c05380b504320a3c13282a681632bb41b58fb310f2225c4378db30cae065c9bc8da7128e2efc6b780b108c5033e439890b1c9a50f420380cf228e27b4a1f936d22862baa049c03f01260ecc02b80452566495a049c03b0232015c01f80f7055602f404940cfa87a0fcc9178e4d01be011443a8879116223542d780cf177e27746b582092796318c22493a701761a4c9078cca819f037c1c9936d0265024e06f80d7012603740678e4d01b60ed49e189eb055a15944a389ec81b72bcc8a38c32819f036c1da8b63019d036e9e184c91702376c0a68d6681af008c32c80d68127037c06e80230cf21a5404980cf132a25ac06bc6572b1e0e4c5c940cf80460ed46ee8af3029a0dac09d96fa81270a646c883b51329) (ReplayFast.packedGroup 6 0x1a2c5268b5506d61474b9a85490046282c0fe87eb16fe540c1ea81290ea6164c47482c7168a0044432424b96fa2de45bd8b1b056a2d543ef8a4d078621d440f836b03fe4e545b28faf2fa22dd211dc35519862cfa113c1ff16fa0dbcb508875122a2dcc36585070e562c6a110c3c316a9087652683711635086e7578881166d00162f3825b0009086612a84ee837706ec5d84217976219645de41f59506196454541ab9a320dda040d2510356020402680c283cf17b424b87731075078e44f852a83c300bc24b883f044a20dc44f82fd10b65e842ae9248838f025ca1041bb9776071c5dc81e103c62f042b281ba83c71f8c08c931483c32eec5de8ba312a22c420e3cbbb177a15345d1867f1e6d06ee5de8ba30cfe60aa00ec01d055506d62fb81190d7606d49e686ef061206ec15f884e8377046435d82b50fca06d40dd86ef0612087497f93cd0b16071c16987e50f1207c4389927d02324d140eec3690a423f820e3c011243d06ee66e9549038506d615a87e502324d1492593f9194e3374aa491251a1e06d4a5f94cf26320c1400d885920c2063400592092dc106d692582b50fca3374aa491250d7608749fc83ff02321bbc18281af8c020d1207bc7910f1a1e1c2f8818b03e218d4af681af038606d435d954901ee49c415841b58f0e1e340c581f10be218d414f8791038e06be3c3878d031607c431a85f1036a57b20c5c5f1035e062c45387910376071e0e192970501062e9a281190f2206ec0e185f10032198c1778521252e062c63f41bbaa761f042f881af0376229c3c3878d0232071c54781a10555071e0e380ff0f2206fc00b85f1035e06ec45393ed0d6a1f0408c927305562a3c11d82d3062a1bba0e3c1af056906ee0d781b5817e0ad20c5c1190032062c2f8866305de4d146e141af8cd2062e3c881ae82331b8408c87870032062c32f97170c69062e08c80190f0e1e443f1818b03e2269c0d7d4d32a6a070a0c5c1190f221b6c37086e301ee0abc10495ed017e3e540208c82830f006497f416f81fe002a07bc29301ee4ae208cc6db0dc21b8c3f1801902321d7c9f6816f0e761cc4445876f2572241caf882af13d20824195416f8fc6046466e858b27da1d7c0b7809724b6241c3be800a82df0464a1386e327da1d7c0b7922b13d2241c749416f82321b6c0c3875f00321b84aa9816f0efa4ae497f82b082df04649f680190dc234f413697168233046437086db003245e208cc1b503161b8c36d816f035e445c0dd820905a2002ca4e81191f8d06d63f186e30dc21b6c0b781af03861e2400c860f111506be94b81ae81cf039c15541af835e05bc00c86e10dc627a413896d0835f55240b786e30e0e4fe438481af036a53d436f81e903c65b420b7c1c7036600e4371816f056a03ec36b41c783c239c40ee81c70316006436d86e10fc60aac00592b90e6207c4192878901ce06fa0f0c1c700321b6c37081dd00460aac95c8a8e83bb05bc15a41c78316006436d86e10dc61f8ca5c8e79012e4ae42eb875b1116071c005858b24b5062e39d87330fc6006436d86e10dc6062c11381dd03c24ae456183a483c3077437186e1044e062c39d94b90749077637186e1044e062c39d8fe083171f8c93e80190dc21b8c9a281dd2c8207843dd8789250a0aac03c8377047a04dc39d873300321b8437187e3044e062c7998f311e56250c256828d05122b0c7d441e180321b6c370860f0ef9077639d87330fc649f400c86db0dc21b8c1bb95c302ba214492392b90d8a07c476b8346800f001c41841d3800e1eb20e4c00711c906f621695928357013c04041a79dce564c1f796f108f10686151837c82f7139c3a2850282e31f7449a95cc82df534c56c40ad8d6e18d2048c7e90e661bfc39d85f100321b6c97f87b680871ee401195190192173ca81874f0b4a5c444d282a70072343a003c0ad1d4a001c0218091007a039621393d0800f3af40568ea5000e010c048859d0b3253542fb803d1d8212ec072841b085237b40b38513116e0fc4a6991f510fe115476584371d61001e70f8171008606cc0b780390122166c2ce952129aa4fdca9d932f08d237b47608eb11d963adc0a28455095a001c0e48ec505aa20dc6f58e3882e3010c04881712a9a02e4997417182de010c01c84e7012205c4a9094d50bee3c648fa85bb2ece006456a81f282e305bc0218039035a06e400c80092956010c04885f71e3247d42ab85412ecd05be0568ea4825f006431b40ad815a039604885f71c3a010a056c043007a02442fb841b1d8a0feca69921f23ea220c7658455037a3ac2021ce090122010c20d8f190bee039470f8ec529625a441f78ded015a38e400884211d7a3a942998eb7025e3b04a5a81711d9504be25a816f1d62119c0f340e5812217dca5d8042815b37b42118ec4808705ec70480911c3e03940568ec1033a06843488e091d8206740d080910b3e166c2ce8043025e2e145c185172f2504be7048ec1033a02442cd859d03564df45ba8b951d621174bc98ecb2f165ca40c04043833a02442fb859f0b3a16645c38b9708063a9452a83f1006e010c6f68e39171a069c0978887108237ac76241a1812217dc2cf859b0b3a16640d083e303a62e1c4b38b99172e10fc120933883a73b0404885f70b3e1674b79858529a23adc25a8b8103562e220d0c59f0b36))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec05a87431e5e19dc04c93450276053c02c93e11a11026601181b9042606dc2c685211f86131c7c9875f022e55e49f08216812b00f403284e7012a2a9c90f924b197249342e885d501d206e40db857d0362160c04c80ef004603ec05a80bb0e860f1c33b852102be4eb408b836d02763cba0afc0b5004606dc0dc8847217e113ca228487287a1f3408b8249015204ec79981ba8133025401e8099028707a423540998132025455380e9037200f490f924d036e55947918809022e0f1c2c18cb90286192a08bc31f063a045c19782d282870db4a1981428133025492585d100ca026422792c30565050e09d813481d3032401e80951bfe0254553803d243e492c0888f41020203ec011877b0baa493465c93bd0e8618fc074805900420264c1b82c5136e057c1998337063639dc79a813b231d03a604a8101249a03ec31f8023007a1dec92585d508da514407485468223050c088974b021e1d0a0f9cb0b01975ff461c856b1839025604a80652992534c2e980cb03824dfca1982b48197062407d8101016a18fc9aa8d430899025601e96a70192032ca2894a501f6040404a854503e61b0431f42559c0e462a09cd4e1027244e20efc0a91d5a2a52032c4272712077c12a91c5084e01920efc427099a077a12ac42700ca0fa42e783eb001a105c2669187084e0fb403283e90b9e0fac0068417099a0a2485441c991660722114d4cb0b9e5362052c229014a56ccb9a40a5814a17cc21782292e6a16fc3f686a508e2076c3a782ab0497183435285f30032002c1258835031a017470a424b879633a41be4229856a029601180a4844f08a411382aa8453006433383e30452092c238918b00f23cc46e5424b88ce11c4330866702660ba49b48a590d4e1a9479581ed12e617840ea870f0f7256ea113c4712de65cd49ea837d084e0764bdf833a8443228c1778322841f11d40eed2b3050107367a991c3095e47520e0c03d0b9906bea1e8a3c832b2f84aa3418b8ee6462a0b8c8a5057505a63c681f082b30b5437686cf028a40fa09fc12d0ac605c207ec0fd1c7a280a07ecf171e4e3c02079c28100ea1302075c0f3154e0c7ca9a80eb1f8d03ce553831f2a6a50cc99185d30082008c0dc956525425114290834b02ba0ea2075c91706924acc155831f062e010416180eb1dce54d4213833a81d70d2415580191d0e2434142821d0a42501c666815d03de0c3c0d996d08183474c3ba91d480fb4c8cb2c8dc2803b0d2400e811900861f1c7ed8168808700741a481191f261c143a284e7129e2dbc7ed80430fc64d14155833d056a05a45e380fd1bde566482493150c8e01d4075807d151e182c33e8bc88087010c3358663003a04641a480191c5d010e2c5801d02321f8c1a48792803b0d2448b801d06ce162c00c80c1027e0874a038f3f291202e48fe81c327fe0d0c0d7830b056a26b4b3d401d80864d141a48583122e0da42a4801d073a48841a68b07015e16b4469881101e6018400585270a42109c7a8404386ce007400c8917069204fc15582b50fca1a2c0f8875900861e6c0da86e7068208f41ff4043827e1f9434581f1079606bc11e804323f904fe9fc818b1a6d00761b389170692007407b8159027e1f4419c83191baa0c5a09fc0190412060c69b821d18c6070c09f81c082b3008c00e817700ea2a3a00ec019122e0d249a281590b060da40ca92530a4202ec1078341039a0cfc388870d2a66445c00e8b9a817706c405d80b5241e1d0a0cac349122e056400c82c1032a07741878eee83bb245c00c834902b20b040ca8221268a160c1a29117060e0d2466681dc84434d141a4891702b2160c1b487131f8614841848fe0832b06c405d80b518c6483c0aa4159803208240c1879b27f2589c0ac8345068655240e1819518c5056600c81591a5508760068015032a3a6a078c7e50eba4c5493e818b03e1015e02b821d0442008c5058a4d03fa03c45ba84fb1636019c9c3881f10ea54945aa422181e22dd402b822116f6087402b80f116ea1bec38b8b1b20de3b6c48e887b16aa08747d98a4c844313b45b9421d843a015a078c05716aa03c45b28a4d0442008c44c8a0a8443015c0788b6516f6186c5aa8a4d06de088459f871302ba1c5c58d806d0d4608bc6668f2500f22c247b0422181e2293402b86fd16ca143c1ae822116f6186c76d891d10f63ecc5aa422180ae08843ed8b548443015c0118a0b247e188458d40f180ae03c45bc8b5508de2932078c22100ae2d544f887db149a0dbc1ec8875103e089c07895c5167e17d42838b7281e310a41108a0b044e145c58d8a4d16aa015c9598b730a0e3c7c63d80f11e79089e1108a4d1416019c58d422180ae008c5bd87d7149a089c5bc957b11b221ec1108b1a844f29340118b7b00ae1c5c28b976316fe089c5aa423b808a002a02bcb550476293402b93e506d62c6a11dd6af00af2df45bc824b0046282c02b8b6504c62dc4526806901a6097c12a8b7f16aa29343ea947f069208ea131c25f00ae1facbb694b52535097e02b87eb149a008c50581fd16ca01a412f42618c0a033a12aca4d0046282c02b8b6500d207f43f5825504bf139c28c8b7502a220345b893892535095602b8b65149a2dcc282895d04aa1a44c23425589b2197c3328cce82535c5c372405796360aac28e895d0d160a1402b82850c8e) (ReplayFast.packedGroup 6 0x522446e8189034e06bcb68414f8a7a125a0a1d1490e46463209dc423043104e6020899e826b0bcc38e95ac823b232cad688ed02370d742e240c586de386203fc07f010902be3c38168813f17c490f800d0cda091c94192850f1a0a8a02fc0af013e54d4a69811b056a1a9403c842f018a504c08e87b923fa017a08ec7670a41017e04f9535023a02bca69830d008217cc163801900be0514a55932113d2317415a8661282604d435386a510c22a1c13b4135a2362d74527405f813e54d402f82b5018b089c187820e80bf046c04f9535015e534c18682c700320b8c02f8079085d017e15a842d09ce41a41638c5d0be6006435286a7282603141408add150e184c02f81351e6206548c54135827204d47958e2318562b1a09cd82f145e3bc44f58a36826b28bc61c85551859046e04f9535023a02bca6980410be6006415a86610d4a1a9cc0a82ef1d022e7c18181111e0e1ab497089ad03aa373448f82ab255e0df2088c1d903d247f445e40af813e54d4a6980410be60b1c00c8427023a02bc1208409022260543839551094a34747e24111814a044435387ee822301042f98019129619bc17785e10d4a18a416484e123fa5532057d535023a109c052842929a60c342f98019083602bc34b86610d4e0444bb88ed1023a370cb66837f0606046c17491fd139d0476188873882372d4c7fc90b723ca3e0487780250415044605786a5013e54d435388570221045e6e78db08223109c163801917420aac113818d1d0e1ce43c2837e815f027c21385f3058e554425296230cde4b445d09111055d027e011867310da006402292b30046114c1d185f3147201d477f814d03320834099911a813b11c4088809f015e027450483e71f9502760578791013a4574bb1817a815f027408b823b0569027e3c8809d0e8a457408b809f056a0114a6995371c25027e9a28502813b0274a698fc9022e17cc55388a7155a3e8a04ed4b5022e027404f82b5008a145c0538a3903023bf4433409f8f221e3c0539345013e39bca9b8fd2813f045c15a409d823604742738117013e1e444a78fdb013a045c9f68aa702d902762c19345022e1e3c3c587910a92191c09a902318e229fc0578a1d00ea08249f6809d115e08c44408c9505fe32ba09ac9cb05963e7c78882cd05b5046e3c8811d1fb6253c273811713961e3c2a48135028a52d428e813905960b6c788811a8273051481080a70272066c10d41399cda2a9c3fe4135aa6e1e44553831e823b029c08b82b5022e25b4a7e879101de01d42918521008a16dc51c8eab257e54dc5538a951f5624f44d8411780321e2c01186690cca1a1c32f863505de045c08e93451bc635dc05789cc823b045c3c88669026a04e4959811c8273008c9c0814520422a5409c819b22a6452c25b87c88273281c02b41358cbe199400c878b0c6a0bbc35286690f1e225208bc791004604d41f3811702721ef47d14139843e0476a9b831e822f008c3c8878b026a0f9c7e48fd5023a197c33280190c6a0bbc35286870f1e1db49c08fa3028a40842908acb102e045c7e683b3115504d608e865f0cca00643c5863505de1a1c4b6411da96a02948ae865f0cca00643c5863505de1a1c6e14117828a3abc8104111883652d2076c6ed2bae40fa075ca2b0a3e285453240dd93ea5c9205dc0ff0e4902567bc8cb523a1005e01e809501760374bab8099002e449499185cf2af207a4ab2818c802f005c01e80dd2aca20140ed818c802f037405d8aa7012a00f490f94c9002e173c02a80eb03660c744e390c881d707bc2c881ad01d5037607f8099017600f490f8095016a040407d8019154e0194a6480170306008406e87432c8a16444aa80eba9ee0c7206ed4c90b9e03fc553803d243e005c0328099012a534c3cd80bb016a03bc00c957901ba0e9c79d40dd85aa4f840f98f4e818b517c75440bb807a487c55380bb276a005a05dcaa7046e0254032831f2a6a06f4ac981cb0472106c05d8d0922c646bc85891d71efa39943c140bb962a03aa04acaa7007a02ec0628095018f10b492840bb81fe025604a803d243e02ea04ac03d0ef6032407f8101012a4ef404c851d0b7a1ecc90f80fb020221a401196ef1bae2a3a04ac2d50132025403280ef1af5005e04c8095277a00f403294c929a6174493c80bb002e06cc06380dd01d32d74946823681bb06cc0e5879d07621474a7a92a11bce27a436b80fb01da0a849f08432818f4c4436b401781760254a6485d3013200f406e84a90036005c0df80c681bb0254a6485d124f24ef404c80bb1a1e120c1098c5b190e326c64991b71936321c1d88559268a328a05dc1450132534c04a80bb0426316c68b825523a502eea6485d301ba12a42689515023a1d0a04cc095007a0194553921f249632e492680990b1e04442c985b70b6a032401e80ef004602ec75c8f4103be3d6479781f516662ce205dc0fb007a05dc7e18795063e0c743af8117104a53dc319805f1e09026601e8143007a01949de8095154e487c65c924d2496173c2e885d5013255940dc821304e606c40db81970bc620241e380bb0b1a1db495f811705a204d4167828301d204e205dc3c72aca06e410985170a3a4d1405d8135059e3c8444d80e90cb6328a074cc7705121f1205dc80903720c7c18e832f138e32c204cc1b9042606c40db80ef0046)) (q (ReplayFast.packedGroup 6 0x38e0038c37268a2c9c5398c21136e04b42b681a5186103265f980ab18761f7c0038c3701924d1459381f901c61bcc43c882b02c630440ac8c210a9215ec61881a5025a29ca0b1c007186e16140644159819211549c486910f35038e0038c3701924d1459383b317e503265f98c3f076a2fcc0038c37015602f453981ff187e30ec0ac80c90caa30442c380e282b302ac05e8c3f0a92038c608856b1841038e0558925143600545bb40d98caa15ac064d0b92e0902ae0038c3701562c9c9a28c3f282630445f980231436080c32d83b528924e0c61840ab97e6065c1d980ab004603244c98a1a81570564003c0d90b52001c5218c3f164e02ac61d802314360bd49ee81d103ee233a055c007187e03640b68b26800f0364593817d000e30ec06c8b270156236427140ab90f653cc5f9400781b22c9c0038c110ace25945f940078046286c06c8b27015607ec2d48823182e034ca06880f1022209c469816f18621544bec817f0b5a1e940038163034503660bc8c3b01b22fcc0718c3f076a263c0bb8c1082f31a5c15a8bf30b5205e461f83b5278627ac2b28bc5029a30420bcc5a9030105de2d48c210ac205e40bd40e397e6081c3f085a9030630c40cc8a1b056a069c2d98a0111a62f7c0cd881101c64fb40bb83e51f323044c138c16834f16a40cc82b51436060c6188bf30fc2139c0058061033605dc9098c108337152c61041998046010c47184e704762f120c1c5a901e2008c0c0c0431342238a078c2ab056a1a2c07840d986922fcc11f887911aa008c50d85a913423084539820101b247e461f8c3b0fca16b42af854b182230c4334927c82fb158c610415982b230da0bdc17b282605620bdcc21186e5104539417982ee0ed461f417782ee19a43f294330f32162c1d98b2682ef4f0c61b416382c629ca0b7c6690afe5e420accc21164e29cc09687ed02de05f40bf8bdf186215e42dc84e717e605dc61f81592c1203441a489172b9625f20b7cc21164e29cc0b78c3117e605d461f81778cd2214a0b7c16f0b0a30fa0b7cb2714e605e45f940bd987e2fcc5938c3b02de29cc05e84dd270905be0b78c3f164e05ec0b78c3f17e62c9c9c28879105629cc022820d187e2fcc59383b7184215bc0bb417b94e630ec5f981f90faa286c9c28f73182205ec0bc8c3082f715e47488813182d05e60bf8175184105deae980a71dfd05be5938bf3187e30dc521816e817b30fc5f98b27076e02f461b8a43278502f65f98c3f18760edc0ff80bd17ee15c432a90b9273d02f65f98c3f18760edc0bb8c170cae02f20bbcbf31d2230c40bf81751289037606e8a1f175d05d69c283b7281e099a0b7c3b7278505b61df81fb0ad2195c31687a92715038ea138023036a310a04fc90d04ad01c628e80a480af01c402b865f0d4e17cc071809f070205b204fc09f02f105b603886a50be61a9c00c80570cbe038c7518e810c6a027c3db92b3004657f413487151c064f843cb8b5d176254dc3d840e380ae01c400c85f30cbe1a9404f87b72712029495980230d4e1ee4066875f0eba038c41090f92bfa4f846088c0917ae302c60691f3180d038e02b809f00e2197c9c486a70be61924bb7409f80e2015c32f92b3003217cc00b8065013e1ee4066875f21f2247c140409f81c601c435287670be61a9c00c80570cbe3e5a02bd2b30be620d402b80170501015e0b68071004617cc33a80e32a6a20d495986a70d4a015c31c821305022ec40649519288a0c7471886bc80af4e2403886a70be619d437f8639058e1a9404f807100464e2495980e30d4e17cc33a86ff02ea029431c9535106a0b1c0b7817726fe015a0bbc6a70be61a942004175938e023470a93e082df17cc33a976b2992279488d416d80e21a9c2f986750dfe038ca8994da81c74acc038938900321a9c35285f307e253240078011006e002c11c8065180e05b432f86870502038c43090bf044221945578c090fe2302c1ad915a82db4acc2f994c9106a0a0204fc5f307e200dc052842f0c9e135c44a4071856a00642f995ed1cda2a3c0b6817500e253f406692b302de54d411c809f0ece375a0b7c17502de002a0bac0450b4505be339807914723bfc95f82091612495a0b6c5f3299101c615a8019139601c49598647181e2f946028a650cfa07fc07996fb002e0d240b741698036025c4d2415f8bee335a018c031038e05d40814143956a0ed41cd83b315e62a94a138a50816354dc02f409381522f4a042c70521f1019e05882aa80af067c02b404d8d161a24ae7404b8a16024c4164035806a25a40348bff12c2300a01ac06700d62b2200ac0351fe6013401a801500f210a421691890a62534c7ec824f0836463484491770286452486c802d026a5b948c8813920e500d600a8045006a0f8402580350bf6130201ac0851fb2013400a83a1231e00d401b8045020647fc844410380324b9404b81ad0366351c0108e1b053a0ae2042c035014e1302040d565074901362c4902900f20054214842d083646240a1918d211245dc8a4804d05e200bcad6407f80a201fa027c3a51fc211ccab2404da31a422412c9148802b021c00a803707de1744b5b94b12d2203fcb688103010a556cabf843504ee0e2c18e8079141a3f1a00aca8d006e0fac00a80bf0101005601b96b707d65a444b98085002a013c0268849010e) (q (ReplayFast.packedGroup 6 0x1cec0a882130386067c5884151869243941408b5d071a1b0caaa41418a4e024e1bf86a70d4a17cc03c815102aa109c09492b306921d9c31c805f02821d6431485a10ec2316c0494141a9a64acc00c85e10282021202fd5350cd2017a0aac6072a5905462f981290d4a1a9c00c842f02a219a432f86490f6e015c4108067220647220a8c5f30d4e00640a886610e723b444d08b2d239d054695980b104e60b1c21785f3083604a4353869700ae19d403386ff1ef242b48e891c920725fa42f481670da22894874414d8e6a5fa429241298d4a054409486a7058e17cc238814b0e9e18e4383814c82a304a4353837d058e17cc238814b0e9e18e4389814d912a193a0a5c5f3265904a635380190cbe19943c586a502523e5a0a3c669016211c423a92b30386089c0a0c30f050104f62b08cda806b00d44f74131803e051201fc071007d03b63b680ec82573c741438ef68253199432f812880db005c217406b945a01a6034806d00d627f2034ca1700d229a208acf5b231a108c8c440a981521a9c35285a11fcd041633486ea80b7007c972404d8bce1b64475950c80870ad45f88c1f008630d408a800700b64d1461e804d177a0dfc3769566809b04145e78043186a045402d9345187a1a6427981ff009a2f74afb87af0ed257ac617895f181d01360828bcf008630d408a800700b64d1461e86cb09e6141c34c820d03fe00643a9839f108a1dfc37d80670aaa309c6078c2f02ba25bc0c4867b009904160218c35022a001c02d9345187a1b2c27985070d3207fc69a405b89e6010c61a8115000e141c3ed8699164a016c9dd95a1181d010e279850100864c4c592404389e604140218ad7187904162d4812b00ce15842b18c0f187a0414592412b93ce13ca08acc1f041a1fac27985bd022a303c9b5941b0af22c9461e8c2f02fe05d208ad39508aa323c10683a71dfd04162798c35017e010c104858b20d204140e18bf100c2048cac88172822714c412e410fa87a0aaa078d535063d0356a6992b304dd01ee03d81308197104420985d92e8502ee089943481571d7cae095bf2d7a07c40c782a480cf02ac05d9345019630742a68c1b00ce03c2065c0ab01764d142a4855f0aa630b43ae8189241a03c410482ab01be07bc0658119214d032e5378bef000e26843948c2509a2057404040bb8156032c05d8549030102ee22a81f30156152405d80d5021e15ac033410f804613549718517070902ee2a480ab041202ecc30800681ab02ac104854930c102ee0118717017615ac01d8c1f14d22fa44f9867f0caa57a205dc023184630f453a8bf50a0e3452055c45501562ca458e8571184502ae05d80d50ada307406a856d0ab602ac0878c1a8157156c2b68549183626dc53480190eba1f9cbb084e70a2e147460c800702a2045460a94930b7a2fa422381d703b61f6caf3814b029a2ed42458bd10bb651c496080ab116a2f6460f887b2f990456bb0851d142e034c0038be90fb625d206ac0bb0a922c8c58e855316420354b79810f88aa043a06acb1d01762c8c3f38549000e035458c85b9148e145c58f8729162d035605d8b23163a154c59080d5148d043e3489389028103564db8a05000e226458b40bb88aa3c5205cc2e10602084a022c045041a3bfa040c91706fa457202dc02309e62fc4592961b1879016665083e480ab473c85582f9231101362d38b9a803f007c05c804d00724a3408a8019035a06cc02a85cf0bae1c14768808100b218cc02d80090c2206aa02dc5cf036606b405d864280b307a408786d706ea035402d80591a71020638281b9035a06cc01c808080ab045405c804d037206b40d9803900aa1c1c040c2b50032056435f4055835a00e405c8115003e06e4c2381b300320204a4480b505560a4c06f803b057207bc095817700b6269485f82e301b5007e0d980b900720c4408c97b90e661b5c1bb8055003d036e0e68e0c81730dfc00c81b9035a00e409e8081291202d46318f3b02a9020615a804d822a00e4026837b022a01340408311127d020600c81b327b605743198008809b06cc01c80810dae051c02694d32eba0dfc040c115062202e4a6997f50102243c6e1408180464acc01c8080817304f418881ad036600e408a80b929a600644878f3b01b504560dc811529a6060c95085210e7a21720cbc019035a06cc05a80ff06fe2e6c004837d00b258e20c1c2b5037206b4a448016822b006401c81150cee025c0cb4115835a06cc01c81ef0306045414b4197861a534c08f4183835a1d0c0d981ef0032060c27294d3032e3a1c48682ae832f060cbf484e4830700e40d6928d036618cc00c800903de060c7c4837683070a8465f4181a5420ad20bec71f000d05ee1718c5c82f31f8475f4177854201643a4409988e602620b7c4b303c105660ec8158829b173c0a640e38bbe038a0b4c00f02d105b621482288087008c021404d8046013206ac0d50dad058e3a28e3a82b71f8c3c9415983d2056a0a6c5d91951038e2e981ec81b3253c35440ad8d6a02b2064c2ab0676245a05ec4cf0c6902ae3f28796800f001c61b80c901b2304405582b52776053405e40d997e6038c61f83b517e602ac0718a7303fe30ec61f80d91841038e5f98007186e4d1459383b317e6001c61b9345164e07e40558c3b0fbe1bcc43c882b01c6286c4bf856d1841) (ReplayFast.packedGroup 6 0x373453184fd1795031e006834917d2308c60e8777126102f600a9189232204548c584b917f502c602083eb2566003405940afa566003405780bd2ed902be00392b3001a02bc78c8e27016202f6ac980b388e61302058c00d0f3616ec97181d703b20df41bf8387075502be05792b3015102be78c80aa80bb3dfc8d890b301464762028c05100ba10ba055c74502f9027e2f290b080bf027c03c809f2566017a054c00d061e047a04fd2b3022608e201bd2b3006e01fe11c805f8556012c9f04059a1123c748048167001a42c42f282732166017c03f877513ae0162025c29b0095027617b918c811f4dd48eb407f86420cb449b906a80bf40242f5827321520bec73487ff04aa42ac04c8fa680b34024083906a8097003408f4037917e00dc03f402d818e5082008c5f3294e0042015c42700bd00467bf800f002611c40088f0d097e3de2008c00f0026003407e8f1d002211c4233802d00963c347bc802b050e3d72025cf711e1605bc7b7402d801e11d4009800d01fa3c742f7801108e2119c22a84e7005a3dc4785819d12363d1413e86c51e724da431e891f124100b60068f791e1a023c7c880fd0bde088c41f88c91016089441b887f033a02cc48d8f470d8a14a421c85770ae61dc4aaf40139e3a00347a680110be65dd4213841b001e11c423384551efe00b42f782f3044620dc41e887f11ee004c7b48f671eca1c7404793e90b8e172421d94870aaa1b52009c02d026a3dea008c00f08ea3bda007c017119a003c00988e90022042a009c00f119a015c03280171ef23bdc22c8f6d217e0772007caa7001a54d40078011215e42cc854907913364022007c00f043e2334025400f80220194a9a821f015217cc1f8800f0026005c02c809f0be60034736883510c2241c343831f155e0d4404e916e813f005c054900c80b3087c02b8549013e01640ab40a9aa6a0194006938908360354ba9825b005217a410f8a95119620e43fb950d0b82455438e91b0802317cc1f880110026021c05495132a06129c06680bc8153021c2f983f1002600443f2865f0d4a10043f8875d1d01028e21088ec813f027c22c8ff71f3605bc801409fa37a40d40b791b881271d1438f906701a101ae31e8d572aa101a6a008bd1062d013e0a9814901f224ac1438a2329a600f402740599b820162031c11f1dca1302019c0e1041a228445e80332a9d013628b9656807f01ac049803f00e2027a01fc03f18461a5c5f48a69142e018c035806903fa26044c28a3513e6549443a887b116224540268c190a2e16aa026c7d507825c34a0e87410df6179ca8686030d92239c3fb87f311b61d3446b868103a500fe34b8be900d601a453480190eda4d1458e803f146a27cc3ed849110ea22c448a85ab0a2e3064b86941d0e8251c414a804c807f147401f409397d201ac5348a17003230743f0809308de001c49d86870d0a04dcbaf85b1182a034c9f280f5003a1222049cc1d17d229a4049846f1469024e035893b026e28ba048c00d001501de0e280ae80bf13340654055842208548354035a1563c7480490b3215e04ec828400d810e003402f9388801b11c402f803527aa076c06a8055031a028c35281d90fda5cd433386610cd2006423383ef10d64da4006807706fa33e40428e0a80ef27fc3418ee080ab1a9401a97350cce19a43f680550e761ed202ac0352e6a1fb4352805505564f540ec80792566504c333805f01aa398c233977507de256c008809106fa01dc3f88c5b00d6042a048c66906761d8c52c96ed015240a4715844480bf017c2f980350122229c2c29550812318f401a80a50be64acc28e80190fda0dfc1be89ff01224a840498585061e089a049c5f307e220d400780ab1c2d024631e85f308e24c8c0a5874f226a061a02fc08700be00d405284710be64c8c097851d06fa0dfc3f686a50e9e0cc418e405f806a029428e837d06fe021c3f685f32566035400c93d500be076c35282ab031a068411e80cd0f6226b2043c0d5056900d606a82b5006a4acc03c804a80ab07c43b381a10485012e9f0830f29a60a0201ac12925661a5c02a80871fba00d427383490096019c250404b85aa3de485691d11bd617a441c87f700ca474404a804a806b04a4959803508ea4e8a025d50d235900d604980871fba4acc0488f1d0cce198433486a50d4e035400c82750a4e00d402592690329024604380910a4e024e3348129016211d40e182e8812319a40438fdd0d4a1a9c06a94d30e6a012c0ca8287028e49a401a8ef6809701541ba8669010e139c06a834914223ec40488fbd01264f943e9804b14c1024e5378bef19fe2f32048c66900aa021c2738fb101aa0e7435287670e960dd41a486470a362eb409e8a6f17de336448887d5097e14d2043d2b329a631fc02a808700f21c5c16a812925661a5c048805700ce3de485691d10846137a048c055010e534c09486a72566006433486610cce3b4418881c305d24e8a043c1292566021c4d080071c4e31e403390ab00ae11d4b854087a5660df40488bc52156021c8c44091855601e42f886a50d4e0354217814704d219d431c86ff1cce092a043ce632e15015609486a50d4e4acc06a8093010e05040488bc523923ddc03380dd01d6041402a409182821a943538cc70c0e1ccc04889868283024c09492b309ce053431a814129a6)))) (q (q (ReplayFast.packedGroup 6 0x8e4174911a80d7070c8fe8f070d5a4b8202ec00d00d60c6c055805d085a024a02ec07701560034035831b0112002c213800f001a036411c800d178200445da8b2d01da45940b2805c815701dc050800d00d60c6c0448023006e037400840a1804600347d240778ce611d4735406b801a028403580a101aa00642f9800d062a03dcb9b82810c7a0a7c03b40a1803217cc00686a501420c5439c40a1801a0c5432f8076812f008c7d2408b801a19a42d180450015022600682d901160b5404482a901ee0512045c01905aa003435286a70112181c04586871c21022e35386a505aa0d5a044c00d20cd01ae18a82a8800b179c25b81090d5e096c17e974d040a00140a7883710721f3c0b08719113e1fdcbcf84990c4e1d4426585ff039101a632b8a9880c7196479440458d22003a012c0370062004c012879b25660e4426040338b0a011400b9762804b17cc012803326450096959801d004a0034031842d0155018e020801d2a6e009402a800d00a2002a02ac0d5001a0ad495080a080a3003421394d30be64c8c163802501aa54dc00c804100a20ad433081110a423c1c1778b9f1b8e4da40ca4051a9a617cc991800d01b233f2012c5f3001a106c99781392a764a5c028806b085a109c05687390e2e1cc439b882f0dba01a474e89ad21f61a5c2fe800d20e60154140886101163fa41ef812b00c63e9c857909520d600942e08049021a1fd2031c28703d63fba028d32f006703546df401d803a0354019932f1b7e00fc0354033803a003409080072a6e00343a28b6f214e00fa00ec01d061a00cc031401d802a002c8a4801d0066463c00a8f5b0836109c8c69177256642240148135232217dc058401d8066014400e822b06260484003401d80a2452400e8041023e02242604051861a0142031c4c100b6065c40d40518082130408f805b003e21b43bd40338066463c8c685e50fc61c5c00a8f5b08364acc844802900c610bc04b80af21b2091402840afadca130402d82d5003e064a028c7e30c2201449048e151c9e1cfa04bd189231a452440c97ef04a617e490490d880c7005420d8041084e1c5c8c68f5b22ee180c844802927d213040748119103500ce01984e70a3a3ec2019c0151eb64acc8448029231e17b4019805b001500ce8c68717002a3d6c0779395091a29d461c9177084e46242808c22802700c420d80370eda00cc031842d084e004c7ad918d22ee00fc8c780af0bee02c438b9297231a17948bb8f5b1ff623bc420860307b61db48448211005259fc32882d5012d02c63018e8329a21bb4898918705aa0c441899149211200a4b3f81eb0236028a01fd18d084e45dc30183db085a3d6c20d803f2566026e2168f5b29a63f64012800d2292109c8bb918d0836422409a80ad232100fea9a85f3001a463438b803f211207ac16a80bb20e500fe38b800d231a4a5ca1b80d9232244c433785e7042a1ac43179328802700c403180330eda004c01f809b0be654d4a6980b101b255440ee40b1a9a65ccc2f9803f0a3a146c213876d003204e494b87310e6e500474e86ff0e721efc31a89a30dba61143b680b31bba29649b480b081671db462e81e51dc60c3c1c740b18eda33441da8278813700cc03180130062147438b8427085a139c3b6841b024602f436385f7265e026c05d81451f9e2ddc06b8125073a1f4c261409b817a0b5418988150512475c7be8783235d00fe006873b0179004e019876d0026003405e83110dd9004e0318037006200cc9598427085a1db420d809b2a6a03540568013056a02c4003803f01921b2c8b240b18d4a1a9c3b685a1062e28a2056c5f30dd202b4a8f409b8eda02f446f88150bee3a0ca6882eb0512475c7be91af227a4714014811c80c700cc01b80310136018c05880af252e0a2440a40b18136018c057929701620c4409884c08163005400540af817a062c8c8409b801a1db4055806b8be654ec03586b70d6a18d4252406ba52e006484f8281001a01aa031c76d231e473405e85f700c642c405783110616237c05886e901365284bc3819481375bcc8e982e9239a474c8e284ad231e050c0b5809b1ef902c605e830b227a0b542fb91d3239a1db435c86dd238a12b46ee92e32f1201f40a18117098a0d740b840af817a17dc3b686f1015e1aec16f913c815f17dc8e9876d0c561bb437891c52de612b464e8a4f0ad25e2459a4063a31e4a5c05e403380c64acca9b80190eda13040208473277e06e42e885950b260e54a3c80332a462b543d7904f0a8d018e0318030812f17dc37686f10e2e1aac9944063885a54dc04c90708063010478c95932d6e5a440588031016602f2018c03700825a44ac996b701660104b4896b709820104b4896b7012e047c02096b723ae564cb4892251e3203a4bba85d10062018c4608f7d052613a48764097815e564c02096b71e321e6c05896912eea17442e78289023e00c4988809710da030c26980b7180502c678c80412d2203a4bba85d12d6e00547ad918d2112463c6f58837243209fc88480b11fb2018c46082931d1a4362058c28b231d02be78c80af015500c607f803080b7003408f805b098102be0068f19256602bc0588007178a032c71340bd8eee0302058c00d1e3242346f480af256602c405e80c7019742ac14491cc818f01041f785d31e32031c06d862b25c2) (q (ReplayFast.packedGroup 6 0x87c079400ba56600640108273006e00ac01180ef0016139c07980d501f6005c04c8b8b023e0aac016984b0526106c21383e10076006c871807310024864017816500f6400418f8315074e37e4741402fa0763a34807402d8042002c00b846925660aac917809901aa00f400c8037005603bc9e88cab005a3c3481e903b201240e481f81a90e3a1dcc819800705ce056c454402d807a008400593d10526005c95980fb1716006401b803b063e01ea00cc00f0013040400480fb057250d2004c00f006200640108008805700ac03a90fd005a41e413d9148805b117c015d2b322c641e414491488037006c010c0ff0b1203ca00dd2b31e3a005606a8f4b1ef9004e92f8fa08023612c08f4009903621b405a800900d9001601180370085000e95980050006475c1e690ae800b000c15592b3003600141448011045e0072008d2b3055600440018023038200f401b801b000a0a24009868b0526008434b816928461154239902921b200548c1918b1eb618c442181e71c5604540729190803b047c14d90d88027001400d805f0062004c144801c804f0c44098401b801e4acc00d9009004e41e401c8003121a008c015811f1476040c10e975d06a100ae959801b2012009c83c80031432047c01c8003121a008c081821d122d009e00f881a80374acc01181230036009c01e847329aa005c0469565042642ac02c8034804f006c09192b308e6535400b805080374acc8568027000617dc00d86b9030e5e3a00dd2b3215a001401181c12146115c31880370036000c0108697215200ac40a865c805723c4479889f0fee377c6f840278036001400192b30042008c34b90b30ee60704851863108ae009c32e90a903c623c2013c7730c62115c32e803711e61fdca8697ab0b824254828871b138242aa00dc00500064acc010943300461a5c20d801b004e3c7421181c1006242ac851900900ca1a347f2863108aa42b485987730cba23c444f852b2152133470e85d31739009e00d841b0459006e20d80052566000c4869433004602dc84a81c100c21074c0c90ab00f2005ca54868d005a41e400d90b3215a5804a0987730e3a366c5228dd102f2557a002d2b3000642c4001890d0046087c01b80490056458c013802f1efa00a4002903d0062004c020801d084e130420a811f05d646bc08180a32b5a08740624005800600bc7be80270092087c002804521d900be01380030056458c024821f004610b4a5480830062399454a898d21d9009e001802b22c6012401b85e900461a5c20d8031207a00bc0138f7d2952020c8ed826121d9009e0078003083600c481e8027009100ae0078003007e106c018903d009201e47be80278056009c876403f800601e47be821f004600fc876804500b640f2024c00f000600dc02480070a5a0aaa024c003006e473438b871b23b65354b9a89a0807f087c054400580060084858800523b6018404781230d2e00fc8d780492a1a51cc47791631082057c1728dea807f109c7f2800e800b000c030808f1d92139c34b849710721fdca8691af000a27048e2402b80c2023c20d944330aa471404c8fe523a605bc8ed40278006018404780270d2e1814022841b288602647f291d323b60bf40b7803f238a1c5c01584cd06e501160018061011e009c34b820b05ee463a010c5e9013d006e3f48f6a8023000c260400fa566130404380038006013c0874003809e0064006800f002217c400d8d570cc25dbc00d800f0032003400885f11aae1984a6580028037003c0068097001e004400d86690be2013cbb7401b80221a9c35284768023003c00687450e3e00dc003400f9fba000e007841b009e1a5c006800b0d4e1a942f9808b1cc64acc02294b52eea017403f8f910b4226b42fe80951c8a094405b801b19c617bc067801120760594178819d097e000c24b401b809e11dc38580210109003e027800d00164acc02a801b00ae003ca9a803700ce04bc8af903923a246b47bc90ad1ada0bc40514055801a002c27392b30046022c022807f142601543b5941305b901565fc80d3180608d45f187d52741013e02784270d4e1a94027800d00d601142f9977508ea0b9c02a92b3015616844d6860d05da0a02035c06b009e0114233812680d7109c0274055809e19a40324051863e058a027c04f0142006c006816d0015013e05080190812013c35287c2809f013c7f98090809f028400d9513001a283c84f80f1001a028400d9513141e427c0b1403f8bd2414a00dc01b001a198400c8d57084e0364333971700e21fa423a8669006e1a9431a860721f64acc0108051007d0086959805d05020a6c5d4401b8cd202b43348021085a006c959803707c611c402a809a804311d42388669058e1984333802300320294010801b26d2162400a804f14b24dfc8fe817b0ec24bc2027c2c726d200343a38a950386017457e9265009d008600d8015085a10a42c48669015a1a9c352847508e219843338019001a00dc6e58a29032a070c03591a100fa020200dc6a70d4a006c3308667004211d4238800d0016109c00c806b11210086959800d0cd202b400d847102660f240038dcb0241006e35284710cd20b1c35380e3135a4da41f184750cc20064006800b2566109c00d807726fe3174448849d20d2061407380208037247c13b870f0036129c0c84077801a) (ReplayFast.packedGroup 4 0x2c006800500424acc85882ab01be00240318b8b2e0e4222004c00b001a000495990b1000a195c32c8023001242bc26a93bb17ed00261558021091e002c0068001256642c40028657004600cc6848473009a0e12000c2ab0042000410f8005002a00249f0861f00250026005800d043e0aac008802900120b5400085ed044620dc90c828905260074746918c802b0044155800905aa000410f800b001a03bcb5a82890039004e14d8f1a8023008400a40098016002410f800d00460042004c0190012002c00980b90042002c10f93e1000200640538349000a008c52d8217085602fc9dd8b11177604fc5da4013843e00849f0801321d600847bd80470032002481d86c7043e09cc00085ed00160d2400280ef002e088cb5a806f106e059c90c91cb0e760de406883211f1a08ca00bc09d2075004e00d821f00424f84009800105124362009c019020203ec10f8021001209cc00080ef002e5ad4009832100a60b9200bc01908363f92000c00b001a000400c82d5049a0026098800a80030064005800d0002002481e4001801600340108f7d0052023c8eb85e9044620fc40380ef002e47340b384230001005e005800d00423df4014808f23ae17a41118837243203bc10f8f2f0032002c00680211efa005c213846912b60aacaa290ec8033))) (q (ReplayFast.packedGroup 2 0x2a008c00100423c74077804700e6200490c8e8d215d001e959800680130084008800a800f001400387d70016003400090b100120d240108a610556196432b80df17ca2fd45c593bb2c6a2c5c5f7957b119e209c5f48563265604b40e7930a8013002c1a480090b5226849f24011801e009c13940098002) (q (ReplayFast.packedGroup 1 0x9400f8dcb2111001695982ab05260004007801320a2004420d800b001a42c40108f1d000e0d2400290af08460e9c0348fe50d1a1e6a009d2b30096) (ReplayFast.packedGroup 0 0x182b5006e003c00080212566002c00282730012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34909 : (runProg 6 (evenMask 217) (s34909,get4 s34909 0) p34909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z7034 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R Z4747 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1789,(R Z5275 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2596 49),(R Z6058 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3644,(R Z7235 u116 116),(R Z189 u76 76)⟩,⟨(R u22 Z1084 22),(R Z4969 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2024 u104 104),(R Z5544 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2820 63),(R (R Z6468 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3830,(R Z7431 u116 116),(R u88 Z393 88)⟩,⟨Z1316,(R Z5049 u76 76),Z1316,Z1316⟩,⟨Z2255,Z5700,Z2255,Z2255⟩,⟨(R u63 Z3037 63),Z6731,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4225 u84 84) u106 106),(R Z7704 u94 94),(R u15 Z634 15)⟩,⟨Z1447,(R Z5165 u106 106),Z1447,Z1447⟩,⟨Z2383,Z5812,Z2383,Z2383⟩,⟨Z3201,Z6874,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3437,(R (R Z7111 u40 40) u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u22 Z875 22),Z4822,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1828,(R (R Z5296 u84 84) u106 106),Z1828,Z1828⟩,⟨Z2667,(R (R Z6144 u40 40) u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z7264,(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R Z4990 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2128,(R Z5570 u106 106),Z2128,Z2128⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6528 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3868,(R (R Z7473 u40 40) u104 104),Z455⟩,⟨Z1341,(R Z5068 u84 84),Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5733 u96 96) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3089,Z6760,Z3089,Z3089⟩⟩,⟨⟨Z691,Z4414,(R Z7728 u94 94),Z691⟩,⟨(R u22 Z1505 22),Z5191,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z6904,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3496,Z7158,(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z964 u84 84),Z4899,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,(R Z5424 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2743 113),(R Z6222 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z291,Z3739,Z7288,Z291⟩,⟨Z1264,(R (R Z5011 u76 76) u96 96),Z1264,Z1264⟩,⟨(R Z2157 u34 34),(R (R Z5601 u96 96) u106 106),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2955 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4006 u96 96),Z7625,(R Z506 u76 76)⟩,⟨Z1389,(R Z5120 u106 106),Z1389,Z1389⟩,⟨Z2343,(R Z5754 u106 106),Z2343,Z2343⟩,⟨(R Z3119 u116 116),(R Z6790 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4526 u96 96) u106 106),(R (R Z7818 u40 40) u104 104),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5234 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z5857,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6941,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z7198,Z141⟩,⟨(R Z995 u24 24),(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1948 u40 40),(R Z5521 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2782,(R (R Z6323 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z335 79),Z3771,(R Z7351 u94 94),(R u79 Z335 79)⟩,⟨Z1294,(R Z5030 u76 76),Z1294,Z1294⟩,⟨Z2238,(R Z5654 u96 96),Z2238,Z2238⟩,⟨Z3002,Z6696,Z3002,Z3002⟩⟩,⟨⟨Z567,(R Z4162 u106 106),(R (R (R Z7670 u40 40) u104 104) u116 116),Z567⟩,⟨Z1406,(R Z5146 u96 96),Z1406,Z1406⟩,⟨Z2360,Z5785,Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4678,Z7836,(R u79 Z747 79)⟩,⟨(R u98 Z1750 98),(R Z5257 u84 84),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z5980,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3274 63),(R Z6990 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R (R Z7046 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),Z4758,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,(R Z5279 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2632 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3654,(R (R (R Z7241 u40 40) u94 94) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u22 Z1094 22),(R Z4975 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2029,Z5554,Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6480,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3843,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1323,(R Z5053 u76 76),Z1323,Z1323⟩,⟨Z2259,Z5707,Z2259,Z2259⟩,⟨(R u127 Z3051 127),(R Z6737 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4238 u84 84),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u79 Z648 79)⟩,⟨Z1471,(R Z5172 u106 106),Z1471,Z1471⟩,⟨Z2390,(R Z5817 u106 106),Z2390,Z2390⟩,⟨Z3209,Z6879,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4857 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u98 Z1848 98),(R Z5301 u84 84),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2671,Z6176,Z2671,Z2671⟩⟩,⟨⟨Z256,Z3708,(R (R Z7272 u40 40) u104 104),Z256⟩,⟨(R u88 Z1218 88),(R Z4998 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z5577,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6580,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z470,Z3876,(R Z7567 u94 94),Z470⟩,⟨Z1364,(R Z5072 u84 84),Z1364,Z1364⟩,⟨Z2295,(R (R Z5737 u96 96) u106 106),Z2295,Z2295⟩,⟨Z3094,Z6764,Z3094,Z3094⟩⟩,⟨⟨Z696,Z4466,(R Z7732 u94 94),Z696⟩,⟨(R u22 Z1509 22),(R Z5222 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2454,(R Z5844 u106 106),Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z6911,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7166,(R u1 Z92 1)⟩,⟨Z969,(R Z4909 u76 76),Z969,Z969⟩,⟨Z1912,(R (R Z5457 u96 96) u106 106),Z1912,Z1912⟩,⟨Z2755,Z6248,Z2755,Z2755⟩⟩,⟨⟨(R Z297 u86 86),Z3747,Z7292,(R Z297 u86 86)⟩,⟨Z1273,(R Z5016 u76 76),Z1273,Z1273⟩,⟨Z2212,(R Z5610 u106 106),Z2212,Z2212⟩,⟨Z2966,(R (R Z6645 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R Z510 u106 106),Z4046,(R (R (R Z7636 u40 40) u94 94) u104 104),(R Z510 u106 106)⟩,⟨Z1394,(R Z5131 u106 106),Z1394,Z1394⟩,⟨Z2348,(R Z5761 u106 106),Z2348,Z2348⟩,⟨(R Z3123 u116 116),(R Z6818 u94 94),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4542 u96 96),(R (R Z7823 u40 40) u104 104),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5239 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z5865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6971 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z159,Z3591,(R Z7216 u94 94),Z159⟩,⟨(R u22 Z1032 22),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u98 Z1957 98),Z5527,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2793,Z6416,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z344 79),Z3794,(R (R Z7379 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1298,(R (R Z5036 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2243,(R Z5660 u96 96),Z2243,Z2243⟩,⟨(R Z3012 u106 106),Z6714,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z581,Z4178,(R Z7679 u116 116),Z581⟩,⟨Z1410,(R Z5150 u106 106),Z1410,Z1410⟩,⟨Z2364,Z5792,Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R Z6853 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4710,Z7845,(R u79 Z751 79)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R (R Z5261 u84 84) u96 96) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u49 Z2545 49),(R Z5988 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z7070,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4773 u84 84) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u97 97),(R Z5283 u84 84),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2636 113),Z6094,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3671,(R Z7246 u94 94),(R u1 Z213 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z4980 u76 76) u96 96),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2095,Z5558,Z2095,Z2095⟩,⟨(R u127 Z2849 127),(R Z6500 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R Z7442 u94 94),(R u65 Z437 65)⟩,⟨Z1330,(R Z5059 u84 84),Z1330,Z1330⟩,⟨Z2263,(R (R Z5718 u96 96) u106 106),Z2263,Z2263⟩,⟨(R u127 Z3062 127),(R Z6745 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4322,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),(R Z5176 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2397 u106 106),(R Z5822 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3220,Z6884,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,(R Z7127 u94 94),(R u65 Z62 65)⟩,⟨Z922,(R Z4884 u106 106),Z922,Z922⟩,⟨Z1871,(R Z5305 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6190 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3719,(R (R Z7276 u40 40) u104 104),(R u22 Z267 22)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5003 u76 76) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2140,Z5582,Z2140,Z2140⟩,⟨(R u49 Z2921 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z478,Z3881,(R (R (R Z7581 u40 40) u94 94) u104 104),Z478⟩,⟨Z1371,Z5105,Z1371,Z1371⟩,⟨Z2319,(R Z5745 u96 96),Z2319,Z2319⟩,⟨Z3100,Z6775,Z3100,Z3100⟩⟩,⟨⟨Z706,(R Z4486 u106 106),(R (R Z7781 u40 40) u104 104),Z706⟩,⟨Z1513,(R Z5226 u84 84),Z1513,Z1513⟩,⟨(R Z2478 u40 40),(R Z5848 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),Z6915,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,(R (R Z7181 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z978,(R (R Z4914 u76 76) u106 106),Z978,Z978⟩,⟨(R Z1922 u97 97),(R Z5488 u106 106),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u22 Z2762 22),(R (R Z6268 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3760,Z7334,(R u15 Z308 15)⟩,⟨Z1286,(R Z5021 u76 76),Z1286,Z1286⟩,⟨Z2219,(R Z5632 u106 106),Z2219,Z2219⟩,⟨Z2984,(R (R Z6652 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z519 15),(R Z4106 u76 76),(R Z7641 u94 94),(R u15 Z519 15)⟩,⟨Z1398,Z5137,Z1398,Z1398⟩,⟨Z2352,(R Z5771 u106 106),Z2352,Z2352⟩,⟨(R u63 Z3127 63),Z6825,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4649 u106 106),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z5245 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),Z5871,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6979 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z163,Z3614,(R Z7224 u116 116),Z163⟩,⟨(R Z1070 u86 86),(R (R Z4934 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u98 Z1967 98),(R Z5532 u96 96),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2802 u86 86),Z6436,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3810,Z7390,(R Z374 u24 24)⟩,⟨Z1302,(R (R Z5040 u76 76) u106 106),Z1302,Z1302⟩,⟨Z2247,Z5668,Z2247,Z2247⟩,⟨(R Z3016 u106 106),(R Z6720 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z588,(R Z4198 u84 84),Z7684,Z588⟩,⟨Z1414,Z5157,Z1414,Z1414⟩,⟨Z2368,(R Z5799 u106 106),Z2368,Z2368⟩,⟨Z3189,Z6859,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z757 79),(R Z4733 u76 76),(R Z7852 u116 116),(R u79 Z757 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R Z5265 u84 84) u96 96),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u113 Z2572 113),Z6008,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,(R (R Z7020 u40 40) u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R Z7096 u94 94),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4780 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1817 u97 97),(R (R Z5292 u84 84) u106 106),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2658,Z6124,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z227 65),Z3680,Z7260,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z4985 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,(R Z5566 u106 106),Z2107,Z2107⟩,⟨(R Z2880 u40 40),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R (R Z7469 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R Z1337 u94 94),(R Z5063 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2274,(R Z5724 u96 96),Z2274,Z2274⟩,⟨Z3073,(R Z6753 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z676,Z4374,(R (R Z7724 u94 94) u116 116),Z676⟩,⟨Z1501,Z5183,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5834,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u94 94),Z6896,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R (R Z7154 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z941,Z4890,Z941,Z941⟩,⟨Z1893,(R Z5309 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2731 113),(R (R Z6207 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z282,Z3726,(R Z7284 u116 116),Z282⟩,⟨Z1236,(R (R Z5007 u76 76) u96 96),Z1236,Z1236⟩,⟨Z2148,Z5586,Z2148,Z2148⟩,⟨(R u113 Z2946 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,Z3886,(R (R Z7612 u40 40) u104 104),Z484⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨Z2329,(R Z5749 u96 96),Z2329,Z2329⟩,⟨Z3110,Z6785,Z3110,Z3110⟩⟩,⟨⟨Z715,Z4510,(R Z7805 u116 116),Z715⟩,⟨(R u22 Z1517 22),(R Z5230 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2501 u104 104),(R Z5852 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3253 127),(R Z6929 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,Z7190,(R u65 Z128 65)⟩,⟨Z985,(R Z4920 u76 76),Z985,Z985⟩,⟨Z1933,(R Z5493 u106 106),Z1933,Z1933⟩,⟨(R u22 Z2769 22),Z6292,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u15 Z320 15)⟩,⟨Z1290,(R Z5026 u76 76),Z1290,Z1290⟩,⟨Z2230,Z5639,Z2230,Z2230⟩,⟨Z2990,Z6672,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z555 79),Z4142,(R Z7657 u116 116),(R u79 Z555 79)⟩,⟨Z1402,(R (R Z5141 u96 96) u106 106),Z1402,Z1402⟩,⟨Z2356,Z5777,Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R Z6831 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4654 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2531 113),Z5960,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z167,Z3618,(R (R Z7231 u40 40) u104 104),Z167⟩,⟨Z1075,(R (R Z4959 u76 76) u106 106),Z1075,Z1075⟩,⟨(R Z1974 u104 104),(R Z5537 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2806,Z6460,Z2806,Z2806⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3826,(R Z7412 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R Z5044 u76 76),Z1306,Z1306⟩,⟨Z2251,(R Z5692 u106 106),Z2251,Z2251⟩,⟨(R u63 Z3023 63),Z6726,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z618,(R (R Z4210 u84 84) u96 96),(R Z7699 u94 94),Z618⟩,⟨(R (R Z1443 u76 76) u96 96),Z5161,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2376,Z5805,Z2376,Z2376⟩,⟨Z3197,(R (R Z6865 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z761 15),(R Z4742 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1783,(R Z5269 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2576 113),Z6036,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z7027,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7035 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4749 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,(R Z5276 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2597 49),(R Z6060 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3645,Z7236,(R Z190 u84 84)⟩,⟨(R u22 Z1085 22),(R Z4970 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2025 u104 104),Z5547,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),Z6472,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3831,Z7432,(R u88 Z396 88)⟩,⟨Z1317,(R Z5050 u76 76),Z1317,Z1317⟩,⟨Z2256,Z5702,Z2256,Z2256⟩,⟨(R u127 Z3045 127),Z6732,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4226 u84 84) u106 106),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z645 79)⟩,⟨Z1465,Z5166,Z1465,Z1465⟩,⟨Z2384,Z5813,Z2384,Z2384⟩,⟨Z3202,(R Z6875 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z7114,Z35⟩,⟨Z888,Z4824,Z888,Z888⟩,⟨Z1838,(R (R Z5297 u84 84) u106 106),Z1838,Z1838⟩,⟨Z2668,Z6152,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z239 65),Z3703,(R (R Z7265 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R (R Z4991 u76 76) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5571 u106 106),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6532 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3873,Z7481,Z459⟩,⟨Z1343,(R Z5069 u84 84),Z1343,Z1343⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5734 u96 96) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3091,(R Z6761 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z693,(R Z4426 u96 96),(R Z7729 u94 94),Z693⟩,⟨Z1506,(R Z5208 u84 84),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5841 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z6905,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3498,Z7159,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z965 u84 84),Z4900,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,Z5429,Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z6228,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3741,Z7289,(R Z294 u86 86)⟩,⟨Z1265,(R Z5012 u76 76),Z1265,Z1265⟩,⟨(R Z2162 u34 34),(R Z5605 u96 96),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2956 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4014,Z7626,(R (R Z507 u76 76) u106 106)⟩,⟨Z1390,(R Z5127 u96 96),Z1390,Z1390⟩,⟨Z2344,Z5758,Z2344,Z2344⟩,⟨Z3120,Z6791,Z3120,Z3120⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4527 u96 96) u106 106),(R (R Z7819 u40 40) u104 104),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5236 u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z5858,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6942,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z146,Z3575,(R Z7199 u116 116),Z146⟩,⟨(R Z996 u24 24),(R (R Z4927 u76 76) u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1949 u34 34),Z5523,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2787,Z6336,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R (R Z7363 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1295,(R Z5031 u76 76),Z1295,Z1295⟩,⟨Z2240,(R Z5655 u96 96),Z2240,Z2240⟩,⟨Z3004,Z6700,Z3004,Z3004⟩⟩,⟨⟨Z569,Z4166,(R (R Z7671 u40 40) u104 104),Z569⟩,⟨Z1407,(R Z5147 u96 96),Z1407,Z1407⟩,⟨Z2361,Z5786,Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z6837 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4694,Z7839,(R u79 Z748 79)⟩,⟨(R u98 Z1751 98),(R (R Z5258 u84 84) u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2541,Z5982,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z6991 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7048,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4759,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1800,(R Z5280 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2633 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3661,(R Z7243 u94 94),Z194⟩,⟨(R u22 Z1095 22),(R Z4976 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2083,Z5555,Z2083,Z2083⟩,⟨(R u127 Z2841 127),(R Z6482 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3847,(R Z7439 u94 94),(R u1 Z424 1)⟩,⟨Z1324,(R Z5054 u76 76),Z1324,Z1324⟩,⟨Z2260,(R (R Z5710 u96 96) u106 106),Z2260,Z2260⟩,⟨(R u127 Z3056 127),Z6740,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4242 u84 84),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 Z656 79)⟩,⟨Z1490,(R Z5173 u106 106),Z1490,Z1490⟩,⟨Z2394,(R Z5818 u106 106),Z2394,Z2394⟩,⟨Z3211,(R Z6881 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z7123 u94 94),(R u1 Z40 1)⟩,⟨(R Z914 u84 84),Z4859,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1853,(R Z5302 u84 84),Z1853,Z1853⟩,⟨Z2672,Z6184,Z2672,Z2672⟩⟩,⟨⟨(R u22 Z261 22),Z3713,(R (R Z7273 u40 40) u104 104),(R u22 Z261 22)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5000 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2135 u97 97),Z5579,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2912,Z6584,Z2912,Z2912⟩⟩,⟨⟨Z471,Z3878,(R (R Z7571 u40 40) u104 104),Z471⟩,⟨Z1366,(R Z5095 u106 106),Z1366,Z1366⟩,⟨Z2300,(R Z5739 u96 96),Z2300,Z2300⟩,⟨Z3095,(R Z6768 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z697,(R Z4470 u96 96),(R (R Z7777 u40 40) u104 104),Z697⟩,⟨Z1510,(R Z5223 u84 84),Z1510,Z1510⟩,⟨(R Z2475 u40 40),(R Z5845 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3241 63),Z6912,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,Z7173,(R u1 Z104 1)⟩,⟨Z972,(R (R Z4910 u76 76) u96 96),Z972,Z972⟩,⟨(R Z1918 u97 97),(R Z5466 u106 106),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2756,(R Z6252 u94 94),Z2756,Z2756⟩⟩,⟨⟨(R Z298 u86 86),Z3756,(R Z7296 u94 94),(R Z298 u86 86)⟩,⟨Z1282,(R Z5017 u76 76),Z1282,Z1282⟩,⟨Z2214,(R Z5618 u106 106),Z2214,Z2214⟩,⟨Z2977,(R (R Z6647 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4050 u76 76),(R Z7637 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1395,Z5134,Z1395,Z1395⟩,⟨Z2349,(R Z5768 u106 106),Z2349,Z2349⟩,⟨Z3124,Z6820,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R Z4550 u96 96),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5240 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z5868,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z160,Z3594,(R (R Z7220 u40 40) u104 104),Z160⟩,⟨Z1063,(R (R Z4931 u76 76) u84 84),Z1063,Z1063⟩,⟨Z1958,Z5528,Z1958,Z1958⟩,⟨Z2796,(R (R Z6424 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z346 79),Z3797,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u79 Z346 79)⟩,⟨Z1299,(R (R Z5037 u76 76) u106 106),Z1299,Z1299⟩,⟨Z2244,(R Z5661 u96 96),Z2244,Z2244⟩,⟨Z3013,Z6715,Z3013,Z3013⟩⟩,⟨⟨Z585,Z4182,Z7680,Z585⟩,⟨Z1411,Z5152,Z1411,Z1411⟩,⟨Z2365,(R Z5796 u106 106),Z2365,Z2365⟩,⟨Z3175,Z6854,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),Z4714,(R Z7846 u116 116),(R u79 Z753 79)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R Z5262 u84 84) u96 96),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R Z7071 u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4774 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u97 97),(R Z5284 u84 84),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2645 u116 116),Z6100,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R Z7247 u94 94),(R u65 Z221 65)⟩,⟨Z1129,(R Z4981 u76 76),Z1129,Z1129⟩,⟨Z2096,(R Z5559 u106 106),Z2096,Z2096⟩,⟨(R u127 Z2850 127),(R Z6504 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R Z7443 u94 94),(R u65 Z440 65)⟩,⟨Z1334,(R Z5060 u84 84),Z1334,Z1334⟩,⟨Z2264,(R Z5720 u96 96),Z2264,Z2264⟩,⟨(R u127 Z3063 127),Z6746,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4326 u96 96),(R Z7718 u94 94),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R Z5177 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2399 u106 106),Z5824,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3224,Z6889,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,(R (R Z7138 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z938,(R Z4885 u106 106),Z938,Z938⟩,⟨Z1873,(R Z5306 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R Z6192 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z269,Z3722,(R (R Z7277 u40 40) u104 104),Z269⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5004 u76 76) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2142,Z5583,Z2142,Z2142⟩,⟨(R u49 Z2932 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z480,Z3882,(R Z7583 u94 94),Z480⟩,⟨Z1375,Z5106,Z1375,Z1375⟩,⟨Z2321,(R Z5746 u96 96),Z2321,Z2321⟩,⟨Z3101,Z6777,Z3101,Z3101⟩⟩,⟨⟨Z708,Z4494,(R Z7794 u116 116),Z708⟩,⟨(R u22 Z1514 22),(R Z5227 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2479 u40 40),(R Z5849 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),Z6917,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7183,(R u65 Z118 65)⟩,⟨Z979,(R Z4916 u76 76),Z979,Z979⟩,⟨(R Z1923 u97 97),(R Z5489 u106 106),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u22 Z2766 22),Z6272,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,(R (R Z7336 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1287,(R (R Z5022 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2224,(R Z5634 u106 106),Z2224,Z2224⟩,⟨Z2986,Z6656,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R Z4122 u84 84),(R Z7642 u94 94),(R u15 Z531 15)⟩,⟨Z1399,(R Z5138 u96 96),Z1399,Z1399⟩,⟨Z2353,(R Z5772 u106 106),Z2353,Z2353⟩,⟨(R u63 Z3128 63),Z6827,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4650 u106 106),(R (R Z7828 u40 40) u104 104),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R Z5246 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),Z5872,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6980,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z164,Z3615,Z7226,Z164⟩,⟨(R Z1071 u86 86),(R (R Z4935 u76 76) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u98 Z1968 98),(R Z5533 u96 96),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2803 u86 86),Z6444,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3811,(R Z7392 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R (R Z5041 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2248,(R Z5689 u106 106),Z2248,Z2248⟩,⟨(R Z3017 u106 106),Z6722,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z589,(R Z4202 u84 84),(R Z7685 u116 116),Z589⟩,⟨Z1415,(R Z5158 u106 106),Z1415,Z1415⟩,⟨Z2370,(R Z5800 u106 106),Z2370,Z2370⟩,⟨Z3194,Z6861,Z3194,Z3194⟩⟩,⟨⟨Z758,(R (R Z4734 u76 76) u84 84),Z758,Z758⟩,⟨Z1765,(R (R Z5266 u84 84) u96 96),Z1765,Z1765⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6012,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3318,(R (R Z7021 u40 40) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R (R Z7100 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4782 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R (R Z5293 u84 84) u106 106),Z1818,Z1818⟩,⟨Z2664,(R Z6128 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3682,Z7261,(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R Z4987 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2108,(R Z5567 u106 106),Z2108,Z2108⟩,⟨(R Z2881 u24 24),(R Z6512 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R (R Z7470 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1338,(R Z5064 u84 84),Z1338,Z1338⟩,⟨Z2276,(R (R Z5725 u96 96) u106 106),Z2276,Z2276⟩,⟨Z3085,Z6755,Z3085,Z3085⟩⟩,⟨⟨Z688,(R Z4378 u96 96),(R Z7725 u94 94),Z688⟩,⟨(R u22 Z1502 22),Z5186,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5837,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u94 94),(R Z6898 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u65 Z67 65)⟩,⟨Z960,Z4892,Z960,Z960⟩,⟨Z1896,(R Z5310 u84 84),Z1896,Z1896⟩,⟨(R u113 Z2732 113),(R (R Z6208 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z284,Z3730,Z7285,Z284⟩,⟨Z1259,(R (R Z5008 u76 76) u96 96),Z1259,Z1259⟩,⟨Z2149,Z5594,Z2149,Z2149⟩,⟨(R u113 Z2947 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z485,Z3978,(R (R (R Z7615 u40 40) u104 104) u116 116),Z485⟩,⟨Z1383,Z5113,Z1383,Z1383⟩,⟨Z2338,(R Z5750 u96 96),Z2338,Z2338⟩,⟨Z3113,(R (R Z6786 u40 40) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R Z718 u94 94),(R Z4518 u96 96),(R Z7815 u116 116),(R Z718 u94 94)⟩,⟨(R u22 Z1518 22),(R Z5231 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2502 u104 104),Z5853,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3254 127),Z6934,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3560,(R Z7191 u94 94),(R u65 Z129 65)⟩,⟨Z986,(R (R Z4923 u76 76) u84 84),Z986,Z986⟩,⟨Z1934,(R Z5510 u96 96),Z1934,Z1934⟩,⟨(R u22 Z2773 22),(R Z6306 u94 94),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R Z7348 u94 94),(R u79 Z328 79)⟩,⟨Z1291,(R Z5027 u76 76),Z1291,Z1291⟩,⟨Z2235,Z5649,Z2235,Z2235⟩,⟨Z2992,Z6676,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),(R Z4146 u96 96),(R (R Z7667 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1403,(R Z5143 u96 96),Z1403,Z1403⟩,⟨Z2357,Z5779,Z2357,Z2357⟩,⟨(R u127 Z3152 127),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4658 u106 106),(R (R Z7832 u40 40) u104 104),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z5962,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R Z6987 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z174,Z3619,Z7232,Z174⟩,⟨(R u22 Z1081 22),(R Z4964 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1998 u40 40),(R Z5538 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2811 63),Z6464,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3827,(R Z7423 u94 94),(R u88 Z382 88)⟩,⟨Z1307,(R Z5045 u76 76),Z1307,Z1307⟩,⟨Z2252,Z5694,Z2252,Z2252⟩,⟨(R u63 Z3024 63),Z6727,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4211 u84 84) u96 96),(R Z7701 u94 94),(R u15 Z620 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5162,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2377,Z5807,Z2377,Z2377⟩,⟨Z3198,(R (R (R Z6866 u40 40) u104 104) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z762 15),(R Z4743 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,(R (R Z5270 u84 84) u106 106),Z1786,Z1786⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6040,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3325,(R Z7028 u116 116),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z7041,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z4751 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1797,(R Z5277 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2598 49),Z6068,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3647,Z7237,(R (R Z191 u76 76) u84 84)⟩,⟨(R u22 Z1086 22),(R (R Z4972 u76 76) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2027 u104 104),Z5548,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),Z6474,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3832,Z7433,(R Z401 u104 104)⟩,⟨Z1318,(R Z5051 u76 76),Z1318,Z1318⟩,⟨Z2257,Z5704,Z2257,Z2257⟩,⟨(R u127 Z3049 127),Z6733,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4227 u84 84) u106 106),(R Z7707 u94 94),(R u79 Z646 79)⟩,⟨Z1469,Z5167,Z1469,Z1469⟩,⟨Z2388,Z5814,Z2388,Z2388⟩,⟨Z3203,Z6876,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z7116,(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4848,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1843 u40 40),(R Z5299 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2669,Z6168,Z2669,Z2669⟩⟩,⟨⟨Z244,Z3704,Z7267,Z244⟩,⟨Z1168,(R (R Z4995 u76 76) u106 106),Z1168,Z1168⟩,⟨(R (R Z2131 u97 97) u106 106),Z5573,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u88 Z2889 88),(R (R Z6575 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z463,Z3874,Z7484,Z463⟩,⟨Z1349,(R Z5070 u84 84),Z1349,Z1349⟩,⟨(R Z2293 u76 76),(R (R Z5735 u96 96) u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3092,Z6762,Z3092,Z3092⟩⟩,⟨⟨Z694,Z4450,(R (R Z7730 u94 94) u116 116),Z694⟩,⟨Z1507,(R Z5212 u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3236 63),(R Z6906 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7163,Z88⟩,⟨(R Z966 u84 84),Z4903,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1906,(R Z5436 u106 106),Z1906,Z1906⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z295,Z3742,(R Z7290 u116 116),Z295⟩,⟨Z1267,(R (R Z5014 u76 76) u106 106),Z1267,Z1267⟩,⟨Z2189,(R Z5606 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4022 u106 106),Z7629,(R (R Z508 u76 76) u106 106)⟩,⟨Z1392,Z5129,Z1392,Z1392⟩,⟨Z2345,Z5759,Z2345,Z2345⟩,⟨(R Z3121 u116 116),Z6810,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4534 u96 96),(R (R Z7821 u40 40) u104 104),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5237 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z5859,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6943 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z150,Z3585,Z7200,Z150⟩,⟨Z1023,(R (R Z4928 u76 76) u84 84),Z1023,Z1023⟩,⟨(R u98 Z1955 98),Z5524,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2790,Z6404,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z341 79),Z3774,Z7368,(R u79 Z341 79)⟩,⟨Z1296,(R Z5032 u76 76),Z1296,Z1296⟩,⟨Z2241,(R (R Z5656 u96 96) u106 106),Z2241,Z2241⟩,⟨Z3006,Z6712,Z3006,Z3006⟩⟩,⟨⟨Z579,Z4170,(R (R Z7672 u40 40) u104 104),Z579⟩,⟨Z1408,Z5148,Z1408,Z1408⟩,⟨Z2362,Z5787,Z2362,Z2362⟩,⟨(R u127 Z3164 127),Z6848,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4698,(R Z7843 u116 116),(R u79 Z749 79)⟩,⟨(R u98 Z1754 98),(R (R Z5259 u84 84) u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2542 49),Z5984,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,Z7056,(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z4761 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,(R Z5281 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6084,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3665,(R Z7244 u94 94),(R u1 Z199 1)⟩,⟨(R u22 Z1096 22),(R Z4977 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2084,Z5556,Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6488,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3848,(R Z7440 u94 94),(R u1 Z426 1)⟩,⟨Z1328,(R Z5055 u76 76),Z1328,Z1328⟩,⟨Z2261,(R Z5715 u96 96),Z2261,Z2261⟩,⟨(R u127 Z3057 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4246 u84 84),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1491,(R Z5174 u106 106),Z1491,Z1491⟩,⟨(R Z2395 u106 106),(R Z5819 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3214,(R Z6882 u116 116),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R (R Z7125 u94 94) u116 116),(R u1 Z41 1)⟩,⟨(R Z915 u86 86),(R Z4861 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u98 Z1859 98),(R Z5303 u84 84),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2673,Z6186,Z2673,Z2673⟩⟩,⟨⟨Z262,Z3716,(R (R Z7274 u40 40) u104 104),Z262⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5001 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2137,Z5580,Z2137,Z2137⟩,⟨(R u49 Z2914 49),Z6588,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z472,Z3879,Z7576,Z472⟩,⟨Z1369,Z5103,Z1369,Z1369⟩,⟨Z2317,(R Z5741 u96 96),Z2317,Z2317⟩,⟨Z3096,(R (R Z6772 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z702,Z4478,(R (R Z7778 u40 40) u104 104),Z702⟩,⟨(R u22 Z1511 22),(R (R Z5224 u84 84) u96 96),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2476 u40 40),(R Z5846 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3247 63),Z6913,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R Z7177 u94 94),(R u65 Z115 65)⟩,⟨Z973,(R Z4912 u76 76),Z973,Z973⟩,⟨(R Z1919 u97 97),(R Z5474 u106 106),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u22 Z2757 22),Z6260,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z299 u86 86),Z3758,(R Z7304 u116 116),(R Z299 u86 86)⟩,⟨Z1283,(R Z5019 u76 76),Z1283,Z1283⟩,⟨Z2217,Z5623,Z2217,Z2217⟩,⟨Z2978,(R (R Z6648 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z512,(R (R Z4054 u76 76) u84 84),(R Z7638 u94 94),Z512⟩,⟨Z1396,Z5135,Z1396,Z1396⟩,⟨Z2350,(R Z5769 u106 106),Z2350,Z2350⟩,⟨(R u63 Z3125 63),(R (R Z6822 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4561 u106 106),(R (R Z7825 u40 40) u104 104),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z5869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6976,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z161,Z3595,Z7222,Z161⟩,⟨Z1064,(R (R Z4932 u76 76) u84 84),Z1064,Z1064⟩,⟨Z1959,Z5530,Z1959,Z1959⟩,⟨Z2800,Z6428,Z2800,Z2800⟩⟩,⟨⟨Z349,Z3799,(R (R Z7381 u40 40) u104 104),Z349⟩,⟨Z1300,(R (R Z5038 u76 76) u106 106),Z1300,Z1300⟩,⟨Z2245,(R Z5662 u96 96),Z2245,Z2245⟩,⟨(R Z3014 u106 106),Z6716,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z586,Z4186,Z7681,Z586⟩,⟨Z1412,Z5153,Z1412,Z1412⟩,⟨Z2366,(R Z5797 u106 106),Z2366,Z2366⟩,⟨Z3177,(R (R Z6856 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z754 79),Z4718,Z7848,(R u79 Z754 79)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5263 u84 84) u96 96),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2548 49),(R (R Z6003 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R (R Z7075 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4775 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u97 97),(R (R Z5285 u84 84) u106 106),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2652,Z6104,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3675,(R (R Z7258 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1142,(R Z4982 u76 76),Z1142,Z1142⟩,⟨Z2104,Z5562,Z2104,Z2104⟩,⟨(R u127 Z2852 127),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R (R Z7454 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R Z1335 u94 94),(R Z5061 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2267,(R Z5721 u96 96),Z2267,Z2267⟩,⟨Z3068,Z6749,Z3068,Z3068⟩⟩,⟨⟨Z669,Z4366,(R Z7722 u94 94),Z669⟩,⟨(R Z1497 u94 94),Z5178,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2400 u106 106),Z5828,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3225 u94 94),(R Z6890 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,(R Z7149 u116 116),(R u65 Z64 65)⟩,⟨Z939,(R Z4887 u106 106),Z939,Z939⟩,⟨Z1887,(R Z5307 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2719 49),Z6200,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3724,Z7278,Z275⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2143,Z5584,Z2143,Z2143⟩,⟨(R u113 Z2940 113),Z6612,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z482,Z3883,(R Z7584 u94 94),Z482⟩,⟨Z1376,(R Z5108 u106 106),Z1376,Z1376⟩,⟨Z2326,(R Z5747 u96 96),Z2326,Z2326⟩,⟨Z3107,Z6781,Z3107,Z3107⟩⟩,⟨⟨Z710,Z4498,(R (R Z7798 u40 40) u104 104),Z710⟩,⟨(R u22 Z1515 22),(R (R Z5228 u84 84) u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2492,(R Z5850 u106 106),Z2492,Z2492⟩,⟨(R u127 Z3251 127),(R Z6921 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7184,(R u65 Z126 65)⟩,⟨Z980,(R Z4917 u76 76),Z980,Z980⟩,⟨Z1924,(R Z5490 u106 106),Z1924,Z1924⟩,⟨Z2767,Z6276,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z314 15),Z3762,Z7338,(R u15 Z314 15)⟩,⟨Z1288,(R Z5023 u76 76),Z1288,Z1288⟩,⟨Z2225,(R Z5635 u106 106),Z2225,Z2225⟩,⟨Z2987,Z6660,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z550 79),Z4134,(R (R Z7653 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1400,(R Z5139 u96 96),Z1400,Z1400⟩,⟨Z2354,(R Z5773 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3138 63),Z6828,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4651 u106 106),(R (R Z7829 u40 40) u104 104),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z5247 u84 84) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2529 113),(R (R Z5926 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),Z6981,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z165,Z3616,(R Z7227 u94 94),Z165⟩,⟨(R Z1072 u86 86),(R (R Z4936 u76 76) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u98 Z1969 98),(R (R Z5535 u96 96) u106 106),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2804 u86 86),Z6448,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3813,Z7394,(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R Z5042 u76 76),Z1304,Z1304⟩,⟨Z2249,(R Z5690 u106 106),Z2249,Z2249⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨Z590,(R Z4206 u84 84),Z7687,Z590⟩,⟨Z1424,Z5159,Z1424,Z1424⟩,⟨Z2372,(R Z5801 u106 106),Z2372,Z2372⟩,⟨Z3195,(R (R Z6863 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z759 15),(R Z4737 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1770,(R (R Z5267 u84 84) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2574 113),Z6016,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3319,Z7022,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,Z7102,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4815 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1826,(R (R Z5294 u84 84) u106 106),Z1826,Z1826⟩,⟨Z2665,Z6136,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R Z7262 u116 116),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R Z4988 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,(R Z5568 u106 106),Z2122,Z2122⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6516 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z450 65)⟩,⟨(R Z1339 u94 94),(R (R Z5066 u84 84) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2285,(R Z5730 u96 96),Z2285,Z2285⟩,⟨Z3086,(R (R Z6757 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z689,Z4406,(R Z7726 u94 94),Z689⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u94 94),Z6901,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3493,(R (R Z7156 u40 40) u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z961,Z4894,Z961,Z961⟩,⟨Z1897,(R Z5311 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2733 113),Z6212,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z286,Z3733,Z7286,Z286⟩,⟨Z1260,(R (R Z5009 u76 76) u96 96),Z1260,Z1260⟩,⟨Z2152,(R Z5598 u96 96),Z2152,Z2152⟩,⟨(R u113 Z2952 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z491,(R Z3982 u84 84),(R (R Z7616 u40 40) u104 104),Z491⟩,⟨Z1387,Z5114,Z1387,Z1387⟩,⟨Z2339,(R Z5751 u96 96),Z2339,Z2339⟩,⟨Z3116,Z6788,Z3116,Z3116⟩⟩,⟨⟨Z719,(R Z4522 u96 96),(R Z7816 u116 116),Z719⟩,⟨Z1519,(R Z5232 u84 84),Z1519,Z1519⟩,⟨(R Z2504 u104 104),Z5855,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3255 127),(R Z6935 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,(R (R Z7195 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z990,(R (R Z4924 u76 76) u84 84),Z990,Z990⟩,⟨Z1944,Z5517,Z1944,Z1944⟩,⟨Z2774,(R Z6308 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z331 79),Z3767,(R Z7349 u94 94),(R u79 Z331 79)⟩,⟨Z1292,(R Z5028 u76 76),Z1292,Z1292⟩,⟨Z2236,Z5651,Z2236,Z2236⟩,⟨Z2995,Z6684,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z557 79),Z4154,(R (R Z7668 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1404,(R Z5144 u96 96),Z1404,Z1404⟩,⟨Z2358,Z5783,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z6833 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4662 u106 106),Z7833,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z5964,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R Z6988 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z180,Z3620,Z7233,Z180⟩,⟨(R u22 Z1082 22),(R Z4966 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2001 u40 40),(R Z5540 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z6466 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3828,(R (R Z7427 u40 40) u104 104),(R u88 Z385 88)⟩,⟨Z1308,(R Z5046 u76 76),Z1308,Z1308⟩,⟨Z2253,Z5696,Z2253,Z2253⟩,⟨(R u63 Z3025 63),(R Z6728 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4218 u84 84),(R (R Z7702 u94 94) u116 116),(R u15 Z621 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5163,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2378,Z5810,Z2378,Z2378⟩,⟨Z3199,(R (R Z6867 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4744 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1787,(R Z5272 u84 84),Z1787,Z1787⟩,⟨Z2594,Z6042,Z2594,Z2594⟩,⟨Z3327,Z7029,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7042 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4754,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1798,(R (R Z5278 u84 84) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2610 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3651,(R Z7239 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R u22 Z1093 22),(R Z4973 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2028 u104 104),(R Z5552 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),Z6476,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R Z7435 u94 94),(R u1 Z414 1)⟩,⟨Z1322,(R Z5052 u76 76),Z1322,Z1322⟩,⟨Z2258,Z5706,Z2258,Z2258⟩,⟨(R u127 Z3050 127),Z6736,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4234 u84 84),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z647 79)⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨Z2389,Z5816,Z2389,Z2389⟩,⟨Z3208,(R Z6878 u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z7117,(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4855 u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u98 Z1846 98),(R Z5300 u84 84),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2670,Z6172,Z2670,Z2670⟩⟩,⟨⟨Z247,Z3706,Z7270,Z247⟩,⟨Z1181,(R Z4997 u76 76),Z1181,Z1181⟩,⟨(R (R Z2133 u97 97) u106 106),Z5575,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u88 Z2900 88),(R (R Z6576 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z469,Z3875,(R Z7486 u116 116),Z469⟩,⟨Z1356,(R Z5071 u84 84),Z1356,Z1356⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5736 u96 96) u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3093,Z6763,Z3093,Z3093⟩⟩,⟨⟨Z695,Z4454,(R (R Z7731 u94 94) u116 116),Z695⟩,⟨(R u22 Z1508 22),(R (R Z5215 u84 84) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z6910 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7165,(R u1 Z91 1)⟩,⟨(R Z967 u84 84),(R (R Z4904 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5447 u106 106),Z1911,Z1911⟩,⟨Z2753,Z6244,Z2753,Z2753⟩⟩,⟨⟨(R Z296 u86 86),Z3746,(R Z7291 u116 116),(R Z296 u86 86)⟩,⟨Z1268,(R Z5015 u76 76),Z1268,Z1268⟩,⟨Z2191,(R Z5607 u96 96),Z2191,Z2191⟩,⟨Z2965,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4034,(R Z7634 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1393,Z5130,Z1393,Z1393⟩,⟨Z2347,Z5760,Z2347,Z2347⟩,⟨(R Z3122 u116 116),(R (R Z6811 u40 40) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4538 u96 96),(R (R Z7822 u40 40) u104 104),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5238 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z5862,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z6960 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z158,Z3589,Z7215,Z158⟩,⟨(R u22 Z1025 22),(R (R Z4929 u76 76) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u98 Z1956 98),(R Z5525 u106 106),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2791,(R Z6408 u94 94),Z2791,Z2791⟩⟩,⟨⟨(R u79 Z343 79),Z3793,(R (R Z7378 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1297,(R Z5034 u76 76),Z1297,Z1297⟩,⟨Z2242,(R Z5659 u96 96),Z2242,Z2242⟩,⟨Z3009,Z6713,Z3009,Z3009⟩⟩,⟨⟨Z580,Z4174,Z7674,Z580⟩,⟨Z1409,Z5149,Z1409,Z1409⟩,⟨Z2363,(R Z5789 u106 106),Z2363,Z2363⟩,⟨(R u127 Z3165 127),Z6852,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4706,Z7844,(R u79 Z750 79)⟩,⟨(R u98 Z1757 98),(R (R Z5260 u84 84) u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2543 49),(R Z5986 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R Z7006 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R (R Z7061 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4770 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1809,(R Z5282 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6088,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3666,(R (R Z7245 u94 94) u116 116),(R u1 Z201 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4978 u76 76),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2086,Z5557,Z2086,Z2086⟩,⟨(R u127 Z2847 127),Z6492,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R (R Z7441 u94 94) u116 116),(R u65 Z434 65)⟩,⟨Z1329,(R Z5056 u76 76),Z1329,Z1329⟩,⟨Z2262,(R Z5716 u96 96),Z2262,Z2262⟩,⟨(R u127 Z3061 127),Z6744,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4250 u84 84),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R Z5175 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2396 u106 106),(R Z5821 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3217,Z6883,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z7126 u94 94),(R u1 Z43 1)⟩,⟨Z917,(R Z4869 u106 106),Z917,Z917⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5304 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2700,Z6188,Z2700,Z2700⟩⟩,⟨⟨(R u22 Z263 22),Z3718,(R (R (R Z7275 u40 40) u104 104) u116 116),(R u22 Z263 22)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5002 u76 76) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2139,Z5581,Z2139,Z2139⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z475,Z3880,Z7577,Z475⟩,⟨Z1370,(R Z5104 u96 96),Z1370,Z1370⟩,⟨Z2318,(R Z5743 u96 96),Z2318,Z2318⟩,⟨Z3097,Z6774,Z3097,Z3097⟩⟩,⟨⟨Z704,Z4482,(R (R Z7780 u40 40) u104 104),Z704⟩,⟨Z1512,(R Z5225 u84 84),Z1512,Z1512⟩,⟨Z2477,(R Z5847 u106 106),Z2477,Z2477⟩,⟨(R u127 Z3248 127),(R Z6914 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7179,(R u65 Z116 65)⟩,⟨Z974,(R Z4913 u76 76),Z974,Z974⟩,⟨(R Z1920 u97 97),(R Z5481 u106 106),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2761,(R (R Z6266 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨Z300,Z3759,(R Z7332 u94 94),Z300⟩,⟨Z1285,(R Z5020 u76 76),Z1285,Z1285⟩,⟨Z2218,(R Z5625 u106 106),Z2218,Z2218⟩,⟨Z2981,(R (R Z6651 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z518 15),(R Z4074 u76 76),(R (R Z7640 u94 94) u116 116),(R u15 Z518 15)⟩,⟨Z1397,Z5136,Z1397,Z1397⟩,⟨Z2351,(R Z5770 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3126 63),Z6824,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4634,(R (R Z7826 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1618,(R Z5244 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2525 113),Z5870,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6977,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z162,Z3613,Z7223,Z162⟩,⟨Z1065,(R (R Z4933 u76 76) u84 84),Z1065,Z1065⟩,⟨Z1960,Z5531,Z1960,Z1960⟩,⟨(R Z2801 u86 86),Z6432,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3800,Z7388,Z353⟩,⟨Z1301,(R (R Z5039 u76 76) u106 106),Z1301,Z1301⟩,⟨Z2246,(R Z5665 u106 106),Z2246,Z2246⟩,⟨(R Z3015 u106 106),Z6719,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z587,(R Z4194 u84 84),(R Z7682 u116 116),Z587⟩,⟨Z1413,Z5156,Z1413,Z1413⟩,⟨Z2367,(R Z5798 u106 106),Z2367,Z2367⟩,⟨Z3182,Z6857,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z755 79),Z4726,(R Z7850 u116 116),(R u79 Z755 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5264 u84 84) u96 96),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u49 Z2550 49),(R (R Z6004 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R Z3316 u96 96),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7095,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4777 u84 84) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1815 u97 97),(R Z5290 u84 84),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2656,Z6108,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z226 65),Z3677,Z7259,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z4984 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2105,Z5564,Z2105,Z2105⟩,⟨Z2859,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7459,(R u65 Z446 65)⟩,⟨(R Z1336 u94 94),(R (R Z5062 u84 84) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2273,(R Z5723 u96 96),Z2273,Z2273⟩,⟨Z3071,Z6752,Z3071,Z3071⟩⟩,⟨⟨Z671,Z4370,(R Z7723 u94 94),Z671⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨Z2401,Z5831,Z2401,Z2401⟩,⟨(R Z3226 u94 94),(R (R Z6894 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3488,(R (R Z7152 u40 40) u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨Z940,(R Z4888 u106 106),Z940,Z940⟩,⟨Z1892,(R Z5308 u84 84),Z1892,Z1892⟩,⟨(R u113 Z2727 113),(R (R Z6206 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z277,Z3725,Z7283,Z277⟩,⟨Z1235,(R (R Z5006 u76 76) u96 96),Z1235,Z1235⟩,⟨Z2146,Z5585,Z2146,Z2146⟩,⟨(R u113 Z2943 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z483,Z3885,(R Z7587 u94 94),Z483⟩,⟨Z1381,Z5111,Z1381,Z1381⟩,⟨Z2328,(R Z5748 u96 96),Z2328,Z2328⟩,⟨Z3109,(R Z6782 u94 94),Z3109,Z3109⟩⟩,⟨⟨Z712,Z4502,(R (R Z7799 u40 40) u104 104),Z712⟩,⟨Z1516,(R Z5229 u84 84),Z1516,Z1516⟩,⟨Z2493,(R Z5851 u106 106),Z2493,Z2493⟩,⟨(R u127 Z3252 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,Z7186,(R u65 Z127 65)⟩,⟨Z984,(R Z4919 u76 76),Z984,Z984⟩,⟨Z1932,(R Z5491 u106 106),Z1932,Z1932⟩,⟨(R u22 Z2768 22),Z6280,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,Z7339,(R u15 Z315 15)⟩,⟨Z1289,(R Z5025 u76 76),Z1289,Z1289⟩,⟨Z2229,(R Z5637 u106 106),Z2229,Z2229⟩,⟨Z2989,Z6668,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z551 79),Z4138,Z7655,(R u79 Z551 79)⟩,⟨Z1401,(R Z5140 u96 96),Z1401,Z1401⟩,⟨Z2355,Z5775,Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R Z6830 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4653 u106 106),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5249 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),Z5956,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6983 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z166,Z3617,Z7229,Z166⟩,⟨(R Z1074 u86 86),(R (R Z4955 u76 76) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1970,(R Z5536 u96 96),Z1970,Z1970⟩,⟨(R Z2805 u86 86),(R Z6452 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3823,(R Z7395 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R Z5043 u76 76),Z1305,Z1305⟩,⟨Z2250,(R Z5691 u106 106),Z2250,Z2250⟩,⟨(R u63 Z3019 63),(R (R Z6724 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z591,(R (R Z4209 u84 84) u96 96),(R (R (R Z7698 u40 40) u94 94) u104 104),Z591⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5160,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2373,Z5803,Z2373,Z2373⟩,⟨Z3196,(R (R Z6864 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4740 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,(R Z5268 u84 84),Z1782,Z1782⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6032,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3320,(R Z7024 u116 116),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R Z7107 u94 94),(R u65 Z31 65)⟩,⟨Z864,Z4816,Z864,Z864⟩,⟨Z1827,(R (R Z5295 u84 84) u106 106),Z1827,Z1827⟩,⟨Z2666,(R (R Z6143 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7263,(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R Z4989 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2125,(R Z5569 u106 106),Z2125,Z2125⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6520 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R (R Z7472 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R Z1340 u94 94),(R Z5067 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5732 u96 96) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3087,Z6759,Z3087,Z3087⟩⟩,⟨⟨Z690,Z4410,(R (R Z7727 u94 94) u116 116),Z690⟩,⟨Z1504,Z5189,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6902,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R (R Z7157 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z962,Z4897,Z962,Z962⟩,⟨Z1899,(R Z5312 u84 84),Z1899,Z1899⟩,⟨(R u113 Z2739 113),Z6216,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z288,Z3735,(R Z7287 u116 116),Z288⟩,⟨Z1262,(R (R Z5010 u76 76) u96 96),Z1262,Z1262⟩,⟨Z2155,(R Z5599 u96 96),Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z502,Z4002,(R (R Z7617 u40 40) u104 104),Z502⟩,⟨Z1388,Z5118,Z1388,Z1388⟩,⟨Z2342,(R Z5752 u96 96),Z2342,Z2342⟩,⟨(R Z3118 u116 116),Z6789,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4525 u96 96) u106 106),Z7817,(R Z720 u94 94)⟩,⟨(R u22 Z1520 22),(R Z5233 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2505 u104 104),Z5856,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3256 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z139,Z3566,Z7197,Z139⟩,⟨(R Z993 u24 24),(R (R Z4925 u76 76) u84 84),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R (R Z1946 u34 34) u40 40),Z5519,(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨Z2781,(R (R Z6322 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z334 79),Z3769,(R (R Z7350 u94 94) u116 116),(R u79 Z334 79)⟩,⟨Z1293,(R (R Z5029 u76 76) u106 106),Z1293,Z1293⟩,⟨Z2237,Z5652,Z2237,Z2237⟩,⟨Z2998,Z6688,Z2998,Z2998⟩⟩,⟨⟨(R Z562 u76 76),Z4158,(R (R Z7669 u40 40) u104 104),(R Z562 u76 76)⟩,⟨Z1405,(R Z5145 u96 96),Z1405,Z1405⟩,⟨Z2359,Z5784,Z2359,Z2359⟩,⟨(R u127 Z3154 127),(R Z6835 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4666 u106 106),Z7835,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5256 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z5968,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R (R Z6989 u94 94) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3642,Z7234,(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1083 22),(R (R Z4968 u76 76) u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2002 u40 40),(R Z5541 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z6467 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3829,Z7429,(R u88 Z391 88)⟩,⟨Z1314,(R Z5047 u76 76),Z1314,Z1314⟩,⟨Z2254,Z5698,Z2254,Z2254⟩,⟨(R u63 Z3030 63),Z6729,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4222 u84 84),(R Z7703 u94 94),(R u15 Z622 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5164,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2382,Z5811,Z2382,Z2382⟩,⟨Z3200,(R (R Z6868 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z764 15),(R Z4745 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1788,(R Z5273 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2595 49),Z6052,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3328,Z7030,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34909 ok34909)
