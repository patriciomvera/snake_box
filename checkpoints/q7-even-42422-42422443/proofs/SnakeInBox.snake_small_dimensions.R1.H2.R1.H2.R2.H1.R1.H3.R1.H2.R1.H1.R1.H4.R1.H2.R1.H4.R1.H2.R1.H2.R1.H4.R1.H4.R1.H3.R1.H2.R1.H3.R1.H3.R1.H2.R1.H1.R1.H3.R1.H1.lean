import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s30681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861864464) (lf 134153036005480) (lf 57349)) (node (lf 88255274414894044026257412) (lf 11677368366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 123709622509769) (lf 129757338239012) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615707) (lf 7969876222341210996748) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624500363) (lf 113260637044800) (lf 1062968266563846232) (lf 13624500363)) (node (lf 1531963) (lf 1008916274136809526) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1062972120760156228) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 118757188632596) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 9664200720) (lf 12013723795) (lf 12013723795)) (node (lf 118211393167559) (lf 8265069198701746569292) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243913) (lf 103364025286664) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162411) (lf 1098997064119549988) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682645) (lf 117658213859356) (lf 121506840682645) (lf 121506840682645)) (node (lf 130306960629957) (lf 120959097602056) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 16375513096) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 882808893003563058) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 918823944650850332) (lf 9002983993249698086980) (lf 1335431)) (node (lf 1053944579064422562) (lf 123151745204276) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 138003407855771) (lf 1004410480452206634) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 972854492306014220) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 112710479093899) (lf 927853684363739212) (lf 112710479093899) (lf 112710479093899)) (node (lf 139100906021021) (lf 927851479636181056) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 14094426194) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 311332) (lf 17248952545) (lf 17248952545))) (node (node (lf 85771907383428) (lf 117657408552976) (lf 85771907383428) (lf 85771907383428)) (node (lf 40136939708425) (lf 131955220676686) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 6979616776) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 107764756545574) (lf 3506487) (lf 3506487))) (node (node (lf 270351) (lf 112155286732844) (lf 270351) (lf 270351)) (node (lf 1071978770998051014) (lf 122608164110348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 7231790286609372577804) (lf 7852679219) (lf 7852679219)) (node (lf 3228003) (lf 8117459203021131530290) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10000375941) (lf 117658683621420) (lf 972886378143219782) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 963880277192015924) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057693) (lf 1004413779524010034) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 9932423188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3154239495) (lf 1080987066810892384) (lf 3154239495) (lf 3154239495)) (node (lf 1441222253865320480) (lf 16107044928) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892515) (lf 15839518828) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 990889780730806308) (lf 3244301) (lf 3244301))) (node (node (lf 1777813) (lf 85769960390684) (lf 1777813) (lf 1777813)) (node (lf 50033081278475) (lf 15033368672) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824881924623630630988) (lf 909824986230177800) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195205) (lf 852006) (lf 3195205) (lf 3195205))) (node (node (lf 1826971) (lf 112155286831148) (lf 1826971) (lf 1826971)) (node (lf 133605092909203) (lf 860285395295158292) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389300) (lf 1098955282677268492) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3441009) (lf 972875383026942002) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188989884648439812) (lf 10939269174) (lf 129756465823826) (lf 1188989884648439812)) (node (lf 102266595197074) (lf 16107044916) (lf 102266595197074) (lf 102266595197074)) (node (lf 139103053652125) (lf 122610043551832) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056863) (lf 12617678868) (lf 1056863) (lf 1056863))) (node (node (lf 1224996691971784716) (lf 1008885487811002384) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 112713432342661) (lf 9298077857433082495048) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 76968229961736) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 909835981346619428) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 7527172387765978988572) (lf 14698111115) (lf 14698111115)) (node (lf 51132458688581) (lf 105013292728328) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416012) (lf 13153894408) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3408207) (lf 7969876238833885413418) (lf 3408207) (lf 3408207))) (node (node (lf 15100813469) (lf 1008918473160097836) (lf 15100813469) (lf 15100813469)) (node (lf 135804116164807) (lf 1098983322371915796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 7231925394598193938444) (lf 16577880279) (lf 16577880279)) (node (lf 3219847) (lf 13557530698) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548869) (lf 927831143100301328) (lf 111063828348996) (lf 548869)) (node (lf 10847144907794593103878) (lf 7527172397661583638574) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159866687688) (lf 14966816806) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980599019) (lf 108861046964236) (lf 16980599019) (lf 16980599019))) (node (node (lf 42332338626571) (lf 117660831105088) (lf 42332338626571) (lf 42332338626571)) (node (lf 11585104751532957843482) (lf 15033172022) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471084095537184) (lf 1004423676470984774) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 134150351650836) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 7896107262643771342864) (lf 14161436819) (lf 14161436819)) (node (lf 127007083520135) (lf 131955086458956) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757368004680) (lf 990873288056143880) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457325) (lf 134148204068900) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 10469965852) (lf 103914386137229) (lf 103914386137229)) (node (lf 1062970472097464516) (lf 134153237331976) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946281) (lf 1062968266563715080) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277149) (lf 103366039240754) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7158066364012550996100) (lf 1008895937198424092) (lf 1062957271447568452) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1008908577555300404) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956933029675162) (lf 14966669354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553884) (lf 1062926485121990668) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 112710479093893) (lf 13825761358) (lf 112710479093893) (lf 112710479093893)) (node (lf 138551150198940) (lf 109959216431168) (lf 138551150198940) (lf 138551150198940)) (node (lf 843843) (lf 14496292952) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 891806189405683748) (lf 3195139) (lf 3195139))) (node (node (lf 5838659591) (lf 9664659472) (lf 5838659591) (lf 5838659591)) (node (lf 57730333745221) (lf 8855419053356566134862) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250155) (lf 103365501861896) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 129754989428774) (lf 3440955) (lf 3440955))) (node (node (lf 188431) (lf 119852807651372) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 9396019212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 666609717644263436) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 7969903264829696196658) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1105927) (lf 138549404860460) (lf 9003074066341757288518) (lf 1105927)) (node (lf 131403384971407) (lf 1135017065582231604) (lf 131403384971407) (lf 131403384971407)) (node (lf 105181121531399715726917660) (lf 1004418177570586674) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139104664527037) (lf 846770198366470164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745239183) (lf 702640710196887568) (lf 11745239183) (lf 11745239183)) (node (lf 680003) (lf 119854821228608) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1004421478253002834) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 1540132) (lf 3408145) (lf 3408145))) (node (node (lf 3959660571) (lf 927827290380206108) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233316286277107722) (lf 16912449656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824868412175078228012) (lf 97863514603528) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342661) (lf 1098997064119549990) (lf 3342661) (lf 3342661))) (node (node (lf 1564815) (lf 8053588012) (lf 1564815) (lf 1564815)) (node (lf 1089990970752647314) (lf 882810540257738772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250566708) (lf 9395552268) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3539313) (lf 8707854092572713254962) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2885787659) (lf 102265520652346) (lf 129756868477016) (lf 2885787659)) (node (lf 29140480991253) (lf 1080981565829988404) (lf 29140480991253) (lf 29140480991253)) (node (lf 9298167940976811278492) (lf 134155385405556) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 909407) (lf 1062952876085444628) (lf 909407) (lf 909407))) (node (node (lf 10805715085) (lf 900799095143563280) (lf 10805715085) (lf 10805715085)) (node (lf 918844288368394372) (lf 119860189937736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 882782497342062600) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 1062958370958917668) (lf 3473695) (lf 3473695))) (node (node (lf 15944730714125) (lf 8265042150715703230492) (lf 15944730714125) (lf 15944730714125)) (node (lf 51132458688525) (lf 105014769303560) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 1098986069003108360) (lf 7584211051) (lf 7584211051)) (node (lf 3162451) (lf 8707755008982864412714) (lf 3162451) (lf 3162451))) (node (node (lf 1335331) (lf 14630469676) (lf 1335331) (lf 1335331)) (node (lf 9076798002144061571222) (lf 122607492284452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393817) (lf 801717706465624076) (lf 66528440393817) (lf 66528440393817)) (node (lf 3441021) (lf 14497054808) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548875) (lf 981874338628845584) (lf 118760409858116) (lf 548875)) (node (lf 58827831894059) (lf 113261375242286) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133398212635) (lf 1564710) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 8707773006888699510796) (lf 16846315707) (lf 16846315707))) (node (node (lf 42334217707533) (lf 138549404860480) (lf 42334217707533) (lf 42334217707533)) (node (lf 103916399583387) (lf 7527172404258653405242) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890961569) (lf 945866985240674378) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034801) (lf 9002983966861419020308) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182836931262867980292) (lf 9298059812248247402512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489772093634) (lf 963882478497087564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 93461307228168) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 1062942977795899430) (lf 3506479) (lf 3506479))) (node (node (lf 6936696433977169445004) (lf 8265123215508996046876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8707854107422429315212) (lf 105012755988492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657395039200723048) (lf 1098999263142838280) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3375457) (lf 7969876243231931924530) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 4496719916) (lf 115462009143366) (lf 2483101701)) (node (lf 1351104630041640972) (lf 524340) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332555817037) (lf 1062972119015325738) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245789) (lf 891794094777729044) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 918820095555379338) (lf 14631067738) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 516151) (lf 1008918473160097856) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 14764728412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1098971775351734308) (lf 3318163) (lf 3318163))) (node (node (lf 1761431) (lf 1008885489422041104) (lf 1761431) (lf 1761431)) (node (lf 119310502125765) (lf 131955757547606) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722712141) (lf 945849385739436040) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375425) (lf 1098986069003108390) (lf 3375425) (lf 3375425))) (node (node (lf 1319067) (lf 4295409708) (lf 1319067) (lf 1319067)) (node (lf 63227757748243) (lf 105012756545548) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315731) (lf 103363488546828) (lf 16846315731) (lf 16846315731)) (node (lf 3342697) (lf 118759201898546) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355835527) (lf 10939269172) (lf 13556842570) (lf 13355835527)) (node (lf 16174669969) (lf 1135019264605519924) (lf 16174669969) (lf 16174669969)) (node (lf 139103322218715) (lf 1099000916571226162) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 846774596413046804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745222791) (lf 8264843985735028801552) (lf 11745222791) (lf 11745222791)) (node (lf 1728707) (lf 1135039055815114816) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1062964973599031378) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 129754989428772) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 1008892084880834588) (lf 6107389979) (lf 6107389979)) (node (lf 120410282221707) (lf 1080981566367072342) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127639757) (lf 111063291478024) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293511) (lf 801734199140040746) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 13422362668) (lf 2214830097) (lf 2214830097)) (node (lf 65426781003799) (lf 9932890132) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443654372) (lf 846770197829599244) (lf 16443654372) (lf 16443654372)) (node (lf 3309941) (lf 909834889485434948) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9597722763) (lf 981886984287633466) (lf 134155183489116) (lf 9597722763)) (node (lf 1387172460461703204) (lf 1080987063388209204) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 794719) (lf 13154902084) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 8117450179329202356244) (lf 2105583) (lf 2105583))) (node (node (lf 1812111379) (lf 1008885487811067920) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 972854491231649800) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 14496235556) (lf 3227941) (lf 3227941))) (node (node (lf 10478164982626875817996) (lf 7896125283639350624284) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59928551661581) (lf 122608700391432) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 1098987168514752520) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 118758665027626) (lf 3293523) (lf 3293523))) (node (node (lf 417827) (lf 16912449580) (lf 417827) (lf 417827)) (node (lf 53332287348809) (lf 122608700391460) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621024345) (lf 12617613324) (lf 70926621024345) (lf 70926621024345)) (node (lf 3441023) (lf 16376103028) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 89620667007004) (lf 134153572876356) (lf 1204357)) (node (lf 102816082649227) (lf 131953073193006) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139091) (lf 134155384815654) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 9396092940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 81000834017446539126980612) (lf 13423108168) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9224227824150620029098) (lf 113262180548666) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 111063493050442) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 1098959680724336660) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836931262867980292) (lf 9298077826646756917264) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489704943750) (lf 9298167931624653324364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 108856349065224) (lf 7181262891) (lf 7181262891)) (node (lf 3375413) (lf 11945787430) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 3624304684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12322920488879339913230) (lf 1004396184787566604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753663541484) (lf 666609713080860684) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490145) (lf 9002893911361545863218) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 4496818220) (lf 129755660517446) (lf 4630618117)) (node (lf 1433647) (lf 138546787123252) (lf 1433647) (lf 1433647)) (node (lf 51133398229021) (lf 882810542271004722) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067049149) (lf 1062930883167944724) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1140973579) (lf 16912769148) (lf 1140973579) (lf 1140973579)) (node (lf 175926223028256) (lf 963883575726948416) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876163) (lf 852063) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 909824986230177828) (lf 3211529) (lf 3211529))) (node (node (lf 14563860629) (lf 900805692213264412) (lf 14563860629) (lf 14563860629)) (node (lf 14497161412) (lf 131956025983066) (lf 14497161412) (lf 14497161412)) (node (lf 68727060930637) (lf 1098971775351734280) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506497) (lf 1098989367538040870) (lf 3506497) (lf 3506497))) (node (node (lf 1826977) (lf 8053506092) (lf 1826977) (lf 1826977)) (node (lf 12470512453668770955282) (lf 1099000914021089292) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007157) (lf 972854491231846412) (lf 2007157) (lf 2007157)) (node (lf 3260781) (lf 134152364916786) (lf 3260781) (lf 3260781)))) (node (node (node (lf 40133315338245) (lf 117658683621428) (lf 1062960569982451786) (lf 40133315338245)) (node (lf 32439284441139) (lf 1135020364117164084) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103053766813) (lf 1564860) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 7969795161945964691476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1187857) (lf 900799095143497744) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 8043699260418551283784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1062970471157170268) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 990899676335603748) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 7379535384781250838556) (lf 14698127515) (lf 14698127515)) (node (lf 8634004080183119200394) (lf 9298240000213807661152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 12617318408) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244363) (lf 103365502369834) (lf 3244363) (lf 3244363))) (node (node (lf 6509830161) (lf 109959216431148) (lf 6509830161) (lf 6509830161)) (node (lf 135804250415315) (lf 1004421474092253204) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147495) (lf 7969759128750899150860) (lf 8121147495) (lf 8121147495)) (node (lf 3424633) (lf 107764756840516) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476787339) (lf 109962102112320) (lf 972892975212986450) (lf 11476787339)) (node (lf 65424633159703) (lf 113254932676662) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843423) (lf 1004418178778546244) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 108861583835156) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 963849490866290704) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 9298167929425630068808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 1098955282677071880) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 16375513124) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 113260167282716) (lf 103914386186381) (lf 103914386186381)) (node (lf 112713566560397) (lf 778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 14496235528) (lf 16175194287) (lf 16175194287)) (node (lf 3178841) (lf 134151828045866) (lf 3178841) (lf 3178841))) (node (node (lf 10773132750418740527108) (lf 123153356161068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12691900407449987498056) (lf 1826852) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13872528070710259417176) (lf 1062952875548573708) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 89619861700624) (lf 1098997068951617624) (lf 89619861700624) (lf 89619861700624)))))) (node (node (node (node (node (lf 90117) (lf 107212047908880) (lf 1099008064067895404) (lf 90117)) (node (lf 30239724199943) (lf 1008901980485484590) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101272279) (lf 134155384815652) (lf 15101272279) (lf 15101272279)) (node (lf 8389615675) (lf 8117450174931155845132) (lf 8389615675) (lf 8389615675))) (node (node (lf 7453250302387237781643) (lf 113262784528448) (lf 1098997064119681112) (lf 7453250302387237781643)) (node (lf 67623924949035) (lf 13690830902) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555800609) (lf 1099000917779185732) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958111) (lf 120956211920916) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 1008885487811166224) (lf 14161207443) (lf 14161207443)) (node (lf 113812943986823) (lf 117661435084876) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 882786895388639240) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 120953259130916) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638221) (lf 119857237147676) (lf 103914654638221) (lf 103914654638221)) (node (lf 121509793800333) (lf 12818645000) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 972892974139195400) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 12617924658) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 927831143905607708) (lf 990899677141106756) (lf 1204363)) (node (lf 1053937981793255562) (lf 102258876825652) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003407790235) (lf 1004413778987139114) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 8707836057283482812428) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321394720901) (lf 13690830883) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685099164) (lf 13422362688) (lf 12685099164) (lf 12685099164)) (node (lf 827459) (lf 14093639762) (lf 827459) (lf 827459)) (node (lf 141304157569248) (lf 129749620146212) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1237015) (lf 119856431841296) (lf 1237015) (lf 1237015)) (node (lf 57730333745223) (lf 13825409102) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 129749620129800) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 1540134) (lf 3522871) (lf 3522871))) (node (node (lf 778273) (lf 113254932578348) (lf 778273) (lf 778273)) (node (lf 999912930287337614) (lf 1004410478438940684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 81373255860236) (lf 7718199347) (lf 7718199347)) (node (lf 3260771) (lf 891810589734125618) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221601413) (lf 119857706909740) (lf 9002983994349209714758) (lf 13221601413)) (node (lf 11745452175) (lf 981894675969933364) (lf 11745452175) (lf 11745452175)) (node (lf 68725718491165) (lf 12819251250) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653501) (lf 972858889278373908) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5301985295) (lf 1135030262339436640) (lf 5301985295) (lf 5301985295)) (node (lf 565315) (lf 983104) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 16376127604) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 97863514603556) (lf 3293453) (lf 3293453))) (node (node (lf 1777825) (lf 95667980976156) (lf 1777825) (lf 1777825)) (node (lf 99740291233317385855918146) (lf 138553498501216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630956) (lf 11945787400) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227973) (lf 15838576678) (lf 3227973) (lf 3227973))) (node (node (lf 1237135) (lf 524332) (lf 1237135) (lf 1237135)) (node (lf 1089990970954113218) (lf 1004400583371014164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681396) (lf 765688905285812236) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3457393) (lf 8707836078174203740210) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188989885118226438) (lf 1335350) (lf 134154512400466) (lf 1188989885118226438)) (node (lf 133053390676130) (lf 983092) (lf 133053390676130) (lf 133053390676130)) (node (lf 1135030266232520908) (lf 120959098388572) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007735) (lf 972880883537870868) (lf 1007735) (lf 1007735))) (node (node (lf 1224996691971784712) (lf 79172890624016) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 125907571875973) (lf 113263120072776) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 765688905285599240) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 13288128548) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 7600959364060951412764) (lf 14698373275) (lf 14698373275)) (node (lf 59928551710789) (lf 12818087944) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598604) (lf 972885277557686280) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440975) (lf 882798992432857130) (lf 3440975) (lf 3440975))) (node (node (lf 1319057) (lf 112158239719468) (lf 1319057) (lf 1319057)) (node (lf 135804116066455) (lf 1099000914557960212) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 97865930522636) (lf 16577781975) (lf 16577781975)) (node (lf 3375485) (lf 990902981313134666) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 90119) (lf 927848735286345744) (lf 8117477227315245695044) (lf 90119)) (node (lf 10847144912192639614982) (lf 109962840309806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1794139) (lf 122608700391462) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 8707754992490189996044) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944059559941) (lf 119857706909760) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399648939) (lf 123153356161078) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 13557555274) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 945837292588253204) (lf 8658067569) (lf 8658067569))) (node (node (lf 7748434236364146507923) (lf 8043681215233716191248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127008023109831) (lf 13691191372) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 81370839941128) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506477) (lf 1099008059235991588) (lf 3506477) (lf 3506477))) (node (node (lf 121506572181645) (lf 138548935098396) (lf 121506572181645) (lf 121506572181645)) (node (lf 990904631520952460) (lf 134155384815624) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926084186217) (lf 1098997064119549960) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293533) (lf 1062952878098710578) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1089541) (lf 1080953531236483100) (lf 1098986069003403332) (lf 1089541)) (node (lf 59926403964965) (lf 109955995140148) (lf 59926403964965) (lf 59926403964965)) (node (lf 9224371956933029609626) (lf 1004418177033715754) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675347548) (lf 1098955282677825548) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 702640716170477700) (lf 963883583041880142) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16912982172) (lf 1135017065582231616) (lf 16912982172) (lf 16912982172)) (node (lf 843811) (lf 14967046232) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 11408850980) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 138548129792016) (lf 5838921751) (lf 5838921751)) (node (lf 48933166948361) (lf 8855446074954330406990) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 882798990016725000) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 134153036005414) (lf 3506491) (lf 3506491))) (node (node (lf 778263) (lf 123151745187884) (lf 778263) (lf 778263)) (node (lf 1728595) (lf 14966423564) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 76968364376076) (lf 16443662515) (lf 16443662515)) (node (lf 3211625) (lf 909824988243640370) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 11677319203) (lf 115462277578826) (lf 2617319431)) (node (lf 1071961176664260750) (lf 13690830900) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12839492372788972978204) (lf 1004421476105519154) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139104664395965) (lf 93468420816916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892722831) (lf 702640711002193936) (lf 13892722831) (lf 13892722831)) (node (lf 1614019) (lf 1135026961187029056) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 990907379560972370) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 118759872987172) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 10469408796) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233317385788735498) (lf 8265123247394833252438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623227781164) (lf 1062947375842476040) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162439) (lf 134148204068902) (lf 3162439) (lf 3162439))) (node (node (lf 1826959) (lf 138546787123244) (lf 1826959) (lf 1826959)) (node (lf 8929206034056095482002) (lf 909832138022010900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 972854491231862796) (lf 138554908754148) (lf 138554908754148)) (node (lf 3178869) (lf 1062947375842918450) (lf 3178869) (lf 3178869)))) (node (node (node (lf 5033271307) (lf 918836589504331834) (lf 134154915053656) (lf 5033271307)) (node (lf 64324987412517) (lf 1135024762163740724) (lf 64324987412517) (lf 64324987412517)) (node (lf 1135028616763637916) (lf 909834883244310596) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 115457138689183988937637950) (lf 1098981673104474132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87970662170764) (lf 918813493921480720) (lf 87970662170764) (lf 87970662170764)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 891789696731021320) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 1098987168514752548) (lf 3490079) (lf 3490079))) (node (node (lf 51129237020685) (lf 900805695434719260) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551710733) (lf 105015306240008) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 13288128520) (lf 7584211047) (lf 7584211047)) (node (lf 3195219) (lf 111062083518506) (lf 3195219) (lf 3195219))) (node (node (lf 303139) (lf 15033172012) (lf 303139) (lf 303139)) (node (lf 9076798002144061472918) (lf 12819333156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 9002812825677532119052) (lf 70926621122665) (lf 70926621122665)) (node (lf 3539325) (lf 14765490268) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936393117712) (lf 120959433146436) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622626) (lf 117659421818926) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 104576584825608357357961242) (lf 1826854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 115458116829196) (lf 16846250203) (lf 16846250203))) (node (node (lf 42333143932933) (lf 918844286085726280) (lf 42333143932933) (lf 42333143932933)) (node (lf 138001394393259) (lf 8265042167208377647162) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942040) (lf 1004421477716131914) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034785) (lf 990873288862040084) (lf 8658034785) (lf 8658034785))) (node (node (lf 1243008891726479364) (lf 112159850332176) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7896134315035445444742) (lf 8265123241897275113548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 97859890610184) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 1098971775351734310) (lf 3522863) (lf 3522863))) (node (node (lf 8117288054694580748428) (lf 95661001654316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1062970472097415308) (lf 122604942032908) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657395039200706664) (lf 129749620686856) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3408225) (lf 8117450195821876772914) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 10939187244) (lf 118760544075846) (lf 4630585349)) (node (lf 1351139264859291684) (lf 119852807749684) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 68725987057755) (lf 1099000916034355242) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 9932406804) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 918820095354028164) (lf 15033720928) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516143) (lf 112158239719488) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 14967079004) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 103366038798372) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 9298167898639304491024) (lf 14429642899) (lf 14429642899)) (node (lf 13490503876) (lf 14362280022) (lf 13490503876) (lf 13490503876)) (node (lf 62129722712109) (lf 972870983906312200) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408193) (lf 13288128550) (lf 3408193) (lf 3408193))) (node (node (lf 1319063) (lf 109955995058220) (lf 1319063) (lf 1319063)) (node (lf 12470512453668972421186) (lf 1062954524816015372) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 882782497342259212) (lf 16846315699) (lf 16846315699)) (node (lf 3178861) (lf 120958225186866) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355901063) (lf 109955995041827) (lf 129755928952906) (lf 13355901063)) (node (lf 1974417) (lf 13825065012) (lf 1974417) (lf 1974417)) (node (lf 123709890977949) (lf 122608701374532) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 7231925398996240449556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13892706439) (lf 79168327221264) (lf 13892706439) (lf 13892706439)) (node (lf 1613893) (lf 138546787582016) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1062972121699680338) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 134153036005412) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 1080949679992504348) (lf 10537361555) (lf 10537361555)) (node (lf 120410416439435) (lf 8855446081551400173658) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 1540104) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342663) (lf 12617859114) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 963880277192015916) (lf 4362346525) (lf 4362346525)) (node (lf 103367511432038939215052822) (lf 14966489108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138554908754148) (lf 7231889365801174908940) (lf 138554908754148) (lf 138554908754148)) (node (lf 3342709) (lf 13154877508) (lf 3342709) (lf 3342709)))) (node (node (node (lf 10403029131) (lf 1008908582051905594) (lf 15838576744) (lf 10403029131)) (node (lf 1387172460461703188) (lf 1135030259721961524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778331) (lf 13154115652) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 882786897804951572) (lf 2105567) (lf 2105567))) (node (node (lf 3422724115) (lf 1134986279256490000) (lf 3422724115) (lf 3422724115)) (node (lf 47834058006599) (lf 9298122893429356281928) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 990868890009567240) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 14764703780) (lf 3260709) (lf 3260709))) (node (node (lf 86322065875085) (lf 8043699236229295472668) (lf 86322065875085) (lf 86322065875085)) (node (lf 59929625468941) (lf 122608834625544) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 13556596744) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 120957688315946) (lf 3342675) (lf 3342675))) (node (node (lf 1400995) (lf 1008923970718318636) (lf 1400995) (lf 1400995)) (node (lf 66526963769431) (lf 122609103093796) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259515496) (lf 972880883000999948) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3506559) (lf 990910677894529112) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 89620667072540) (lf 8117540277710028996676) (lf 1335429)) (node (lf 129205167055019) (lf 11677925422) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439131) (lf 860285396771553322) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701))) (node (node (lf 81000834017453136196747268) (lf 13423370312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9224227824150620029082) (lf 117660227125306) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564909216) (lf 1062960575552520266) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657838145) (lf 9003074038853966594068) (lf 8657838145) (lf 8657838145))) (node (node (lf 1243022086335799300) (lf 113259361976336) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1646665) (lf 117661569302606) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 294920) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 972875381952888870) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615890572) (lf 102258474123308) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 131405532717255) (lf 860285394758287372) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 666609713215078412) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 7453376416366379712562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 112161125400620) (lf 134153707094086) (lf 2483200005)) (node (lf 25841409253391) (lf 918844280247222324) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 882803389875388466) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 765693303332323348) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1140973575) (lf 1008926174237950042) (lf 1140973575) (lf 1140973575)) (node (lf 175930450911294) (lf 14362001472) (lf 175930450911294) (lf 175930450911294)) (node (lf 1876131) (lf 1826920) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 11945787428) (lf 3293449) (lf 3293449))) (node (node (lf 1777815) (lf 10469343260) (lf 1777815) (lf 1777815)) (node (lf 1663051) (lf 14630715482) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 103366038798344) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 14093533222) (lf 3522881) (lf 3522881))) (node (node (lf 1269911) (lf 900822184887795756) (lf 1269911) (lf 1269911)) (node (lf 102158438020456222074355730) (lf 105013292859412) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 990868890009763852) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342701) (lf 7969939293626715226162) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1188959098322862084) (lf 119857706909748) (lf 118761349382226) (lf 1188959098322862084)) (node (lf 63225878470707) (lf 14362001460) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103322218701) (lf 1540191) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056891) (lf 801722104512135188) (lf 1056891) (lf 1056891))) (node (node (lf 9346855575561) (lf 918813493921415184) (lf 9346855575561) (lf 9346855575561)) (node (lf 11953940559313576148996) (lf 8265060189303468556360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 134153237332072) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 107759119400996) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 900805692213428252) (lf 12550627475) (lf 12550627475)) (node (lf 8634058123378647646346) (lf 1135030259722158176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9298240007368016167116) (lf 129754989428744) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260747) (lf 1062952877561839658) (lf 3260747) (lf 3260747))) (node (node (lf 6510092321) (lf 1135017065582231596) (lf 6510092321) (lf 6510092321)) (node (lf 119311441748119) (lf 990896931314827284) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 765688909446594572) (lf 8121147479) (lf 8121147479)) (node (lf 3449251) (lf 1062957276816310340) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 109964249595968) (lf 9003074072938827055186) (lf 13624270987)) (node (lf 11437512784544503578662) (lf 524342) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827035) (lf 1004421477313478724) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 9002902902068126203924) (lf 2056415) (lf 2056415))) (node (node (lf 10403094675) (lf 7379535378184181071888) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 9298239987019668127816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 81366276538376) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 990910671452045348) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 7896134290838605381660) (lf 121506572230797) (lf 121506572230797)) (node (lf 130306960629963) (lf 1826824) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943823) (lf 14764703752) (lf 16040943823) (lf 16040943823)) (node (lf 3211609) (lf 972870984980430890) (lf 3211609) (lf 3211609))) (node (node (lf 10773348927599370608674) (lf 1135030259721961516) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1549291054346977352) (lf 122609640030244) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13872528070710125199448) (lf 1098981672567603212) (lf 13872528070710125199448) (lf 13872528070710125199448)) (node (lf 89619861766160) (lf 120958896373852) (lf 89619861766160) (lf 89619861766160)))))) (node (node (node (node (node (lf 155653) (lf 900827137522073616) (lf 108864805060676) (lf 155653)) (node (lf 56628540203047) (lf 11677384750) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564384969) (lf 122606955348006) (lf 14564384969) (lf 14564384969)) (node (lf 8255135803) (lf 882782499758440460) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155085) (lf 1335360) (lf 1062970465587101788) (lf 1155085)) (node (lf 11585104751532957909034) (lf 1008918473160097846) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12987084341976450695256) (lf 13289119814) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958079) (lf 9932963860) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 7527172381168909221904) (lf 12013756563) (lf 12013756563)) (node (lf 127008023060679) (lf 119860458373196) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 909808493555515400) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375405) (lf 1062970465587003428) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 130305886822541) (lf 6980100104) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 115455700910088) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178845) (lf 972880885551136818) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1335435) (lf 10940022812) (lf 8707854102468317904964) (lf 1335435)) (node (lf 1053944578863022218) (lf 900822184887795764) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675210) (lf 12819185706) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619436) (lf 990868890815528972) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 112709673787525) (lf 13690830915) (lf 112709673787525) (lf 112709673787525)) (node (lf 16912982202) (lf 981894675969933376) (lf 16912982202) (lf 16912982202)) (node (lf 876647) (lf 14966997074) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 103365501861924) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 123154966773776) (lf 3691175955) (lf 3691175955)) (node (lf 48933166964745) (lf 138552290541646) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 134148203511816) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 118759872987174) (lf 3359035) (lf 3359035))) (node (node (lf 221207) (lf 426028) (lf 221207) (lf 221207)) (node (lf 1071978770998050958) (lf 1004413776973873164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 7969660049559096819724) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 9002902918560800620594) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221666949) (lf 123156241842220) (lf 1062958370959196230) (lf 13221666949)) (node (lf 16040452267) (lf 1008916274136809524) (lf 16040452267) (lf 16040452267)) (node (lf 12839492374438441861196) (lf 11946156082) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304224522429) (lf 81370840088596) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 9731956875) (lf 1135039058432458864) (lf 9731956875) (lf 9731956875)) (node (lf 581699) (lf 16912449600) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 16375513183) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 1062947375842476068) (lf 3326221) (lf 3326221))) (node (node (lf 118757994446996) (lf 85765531271196) (lf 118757994446996) (lf 118757994446996)) (node (lf 99739700883462732043010058) (lf 16107110512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016382146554406048989228) (lf 972875381952888840) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260741) (lf 16375513126) (lf 3260741) (lf 3260741))) (node (node (lf 1564823) (lf 123151745286188) (lf 1564823) (lf 1564823)) (node (lf 981902380672499858) (lf 105015978131476) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724918087124272316468) (lf 801717702841647116) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3482023) (lf 9002983983354093436978) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885118226436) (lf 123156241842230) (lf 120960775323736) (lf 1188989885118226436)) (node (lf 133052920774802) (lf 16912449588) (lf 133052920774802) (lf 133052920774802)) (node (lf 1008927827197264028) (lf 129755191410796) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1007727) (lf 990895282047385620) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971768328) (lf 95667175669776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 125907840311429) (lf 8265069196502723313736) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 801717702841434120) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 972886377069330468) (lf 3408159) (lf 3408159))) (node (node (lf 8043618171440365453450) (lf 109961632350236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 42336231399437) (lf 14965571592) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399366860) (lf 990899676335603720) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3457359) (lf 8707746001783609655338) (lf 3457359) (lf 3457359))) (node (node (lf 1843361) (lf 113257751363628) (lf 1843361) (lf 1843361)) (node (lf 9076798002144061571270) (lf 14965588004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259798) (lf 7969795157547918180364) (lf 135805928259798) (lf 135805928259798)) (node (lf 3391869) (lf 1062960575351193674) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155655) (lf 10939924496) (lf 8707773037675025088580) (lf 155655)) (node (lf 1400875) (lf 112161863598126) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 122608834625574) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 111060070252556) (lf 16980598971) (lf 16980598971))) (node (node (lf 24740957921293) (lf 123156241842240) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916399648923) (lf 927843783054721082) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450662432) (lf 13556768842) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067553) (lf 972858890352525332) (lf 8658067553) (lf 8658067553))) (node (node (lf 1220629) (lf 8265042144118633463824) (lf 1220629) (lf 1220629)) (node (lf 118211393151111) (lf 138552156323916) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028488) (lf 1062930883167813640) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359023) (lf 103365501861926) (lf 3359023) (lf 3359023))) (node (node (lf 121508719730837) (lf 8043744272225569259548) (lf 121508719730837) (lf 121508719730837)) (node (lf 1062962225558880396) (lf 860268902083624972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171752) (lf 120953259130888) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342685) (lf 1098981675117740082) (lf 3342685) (lf 3342685)))) (node (node (node (lf 872488965) (lf 1134996726765027356) (lf 9003074065242245660740) (lf 872488965)) (node (lf 59926403964941) (lf 112155286831156) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956382669815962) (lf 105014769811498) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824900700) (lf 103364025417748) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7526974222789667537028) (lf 1008919577168183374) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532543) (lf 13690830912) (lf 532543) (lf 532543)) (node (lf 942187) (lf 14764703807) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 972870983906312228) (lf 3285391) (lf 3285391))) (node (node (lf 1237139) (lf 8265123208911926280208) (lf 1237139) (lf 1237139)) (node (lf 57729259970569) (lf 119861129461846) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 909820588183601160) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 13153894438) (lf 3522875) (lf 3522875))) (node (node (lf 778255) (lf 131948911951916) (lf 778255) (lf 778255)) (node (lf 63228026216531) (lf 1004418175020449804) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 765688905285795852) (lf 16577880275) (lf 16577880275)) (node (lf 3260777) (lf 9002920932959310135346) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 118760812511306) (lf 4764803079)) (node (lf 1433745) (lf 981896874993221684) (lf 1433745) (lf 1433745)) (node (lf 12839492374438441746460) (lf 990896933328093234) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 139104127525053) (lf 7969759133148945661972) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745222795) (lf 7379400270195359711248) (lf 11745222795) (lf 11745222795)) (node (lf 1630403) (lf 1080987063388209216) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 120958896275492) (lf 3490065) (lf 3490065))) (node (node (lf 3959644179) (lf 963856087936040988) (lf 3959644179) (lf 3959644179)) (node (lf 120410416455883) (lf 981902374564741206) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091627) (lf 1098976173398310920) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227975) (lf 846774597889441834) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140627507527822) (lf 918844280247222316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 1062926485121449996) (lf 138554908754148) (lf 138554908754148)) (node (lf 3195253) (lf 1098976173398753330) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2885902347) (lf 927843788759089210) (lf 14764802140) (lf 2885902347)) (node (lf 64324987412501) (lf 1008926169741606964) (lf 64324987412501) (lf 64324987412501)) (node (lf 1135030266232406172) (lf 1004413780731969604) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105595) (lf 107762072190996) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 9664102416) (lf 1204243) (lf 1204243)) (node (lf 1026930679425286276) (lf 131954818023496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 909804095508938760) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 13556596772) (lf 3178789) (lf 3178789))) (node (node (lf 10477894764999764770828) (lf 9298059818845317169180) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59929625468997) (lf 122607492284424) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 945864778902454280) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 9002920928561263624234) (lf 3227987) (lf 3227987))) (node (node (lf 319523) (lf 16107044908) (lf 319523) (lf 319523)) (node (lf 9076798001593970114710) (lf 14966816804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122649) (lf 882808890453426188) (lf 70926621122649) (lf 70926621122649)) (node (lf 3359103) (lf 1540200) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 13154189380) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 119858445107246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 104576584825608357357895706) (lf 122609640030246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 118756651761676) (lf 16846250171) (lf 16846250171))) (node (node (lf 42334217674757) (lf 927851485340483656) (lf 42334217674757) (lf 42334217674757)) (node (lf 102816351084699) (lf 112162668904506) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764448) (lf 990902981514461258) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034753) (lf 8707854076080038838292) (lf 8658034753) (lf 8658034753))) (node (node (lf 1243022086335799314) (lf 8043699229632225706000) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 8486430125394151096454) (lf 9298140910026889052236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 12616761352) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 103366038798374) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615939732) (lf 95661806960684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1695823) (lf 122604942049292) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 134148204068872) (lf 16175194349) (lf 16175194349)) (node (lf 3440993) (lf 882803390479368242) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 102265520603180) (lf 120959567364166) (lf 1409392645)) (node (lf 1351139264859291660) (lf 123151745286196) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332555816989) (lf 105015978377266) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 972858889278357524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 918820095555379332) (lf 16107462768) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564859) (lf 1135019264605519936) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 852031) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 882803388063301668) (lf 3350935) (lf 3350935))) (node (node (lf 14429642887) (lf 85765396987932) (lf 14429642887) (lf 14429642887)) (node (lf 118760746303684) (lf 138552827412566) (lf 118760746303684) (lf 118760746303684)) (node (lf 68726792478797) (lf 990885382684229640) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440961) (lf 1098987168514752550) (lf 3440961) (lf 3440961))) (node (node (lf 1319055) (lf 442412) (lf 1319055) (lf 1319055)) (node (lf 12470404365078690807826) (lf 1062972117002059788) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 891789696731217932) (lf 16309182643) (lf 16309182643)) (node (lf 3195245) (lf 11946229810) (lf 3195245) (lf 3195245)))) (node (node (node (lf 108861718642823) (lf 109962102112308) (lf 134153975529546) (lf 108861718642823)) (node (lf 16107552912) (lf 981897974504865844) (lf 16107552912) (lf 16107552912)) (node (lf 139103053766861) (lf 122609104027722) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513899808129212) (lf 7305712375291212873748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892968591) (lf 79168461438992) (lf 13892968591) (lf 13892968591)) (node (lf 11953940561512800755778) (lf 112163608428616) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258149) (lf 1099000918718709842) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 13153894436) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 900805692213346332) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478226456770) (lf 1008926171352268890) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057823949) (lf 118759872987144) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162443) (lf 972880885014265898) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 1008916274136809516) (lf 6509830173) (lf 6509830173)) (node (lf 103367511432038389123694614) (lf 945860935041040404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16913440996) (lf 7305676342096147333132) (lf 16913440996) (lf 16913440996)) (node (lf 3252619) (lf 972885284268736580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476770955) (lf 1080966176089964602) (lf 16375513192) (lf 11476770955)) (node (lf 30239992635415) (lf 1135039055815114804) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 14966882372) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 8707745989688981749780) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 900799095143579664) (lf 5570207763) (lf 5570207763)) (node (lf 47834057990151) (lf 8265123239698251857992) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798631) (lf 76972793364488) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 852004) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186389) (lf 8265060165114212745244) (lf 103914386186389) (lf 103914386186389)) (node (lf 121509793849541) (lf 111063492804616) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 1062960569982205960) (lf 16175194343) (lf 16175194343)) (node (lf 3424599) (lf 11409358890) (lf 3424599) (lf 3424599))) (node (node (lf 1466531) (lf 117655797940268) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 1564708) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259515480) (lf 990895281510514700) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 3539327) (lf 118759873118296) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 837759151358033948) (lf 972885278631592004) (lf 1138823)) (node (lf 129204361715851) (lf 138550143057966) (lf 129204361715851) (lf 129204361715851)) (node (lf 138003542139083) (lf 105015978311722) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 134149814779916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86321394720907) (lf 1080973872671359048) (lf 86321394720907) (lf 86321394720907)) (node (lf 9224227824150619963546) (lf 123157785346106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 1062972121162809418) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 93461307244580) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537312403) (lf 8043708236831480463376) (lf 10537312403) (lf 10537312403)) (node (lf 48933166964805) (lf 119860592590926) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846266603) (lf 118753161674760) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 97863514603558) (lf 3408183) (lf 3408183))) (node (node (lf 270363) (lf 4295393324) (lf 270363) (lf 270363)) (node (lf 113813078204559) (lf 1004400582834143244) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 6567707499954620760076) (lf 8255348851) (lf 8255348851)) (node (lf 3162467) (lf 108863597101106) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 113260637044780) (lf 7969939304621831503942) (lf 4630683653)) (node (lf 61026049810471) (lf 927851479636181044) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057741) (lf 1004410480989077554) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719069) (lf 801722100888158228) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3154255887) (lf 1080983768276009050) (lf 3154255887) (lf 3154255887)) (node (lf 1441222253865320480) (lf 14630469696) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 15838576703) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 945853783786012708) (lf 3326217) (lf 3326217))) (node (node (lf 1319061) (lf 981870486713892892) (lf 1319061) (lf 1319061)) (node (lf 50033081294923) (lf 138553095848026) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 882803388063301640) (lf 62129722466349) (lf 62129722466349)) (node (lf 3547567) (lf 14496235558) (lf 3547567) (lf 3547567))) (node (node (lf 1269903) (lf 12482723884) (lf 1269903) (lf 1269903)) (node (lf 133605361377491) (lf 122605478903828) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 76972793561100) (lf 68727597867061) (lf 68727597867061)) (node (lf 3285391) (lf 945853785262669874) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 123156241842228) (lf 120960372670546) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 14630469684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709890863261) (lf 1827004) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056887) (lf 8707664924895688933396) (lf 1056887) (lf 1056887))) (node (node (lf 18143082815497) (lf 927820693310373904) (lf 18143082815497) (lf 18143082815497)) (node (lf 11953940561512599404548) (lf 8855355999663247949896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 1099008066416705644) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 1062957271447273508) (lf 3473693) (lf 3473693))) (node (node (lf 14698111123) (lf 10469507100) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 1135039055815180400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 134153036005384) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342667) (lf 1098981674580869162) (lf 3342667) (lf 3342667))) (node (node (lf 1319069) (lf 927853678659469356) (lf 1319069) (lf 1319069)) (node (lf 135804250415303) (lf 105013293416468) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 9002776796880513089548) (lf 8121147447) (lf 8121147447)) (node (lf 3539321) (lf 1098986073835339844) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11476885643) (lf 112161125400640) (lf 8707854113463434182744) (lf 11476885643)) (node (lf 11437512784544503578646) (lf 131948912050230) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827031) (lf 1004423676336767044) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 111060607123476) (lf 2056383) (lf 2056383))) (node (node (lf 12013707411) (lf 102264245534736) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 1135017065582624840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135255904018630) (lf 765693303332175880) (lf 135255904018630) (lf 135255904018630)) (node (lf 3309863) (lf 118754235842596) (lf 3309863) (lf 3309863))) (node (node (lf 121508719730843) (lf 8043708243428550230044) (lf 121508719730843) (lf 121508719730843)) (node (lf 121509793849485) (lf 122609640030216) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 851976) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 8707836073776157229098) (lf 3277145) (lf 3277145))) (node (node (lf 10773348923200854310916) (lf 95661807009838) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1549304248956297302) (lf 122610042732580) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056315) (lf 7453367388276404027404) (lf 2056315) (lf 2056315)) (node (lf 89619861782544) (lf 1098999267974873180) (lf 89619861782544) (lf 89619861782544)))))) (node (node (node (node (node (lf 286725) (lf 918823943845543952) (lf 7969885260326791331908) (lf 286725)) (node (lf 56628540137479) (lf 11677466670) (lf 56628540137479) (lf 56628540137479)) (node (lf 15101272265) (lf 122607492284454) (lf 15101272265) (lf 15101272265)) (node (lf 16980599027) (lf 8707745985290935238668) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944059559947) (lf 548928) (lf 1099008059235991656) (lf 15944059559947)) (node (lf 11585104751532957909018) (lf 14630469686) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600517664) (lf 13288333382) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 129752305074196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 109960827043856) (lf 14161240211) (lf 14161240211)) (node (lf 118210990497927) (lf 123158993305676) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 9932275720) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391789) (lf 129749620686884) (lf 3391789) (lf 3391789))) (node (node (lf 121508719763613) (lf 131951865233436) (lf 121508719763613) (lf 121508719763613)) (node (lf 130306960629901) (lf 129755190755336) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 118754235842568) (lf 1974385) (lf 1974385)) (node (lf 3244381) (lf 990895284060651570) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1335443) (lf 981874339434151964) (lf 9003002007648207601732) (lf 1335443)) (node (lf 8633913991695749628042) (lf 12482723892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191345281055680184474) (lf 11409285162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619420) (lf 8707854071681992327180) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 112710479126669) (lf 1008918477656555596) (lf 112710479126669) (lf 112710479126669)) (node (lf 138551150198940) (lf 1008916274136809536) (lf 138551150198940) (lf 138551150198940)) (node (lf 942183) (lf 14497079384) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 882798990016725028) (lf 3187075) (lf 3187075))) (node (node (lf 5838659603) (lf 131951059927056) (lf 5838659603) (lf 5838659603)) (node (lf 57729259986953) (lf 8265123242996786741326) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 311304) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 120958896275494) (lf 3391803) (lf 3391803))) (node (node (lf 221199) (lf 117653515960364) (lf 221199) (lf 221199)) (node (lf 1071978770998018190) (lf 12818939916) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 8117234002149041668108) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 111062620389426) (lf 3342691) (lf 3342691)))) (node (node (node (lf 107762072780933) (lf 131952334995500) (lf 1098987168515031110) (lf 107762072780933)) (node (lf 16040452239) (lf 1080973869248479284) (lf 16040452239) (lf 16040452239)) (node (lf 12839366271999406604316) (lf 14966734898) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139104664527069) (lf 1062930883167961108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9731956871) (lf 138549404860536) (lf 9731956871) (lf 9731956871)) (node (lf 614467) (lf 1008926169741606976) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 16376389748) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 107764756545572) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 900805692213329948) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 138554572243056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630434348) (lf 990889780730806280) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3293509) (lf 1062968266563715110) (lf 3293509) (lf 3293509))) (node (node (lf 1826967) (lf 131948912050220) (lf 1826967) (lf 1826967)) (node (lf 1089988771729391762) (lf 122608164175892) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798452) (lf 103363488563212) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3506545) (lf 990889781536456754) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1138699) (lf 138549404860470) (lf 14496366680) (lf 1138699)) (node (lf 1089973376418857106) (lf 1008923970718318644) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232520860) (lf 134153237921908) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 103364025974804) (lf 974959) (lf 974959))) (node (node (lf 9731956877) (lf 79169132593168) (lf 9731956877) (lf 9731956877)) (node (lf 1026932878649893058) (lf 117661166649416) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547845) (lf 103363488350216) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 108858631045156) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 8043681221830785957916) (lf 1286173) (lf 1286173)) (node (lf 59929625469003) (lf 14965587976) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 1062957271447273480) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 108863060230186) (lf 3490127) (lf 3490127))) (node (node (lf 15100813457) (lf 14362001452) (lf 15100813457) (lf 15100813457)) (node (lf 8191327264458147414166) (lf 122606955348004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 8117369110137863028748) (lf 66528440393833) (lf 66528440393833)) (node (lf 3416479) (lf 14094401618) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 963877532305375248) (lf 115461874925636) (lf 155659)) (node (lf 32438747504683) (lf 8265060175009817395246) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626206978123) (lf 122609103093798) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 8117477196528920117260) (lf 16846315739) (lf 16846315739))) (node (node (lf 42333143965709) (lf 131952334995520) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001394393267) (lf 12482773050) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474265) (lf 14966931530) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067521) (lf 8707836061681529323540) (lf 8658067521) (lf 8658067521))) (node (node (lf 29139004465171) (lf 900799098364952592) (lf 29139004465171) (lf 29139004465171)) (node (lf 127008023044231) (lf 8265105227498765598796) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 1098959680723648520) (lf 1925227) (lf 1925227)) (node (lf 3408175) (lf 11408850982) (lf 3408175) (lf 3408175))) (node (node (lf 121508719730829) (lf 8265105201110486532124) (lf 121508719730829) (lf 121508719730829)) (node (lf 1062970472097464460) (lf 1004384090159480844) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657395039200723052) (lf 1062970465587003400) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3318163) (lf 107764085456946) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 10939170860) (lf 111063962566726) (lf 1409359877)) (node (lf 59926403915789) (lf 113254932676660) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810525) (lf 1062954526829281322) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 882786895388770324) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 918813498284261508) (lf 1135020366734786638) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 516155) (lf 981896874993221696) (lf 516155) (lf 516155)) (node (lf 942115) (lf 14765514844) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 93465468026916) (lf 3293443) (lf 3293443))) (node (node (lf 1237127) (lf 9298140877041540218896) (lf 1237127) (lf 1237127)) (node (lf 57730333745161) (lf 123159664394326) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930667) (lf 11408850952) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 972885277557686310) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 138546787024940) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033618214931) (lf 1004421473555382284) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 801717702841630732) (lf 16577880243) (lf 16577880243)) (node (lf 3309929) (lf 115460666966066) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4765048839) (lf 102265520603188) (lf 120959835799626) (lf 4765048839)) (node (lf 1974447) (lf 1008918473160097844) (lf 1974447) (lf 1974447)) (node (lf 123709890977997) (lf 1062954527366152242) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872513900345131228) (lf 765693307493105684) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13892706443) (lf 85771570872336) (lf 13892706443) (lf 13892706443)) (node (lf 1663171) (lf 131949449314368) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 115461539561554) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 12617318436) (lf 3522833) (lf 3522833))) (node (node (lf 6107127827) (lf 981870486713958428) (lf 6107127827) (lf 6107127827)) (node (lf 129207314784459) (lf 1008923972329013334) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057873101) (lf 107764756545544) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260743) (lf 97867943788586) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 927851479636181036) (lf 1318945) (lf 1318945)) (node (lf 65426915254343) (lf 12819005460) (lf 65426915254343) (lf 65426915254343)) (node (lf 16913441010) (lf 6567806579146423091212) (lf 16913441010) (lf 16913441010)) (node (lf 3277173) (lf 9003074055346641010738) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033517067) (lf 12483584058) (lf 129757136912476) (lf 5033517067)) (node (lf 64324987297813) (lf 1135026961187029044) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 13153894463) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 7969876226739257507860) (lf 2105591) (lf 2105591))) (node (node (lf 1543675923) (lf 981863889644191760) (lf 1543675923) (lf 1543675923)) (node (lf 1026932878448541828) (lf 13422755912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 9395339272) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 14093533220) (lf 3195173) (lf 3195173))) (node (node (lf 10478164982626875818004) (lf 112160655638556) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 51132458639373) (lf 14966816776) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 972886377069330440) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 115460130095146) (lf 3277139) (lf 3277139))) (node (node (lf 352291) (lf 983084) (lf 352291) (lf 352291)) (node (lf 1777753) (lf 107764957872164) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 909830488217698316) (lf 66528306077785) (lf 66528306077785)) (node (lf 3383707) (lf 15839232108) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 1134996725959720976) (lf 129755526299716) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 123156980039726) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510733439179) (lf 122610042732582) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 120955675049996) (lf 16846119099) (lf 16846119099))) (node (node (lf 42334217805837) (lf 927851487487967304) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010609527555859234970) (lf 8265060181606887161914) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005191840) (lf 1004423676739420234) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657969249) (lf 1062930883168501780) (lf 8657969249) (lf 8657969249))) (node (node (lf 1243022085866012676) (lf 8265060158517142978576) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8486466154191170060422) (lf 1008918474770874444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 107756703219720) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 882803388063301670) (lf 3326259) (lf 3326259))) (node (node (lf 8117414157133615939724) (lf 11677319212) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12322920488879339945998) (lf 860280996711710732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 1099008059235991560) (lf 17248952557) (lf 17248952557)) (node (lf 3473761) (lf 8707746006181656166450) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483134469) (lf 10939269164) (lf 13288407110) (lf 2483134469)) (node (lf 1351139264859242508) (lf 131948912050228) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 68725718605901) (lf 122608164421682) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180221) (lf 81370840072212) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (node (lf 1564847) (lf 13825065024) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1564776) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 891810587452260388) (lf 3178761) (lf 3178761))) (node (node (lf 1237141) (lf 85766202294300) (lf 1237141) (lf 1237141)) (node (lf 14497161414) (lf 123159932829786) (lf 14497161414) (lf 14497161414)) (node (lf 62129722662957) (lf 1062942977795899400) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473729) (lf 13556596774) (lf 3473729) (lf 3473729))) (node (node (lf 1564833) (lf 123151745204268) (lf 1564833) (lf 1564833)) (node (lf 12470512451469747699730) (lf 1098983321835044876) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 9395535884) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3244397) (lf 129754318340146) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40133315338247) (lf 112161125400628) (lf 8707854105766852788298) (lf 40133315338247)) (node (lf 1466419) (lf 1008919572671742004) (lf 1466419) (lf 1466419)) (node (lf 121510733389981) (lf 1540159) (lf 121510733389981) (lf 121510733389981)) (node (lf 9335178535360133824700) (lf 97866467393556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7600842263877932630150) (lf 79169132527632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11953832472922519257092) (lf 7896125307828606435400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852630117) (lf 1099000919121363032) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 972885277557686308) (lf 3293461) (lf 3293461))) (node (node (lf 12550643867) (lf 10469425180) (lf 12550643867) (lf 12550643867)) (node (lf 8043708269824413548682) (lf 1080987063925211232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091597) (lf 120958896275464) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195211) (lf 990895283523780650) (lf 3195211) (lf 3195211))) (node (node (lf 4362346513) (lf 1080973869248479276) (lf 4362346513) (lf 4362346513)) (node (lf 119311441748167) (lf 1004418175557320724) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 93467883945996) (lf 8121147507) (lf 8121147507)) (node (lf 3375481) (lf 990899682778251332) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624254603) (lf 1135009371618508858) (lf 134156257230956) (lf 13624254603)) (node (lf 65424633258023) (lf 12482723894) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 945863680263340100) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 9002893894868871446548) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 9664118800) (lf 5570453523) (lf 5570453523)) (node (lf 98531217821735768226848834) (lf 981894677983346760) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 1062926485121237000) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 15838576676) (lf 3326245) (lf 3326245))) (node (node (lf 121506572230805) (lf 9298077833243826683932) (lf 121506572230805) (lf 121506572230805)) (node (lf 130305886871749) (lf 1564680) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 14093533192) (lf 16175194319) (lf 16175194319)) (node (lf 3473751) (lf 129753781469226) (lf 3473751) (lf 3473751))) (node (node (lf 29140078338053) (lf 1008926169741606956) (lf 29140078338053) (lf 29140078338053)) (node (lf 66526963769417) (lf 778276) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164312) (lf 103363489103884) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 734172510832263184) (lf 1062968271932588120) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1204359) (lf 89620667170844) (lf 8707836088069808390212) (lf 1204359)) (node (lf 837765199679471754) (lf 442420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510733373595) (lf 882798991828877354) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084829) (lf 8117540246923703418892) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 112709673787531) (lf 1080973874818842696) (lf 112709673787531) (lf 112709673787531)) (node (lf 9224227823600260169882) (lf 918844280247222336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1099000918181838922) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 12616777764) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537312389) (lf 8265069165716397735952) (lf 10537312389) (lf 10537312389)) (node (lf 57729259987013) (lf 123159127523406) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 120952453365768) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 1062947375842476070) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 109955995041836) (lf 270359) (lf 270359)) (node (lf 131405532684431) (lf 105015978065932) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 846758103201513484) (lf 7852679251) (lf 7852679251)) (node (lf 3195235) (lf 7969885250431186681906) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630814725) (lf 1335340) (lf 945864780378947654) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 13422362676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555702301) (lf 909832140035276850) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719037) (lf 882786895388786708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5301739535) (lf 1135026963804553306) (lf 5301739535) (lf 5301739535)) (node (lf 1441222253865320480) (lf 15033172032) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990887) (lf 15838576735) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 972875381952888868) (lf 3178765) (lf 3178765))) (node (node (lf 14563942549) (lf 1008892084880769052) (lf 14563942549) (lf 14563942549)) (node (lf 58829979639883) (lf 131956428636256) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792233005) (lf 891810587452260360) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178821) (lf 14764703782) (lf 3178821) (lf 3178821))) (node (node (lf 1564827) (lf 109955995140140) (lf 1564827) (lf 1564827)) (node (lf 120410953375891) (lf 860280997248581652) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681444) (lf 1062926485121433612) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375473) (lf 8117540267814424346674) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205138888510980100) (lf 138549404860468) (lf 14093713490) (lf 9740205138888510980100)) (node (lf 92487031319405306755432466) (lf 15033172020) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103322218653) (lf 122609640898642) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 882808890990297108) (lf 1056879) (lf 1056879))) (node (node (lf 1224988445433233416) (lf 9664036880) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 125907840344261) (lf 918844283200045128) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 666609712007053320) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 1098986069003108388) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 1008892084880932892) (lf 12550627467) (lf 12550627467)) (node (lf 1679437) (lf 105012755791880) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 891820483057057800) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359055) (lf 107763548586026) (lf 3359055) (lf 3359055))) (node (node (lf 10805813393) (lf 13690830892) (lf 10805813393) (lf 10805813393)) (node (lf 119311441649815) (lf 1062954525352886292) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 846774595876175884) (lf 7986667575) (lf 7986667575)) (node (lf 3187075) (lf 13289095238) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624369291) (lf 112163272884288) (lf 9003002018643323879512) (lf 13624369291)) (node (lf 11437512784544503480342) (lf 13422362678) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827023) (lf 107764958167108) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 115458653700116) (lf 2023663) (lf 2023663))) (node (node (lf 14161191059) (lf 900799095143661584) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768159698950) (lf 113263388508236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 801722100888010760) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 1062968266563715108) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 8265069172313467502620) (lf 88521223348365) (lf 88521223348365)) (node (lf 130305886871693) (lf 122610042732552) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 15838576648) (lf 16040911055) (lf 16040911055)) (node (lf 3293529) (lf 1062942977796407338) (lf 3293529) (lf 3293529))) (node (node (lf 10773348927598900822020) (lf 900815587817979950) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1549304248956297288) (lf 12818645028) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 8389615731) (lf 107761535320076) (lf 8389615731) (lf 8389615731)) (node (lf 837759150552727568) (lf 129754989428840) (lf 837759150552727568) (lf 837759150552727568)))))))
set_option maxRecDepth 524288 in
private def p30681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1134319859a0c6218ac2cd06290c46166831086270b341894359859e0d621adc2cf06b50f2616883c887cb11f41f243e788fa0f9a24bc479092d10b623d842c885311ec214442788f6109a215c47b0855424e1679092892b11e424a449388f2124a24cc479093146462029190a30b0b448c2504183e64102887c1f5221d46b602290aaa3570e042b146e58dca06ba8d4c03d05b5456607a91588e3f1f6c38f51a782ae06428d2c0f322b1468e12180790445468636b87d0a177139485d519f8a9a154c265519d82c242ca8cdc0d1019a00a216dc2c305b50f1e16883c6a32304c48c846e18e7a1b828c7c1db231d46663068298891b11c4246519788fa11e420445738aea15cc265519582a600a28c9c7950fb31f6c3ec5159858600f408b915905b50f1e2da83c6a32311f42f1830507d50f1e08483c6a31f11c434d848922320afa8c6c0412151462e23c840703ca1a7c24b50d98086436214dc2b505350bbe1ba82eea31307740dd8194a30f03fc1e4518588f611f41e1425d83e209728c1c2d101fe0f1a8c0c60d0535444e34e9112a2ff0b441e3517d8a1245ee03091798f5e1aee3c786baa2ef02f4120429d856a0a728bac2b50c1a0a728b9c157032d410629580810449401e34485bd0c4d389e26985089c1f16042be84ca85af0b0c16b496183de01a410b449b8d42126a482c90512c202344e64e039c06407419390069c070cb419090409bfb37f47078e0306c6389a707cdfd1c1e0d847034e11865a134c16d4e0f86ce37f67088e0f06da37f28b8c68b0c4d45be09883e8a2db0ad42d385ab053d40961b48365204945ae01c9162a2d306c40dd8144a2cf0ad42d385ab053145960f7806f042d458e26c82dc8e8f1e3c3a3516181ea00ec13790d322bf431c08b46d78f1e1b5a8aec4e30c9217328adc64b0b9d45663a486d98e5e1b628abc36d06de33da30cc4bd097e18623bbc4750ebe1d943f787c50d8e1ddc070819f07a50af634782bca2ab11c434b848aa2a7136c28b81ef00d243bc10a9151a1861bb28a7c2cd08fe11f418c46598b4203cc2e3865904bd1c563ef8714a29b078c8a5c0cb01d545268a4901709ba41da8a4c4d709b240628a3c109079509f6158827ca28b00cc16c805d80ba450e35c874085830ab4160514180660b6289fc2cd00a2035418c513da0220dc470a513b80ee0d5a89cc15902aa0d5a89bc7310e1b1fbc3865135836e072407551338f261b6e3f386daa197432c3af51318c12181c26540b58a461612058c0b1002e02d2897c07706b1448e896901722464022896d12d06ca0d8c70d512da0a60dc4706512b9ac244a66bf83631ae5449e0d380e0a24b182c22c8654a2470dac1b18dfe874b11fc06a83a4a24301dc1ad511f9ac235fc1b88ceea23b447480b836f1c3544761b683731bfd446e70b906f06e2404a88cc7390f331e6c3cc42c183b60b0288bc04101f200a288ac60502a20a1a889c5730d0d444602282eaa21f16d40848264833716942e84199833206c40cd510d89aa07fa885c4f7009e0bf2884c05f220f1bbc35cc7e10d71441602081890241440e0268060a203059c87fc40b21fb186c23550fb8c1a1a1a87cc69d0c9d43de3db86f0a1eb188c1b98548a1e71a9c39f50f18c46171a877c1eb006e08bc10050ed8a2a1512875c167023143a628b822d0a89439e14881cca1cb0b642a490e38e861ede3ea87b68a6314c428346b18e8e1ac4870c6f503f91ab635687cf0b8d1d563aa87df0e7d437e0b5809aa1bb137401e82dca1b7131c25b90d987060bba86bc5b30c2e099a86ac0f50231434e26f826f0401434608c90c78de61b563de86d48d7f1d543ef86bea16f1c6c3f787d6a167182c21450a980ea02aa37cc4790935152e16786f88a8f152c24f85468eaf04f409b81cc8df714541b385488df314ac04083588d57129428340f981f603e40e64007800e42a48598031218a0b2c01582ef0062139477b46598e2a1f7c3e54009a18e1be2003c0bd017e0364018802f215238cc85b90b300620024001865906be0de47768515068e1d5c35586fb000e3a821d2c5830749196601580b503123b22174c2cb05d1195e32b866d0cb1433e0298028a12f07d484b46ff88fe0e9235ac6b50dfd42be37e87518f1e1d42380d0af0e01433633585910fda432e3f787bea1931f7c3aa474b85960bba353c6a70e95001e003800109e20822863c7df0f5143161c28ef6a1570b2c85550c38fbe1c02860c023024142fe09881cc8edf1ab43b750bd89de0bea85dc38105dd1eae35587aaa173142425385bea16f00c477a50b58eb21f543b642ed85960bb2859c03300623b52858c755215f1f7c3d950ad8fc21bea855c4e705dd42a6018802d1b6d429e07e81208e071bec3f08702a14b1f7c37c50a389e21422850c0ff0241427e3cb86cb8f8a1b2a2b2c133026a00a22b0c565096a158284ec12f025a00a284dc60b02b210a284cc0bd01c50afe15682be8bab03f413245cf8baa12dc2e7509781fa16ac1325095836606ec0cb509382aa05641ad509186e23f42847c1b5037a065a6b7c31f065a0ca46b741fd83d607f2846cddf1b6209ac6fd508980864222845c0410241366683e908b005a00c46cc508ba0fa33ec01b8cdea0fb00bc01a803b19c1387e70f8e2306de41f270fc37106da387a844c37905dd) (ReplayFast.packedGroup 6 0x489293ec45b093149ee84f9242a4f3078422e923ca4ef0afc0b892758dbe1ce2939c0bf01c149c690d82daa4df15b405f86cea4db04c41f6526b8b5e1792934c15302aa00a2933c5a923051b9e36586e68ec31e043b047bf8f7e163a932c15722e9498e27385d0a4c319bc33b8654a4bf152492ec6c50f75496e3479230a4b31d7c1cb52578bc21a1a92ac33d24a715c41cb52518b5e1a1a927c571047d4936284924b8f561bba924c7390f321232923c60b08a21952922c6a50dda0802921c0bd01c14906220923f8d1a122a91ec6a1093148ee2908220a473139c17650bf88fa42fa91bc68f246b0afc31492338f9e1cca918c1d7012248128fac11f23e948be3ba83d2a3db1a7c8f6522d8c1647860ac91e0a457076c8e15161a2c2163a914c56f2401489e34f845b244b079424c522386760e5a910c04305d1480634c9200a43f1a7c22d91daa43b069c902521b8dee1d2290cc70d0d8d485e302833d082948560618398a42714ec3675211888246ba907c1d30882470a8e4c617085946be0ea808d235e47243cb81a70d960382906c5df02560f4a8dfc56d237d482e05f8399064e1642904c01904c9481e05e9205857e480e8e680e0a40347448ffd16b0b1d47f60b1842a8dcb1b6c37251fb8dc21faa8fcc22f1bad47de0a88605051137666ec822f1ef947d608e8028a3e706d40e18144a237446c2455127a24e05c28f8c4e505cd47be8e682bea3db078422f8498a3d7078422e8498a3d3056421551e78ada0e5a8f2c1bd01d5478e0a5843b0c0210528f0c34d0855477e26d822f21de477687b8548a3b7079c24c51c983aa47228ecc34d0749475e1a691d582c6185c21551d386020e8a2c9c67f07d516362c9865f0b1947460e991cf8d320afa8e6c6cd0e7108de15f82370e121cda8e5c69b057d47268d791c7a26605c28e2c14b02e1470e34d91c1857e446424551bf817e0e5a8dec7c30b2146ee03b80b2a37305c4899848aa36f182c21551b58ada45de1798398a2d71cec3e4516383ca101c37c5161891a454e3cc87c6a28b15c412046dd8d961b728a0c76f0e8944763008412a23718a43e78792a227029c0c946e980f2020437f46af8d5e1ba23d3c1af0f4d1b3e070858f0d9e1f22886c5770b3143d618083eaa1e302fc07150e5841a0a22869c1090b6a099a85ec62709ae18a285cc2c321c9426626890b88cb307c432c502585864512708c02f022d1fd626b90f08fe7135c87a47f1a23a446a3f7c36b20491fb61b8916a8fcf00cc70847e58c12444a177c2cf05dd1f861599176857b0ab415e47df83d645823edc2c322c51f5611791528f8b0b0c8a0479b858a42f23c7c03b21a51e0e0f5910c83f307ac0fc423f856608fa109c1ef0425085e0f78216842b07bc10a434b858e0d2a39ec1d72131122e238848a85ef0b1417b42fd858a0bf213fc2b104fd082e0f6820a841307b41044241856609021a3c2c7068d09ee158827a850b0abc14241ff83d607fa0fdc1eb03f508060f5820084bf07c412f42bb855a0aea15cc2ad05710b6616182d885ab0b0c16a42dd85860b721dbc2c9076d0be616282f885f70b1417d42ff858a0bfa1d9c2c907650eee16483ba876b0b241da441588e610521cbc477072d1cee39e873a8e5b1cf439647238e7a1c8a389c73d0e251b3e39e86ce835f1e6c0d746df8f361b7a3b3c79b0ecd1cbe3cd87828d9b1e6c36640138e5e004a37bc72f0ded1b1639786c48d7b1cbc35e47178e5e1c5a357c78f0d5d1e2e3c7878a8eff1e3c3bf46c38f1e1b0a3b8c78f0ee11f0e3e287c28ecb1f143b247098f8a1c223bac7db0ee91f3e3f387e48f031f9c3c047278fce1c9a383c7e70e0d1e8e3f787a28d671fbc359475f8fde1d7a392c7ef0e491c6e3f7871a8f7b1ef43e747898f7a1e223bec7bd0ef91e1e3ea87868eb31f543ac46c18faa1b023bdc7e10ef51e763ef879c8d4b1f7c35247698fbe1da2335c7f50cd51e9e3f9866a8f4b1fc433547a38fda19aa258c7a309611e863d084b08f3f1e7c258479d8f3a12c2375c7a709611ba63d284b0835f1bac0d746e78dd206ba371c6e7035d1ace37181ae80271acc00946af8d5e004a354c6a900251a963528012a3670e4c1ad51b1808a1d2a143c2af050d0a261578288882711cc20943d588ea0f521e9c47507a50e6623b8398868b0b1c1a24349858e0d221a1c2c706850ee616483b8891311c4244448588e21212243c471090d468e0f991a2a1770b2c85d519d88f646728ccc2b5233142ce23d90b2893711e424d50d9859643628b7c47d22dd460615a9180a30f0b448c351af83b24552160c69b0581459628c9164a2730b3c89c513b859e44ea8a3c5b5228d44861679120a1bb0b0c86e50ef89b643ba86bc1f521ad44561579114a25f0b3c897510b858a442a86dc04321b544461659110a137116484d424b856e092a1d4c47f0751087e0f9821e844707cc111422183e60882844c2cf21110bae16582ea884b11ec21242e785960b9a1aec2cf06b90d5e167835686ab0b3c1aa45d583ea17521d1c47f07450e8623f83a0874f11fc1d343c385a20f0a14fc2b5053d0a6615a8298852f0ad414b422583e60892130c1f504c109960fa826487970b441e543c585a20f1218bc2cd062d0fb623e83ec87d711f41f543e988fa0fa2131c1f504c5099e0fa8266844f)) (q (ReplayFast.packedGroup 6 0x289e270803f04560d8c16e87490dee0804134934f144d0816645820517822f7c62793e389c200fc13493e183fe4f76079915e97ab4c8408c4bc18c924f72102c4e1007e08ac1028bc127be1bb437a87690e8e0b741af836d17b6063c325846b0816105c5ea825b81ee096a9efc4e1007e07f2102c22b09c200fc161934f144e09a410082050dd9289e270803f189a0db450fc6b105b9096e2d183b8840b30440f682b5056e287c5138a0104b608129eec4e306fe4f6e28f8562a65b138c99653d9896a17429ebc73b0fb94f560a08338a6ab0df49aa471784be1c5c37553d38e760afa9e8c695057d4f3e20b80ad07914f163a486d902254ede25a85cca68710341dc4bdd97ba2fd266dc6a50da1333e1af90dc98ff42941044bdd97de31fc9df93b726862f746678cdb007e4f1266dd3c319b54f3600c8023015d4f2e28b8544a793007405740ad8032008c05653c78032008c05953c584de4f029e1c2b5267131fe9db8c7ea78307fc07a915e840b0814108879ca77f0ad495653bda6ba1f4a9c7c4b7271d4ee60258060a76f0ad49568bcf18e24edc9dc53bb81ea045a9dcc03f0f061bd43a382c30fce2dda9dbc2b504de098c2d58cc2a6c30dfc9b053b58dee1e0a9d9c22f03f94ec628b87f2a6cb4d9499a50f7a1ee15129d7c545270e1eea9d6c32722054eae02f91790a0d4ea619b82eca74f136c01881fca63f1a1433a931ea74b13bc2834bbb80762eec5b053a38b5245fa9d0c1ff24360b629cfc18901654e76261822680bb00cc02e82daa73700cc9be4bff897a158a5f7cbff09aa134c5f74bff98fe13845ff4e27865a389a9ccc0f70d49156e27185cb0986156a9cbc4b3097a157a9cac0fd04cd4e4e0199102a723147c897538f8986158a2e6c4c30b994a7e01c82d9253e4cd29c6d27103fd4e2e88381fca71301a404c53878dee07f29c2d37d05b14e0e0269106a7030ad415b937f8a560204113537d8e921af4030537b806209ac3c15379a6261fd23cfc79f0a114dde9258506a6eb145c3ce4bbb806200bc5dd537380321d2a9b8c6a50dda07fa9b2ccaf02d62f3a708c0f304da4d948d08e10a6cb13441369364a6df137c0ff536d89aa49343c1536b84d607fa883d10700c14da688381fca6cf11dc06181aea18f03cc13490c6a6cb16849a6536389be336a3b8c7710de94d8628f9120a6bf13943a546fb89b6080487b86faa6bb1bdc0ff535b8082062c8dd53598a8a1eec37b81faa6af01ac37a86c301350bde27782f6a6ab105c890535380de14641a4535180d6026a9a7c18f056a192c154534d8bde17129a5c4e721b14d261c2874aa68f16a42e553458076045a9a1c2b521a54d06021874aa67f1edc2a146c18d820262175c38505d54cf615a82b7264d48ee15a82b724754cee0c482a2a67316ac1315337a4ba026a99ac06901351b0636086f0a66719242e753318316422a997c6470b9d4cb62d486470ba54cae15a82a4a65317bc531532780ea087a863c117218e1e0a992c4e507020b9a17ec32709de013417e532380764c6a990d0c703fd4c7e2cc931d856e095298dd15f03fd4c6636b8116a62f080498ac5c526271ef437953118c920a92987c5a9230d4c3634c930b83ae4812984c4bf062a4c1e1e083eca4a316cc92853058c0618a20fcc03b03f14c0e35286d1022d494e0619252a60304c40a2476583b202fc3b2848ca5ff018497ed10703fd0b5e025803300c2450c16b50cf839a4b8c86752fb82c6185c21452f9818a031c014527d8d3e49f297bc1490c060a1a97ac33d209d125e0f08496a5e7079c37c52f183b249ca977c1d9091909fe2ef812b04fd4bb62208170a5d71bdc37552e989c20b6a88bc07503e6445a8e3c43b168512268e38488927b10cc220893ca5cf180488d52e58bb617d282bc1530321402e6fe87ef20160dc482b52e3820e040c0e6501b832e45cc0aa82249c3f387c80d52e18d1e180421b9234a5bf0ad40ab81cca5bb114c24c52db82ae0a7296cc40705d94b5e0ac834f085548be09585df245e1cd2949c2230af64a4a8e5c1db0e62472a96ac58301aa0e9a954c12b25514b4e10791f6a5a3076c107860502a2472c14492cf8e4e1cca966c0752597148411147058ade083c11a87050e121c3439b823f0342473a932c2a124c948b622a922ca593083c11a87050e121c3439b823f0cbe0afa963c15723014b162d585d0a5870d440b191fd05394b060de91a305391efe3d187bea24f074436686df224d4afe04781d1257b490495dd09f01c149be34b81d924dd1c8609585df035e1c8413e46e78dce0382958d2b102ba098295cc4e30b994ade025820aa563443c9588262a56b14a411252b38c0218a286bc26721ae16d421452b18b6610a23b2c3970eca1e5a957c25922294aae09592aaa55b03f413052ab88ea0abc2ef825904fa1c8c335511b8d1a446a954c5df04f90d461a8816108554a9e1a692a68ec748bc3b152a78cda19c421581bd0dfd1abe02584f10d5d4a9602080aaa54704c487a52a1837a10aa3cfc7ab0f3d4a7e3628748a53b1eac3a0529b8cfa195294cc1e124794a5e2038494a52b010c85d52938a561bfa948c4fb062d4a3e3509162a51b155c2cc528b896a130c2e851fd8446087c29591fca513094c2b0528783ba0652942c22b1ea54a0e33c8598a50341041c4527f8d3e) (ReplayFast.packedGroup 6 0xb72990c46526420642a0dc01907894ec611693b0931711e423d898b167a10d45a1541988f611fca0bc0810a560d72a0ac5ab04cd504e1ba940aa823192c233540f8c36119aa06c01d0155502e23d847f06ae0d5400b84b50e95502614582a4a80f11f423d9146a80b00741ae540385160a8a50fc03f143d50061b782dca34346842e353ff83b2481605f9204a49f030c92753fd86d205ac4b853fb87f64fe63bd8740a7ef1a642b681d727eb46f415f53f3a2a616428ded1bd0e6d4fc69198626a7df4da403253ed88f211f465593eb87ea0fdc59753e98e924f9e35e9102a7cb09a45ce53e388fa11ec9da53e18b5246129dac0ff0789451e1689146a75b19340c68466a6df09bc0ff535d88f611fc9a6c51f06a94c8623c847b0c9a118a90ec443011e0744345921d24ed4c6e4c5929d8866260a91ac61702c60a728f2c68f0c0248d28afd1930be943ee34e90faa1c34a742834d75a5c645fa6abc1b123c93546268934c9a830a041124d37809e082269ac22f0f1d34b639382869a2708a469b4cff99fe09ac1368cfa99ff33fc1378d128da31b446c047d38986089236ac6c321c11b466ba80f50fa600ac00b859f22be0ddc1c08d1b03d609bc69a816b2636435436886d50e2a1bcc3c782291aa234b4290822505020a2c12f8d409a6b09bc2cf80f5022e1f7c36882290e2a355c69a8521044a0a04145825f1a8d4c6e2cf80f502d6103486a83b90ed21b428afcd750056457c691826f09be4f02981c6d70225457e6ba8d1b01ea00ac137934e8fa701143e98d06a20319fc2cc50ad875610bc8564d75808a341a3e9cd751b021f4c68d50fd8c161092856c425081a0da45824ee1881a2c123e9c59f01ea0b8c01581eb04de137c77087d321aa1b4436a86d70ed21bcc3e883b90f1e171c114861b0ac6148428f8d35081a34b23e9cee10b3e0b8c0b587d3210e34d411487dea10f14842b147d389be09bc0f5861b0b8e1f4c37b878f012e292a770c02b1dc14116290855e9dc33b84137936e9dc3137c137859f01ea41126f5c4d503f9363628f83589aeb00ac00b8d811a36167c07a826f09be35d46c990ef0dda1bd437987690dae1ef41dc90d50fea171c205816721fa36326bac4df04de167c07a8deb1aea363c77090458dda1bd437987690dae1ef41dc90d52202171a770c26f0f0535d613781eb0b3e03d40b590d50da21b543b486f307721e3c205840d045235d469b8e2b8a560d6a6f5c26f01ea4d3a172d24b03f90b8e021804509ce139417282e308d536be035836b013134260a1813b03993416231846d0da705642164501801a0182235c02b0032005c00a8e2b0da611ac2808da28f37366c2a2c4f100960822280ce87096a13342598e331d1208bc0fe86f10f6e1bb40f582c90b3e1e6c73e851506d61e742a2850115a9340615082668f37167c11781fd0dda1da4353835b06b2102c1ca83b9076600341e683170f3639e2676c26b1cad313e0358515208911ae25b84b5099a343467d8d0f19be08bc2cf8c4f21de1bb437a86f321861da436187bd0b8e186c3118d011a1233b467f825b08160d6c2358d0502ce01ac1b5809a99db099c140828b12c233f2627c4b704d6099467f46d3896a1334259802b0032005c00a8deb0da6346c2cf80f5059207ac1378c4f19ee36bc1db83b9079a102c18b835b19d633b42778515081a12c467987bd0daa171c86a861b02ce11aa6d7c26f276a1dca627cc4f1afd1b4e07a84b7099a12cc6d78ee1210e12d42598ebb04da1b4a17dc4ef064e013417d46d3a7761b443b486d29dc312dc13249618a2e08b44b046d38b3e03d41db83b9079a102c18b835b022e1b4c35c8ee1275a3ba2770cee1064e3b8a770cad522060dac770508784de4c6a6d7c2651b5d416627892b69e6b1ad43754daf9e6a09b41378dae9e6b167c07a81170da21b4c36a87690d721bcc1db8783079a0c5c9d68db49bd712dc01580191e6a370413290c71bd53eb627783270a113cd679a90769e7342b43544f359b0212dc25a84cd09663be407a802b002e00540f5822f03fa1bb4864876922be09a47d6800b0096013479a8315062e0e541e683b7076a12b4205835b1e7241161b583469f5b1da4353802b00320b24352806b04ca005c00a8fad06b60d642058395076a0f3418b8fa50f370c9c3cd4e2b896e3a1482290871e1238ac82c80192641416607a802b269d411625a84cd096600ac9f08f071b2638a4137935d0b3e03d40158017002a0edc1dc83cd08160c5c1ad904520b201340359302a7c34dc470c535da6ba1dca981c26f03d603d41649302a6e3313c77a51518a2e07f48a88960a69f457c877532184d209947e64c4f845e1f7a61cc13107cd2f8603f808105392f7601f8200979300dc0188ce8978342b43774bbf882e461a5c6c4e1007e07fa102c2b52621044662c820517922f7461c80f317ea09a401d82b50546059c0888bef2641081662c8bf517ba08145c68bdd27c62e6a53bc2bd144f1acc3984a0583a649da102d33d040a2efc99e93e3183508166218205179e2814270803f27c12816135826917c10816270803f056a0814502934f17b60d8416e87490dee4f7c11582a50c922f7a502c06f18220adc5138bc104d203cc5028a0109c200fc16181ed04064dc2502c2b5056e29dc502820f13692f0615a9311189d))) (q (q (ReplayFast.packedGroup 6 0x1a1433f847d026a0fac89bc05103993f3615c91370fc13e960ef80c70399357e6af8fa528b20c9c80a4fa5a8a635826afcfa528a6357a7d2d45920093a66278820899db33b473dc26904de3ee2676cced1d11395672a826b04d239ea72ace5504de3e9272dce991f9a09bc72d4e9984d609a474c5459865a0c8481b54539afa0c7c6b55369a6d2016aa28d25104cd4c6e23f80cb03993f8e1f9931a9faf1e1c3b64fd19fa20db41b18fe29fa33f5c1b38fd084e70964139520b8a560204230845906b5038e2b680bf0e721cdc36687670f86482c071544f9d063bcc1379070a85b15ec2655425889e0d349538499036206d421586790dfd49de0ea869b24ed4ea605f856d07314e3603f841f06b54dce03a8224a6df19c433c864ea687052c994c1d502e14c6e34992e4a2b30f1425b9372993f00ec137942e9867327ca0c8c3284bb168412e514f84de09b45f44d41863e46a2652c47d08f6506ca164ba5821a2e9263ec6490555306607a934297ab00ec5ea4c1783124632606d31b1309302e271915d0c92130c2ae4c09986e09a45f64c05a69650925f2c38118f91d463a886f4972b06e40a24b678372071c1f7814489d34ddc0ff44ab80764dba254c71503e21e7412f850f1a810ebe2788b67182e13c41d78c0717ca13a427884ef181a453c00f82f5289e2f4a1d7cc1709e245641d78ca518310ebe2d584f109de501c60a915901ea00bc25484ab09d230348a79453075e3024024801f0d6e2e54352826700d20a2c60243af89e2501c60a80f5005e12a425584e9229e514c6048049003e1adc35e86a504ce1d2414587e7180a0ebc037939b18154566278945097cb09a45f24ca584de2f9260bc4ef09e213a49948c17194a0ebc606847d08fe0cc41884ca5a71a13c424e8ca5234a301ca03915918294e3627893292886305a994c4f1271a30641f79328a71b4e345f284f116ce0cbc27383ef093a13a401881ff0dea1b5c35d806128a600349a28bd3008a4ea29e0c03b27814e361d7849d271a2f92a2bc74328ab1edc2a0538d807e0ca49c6545388fa11fc188914f06360124030532989e24ca460b545197a603f417a944f972a4414604544d8062441aa25d0a50d6d512601f938c8013012c28480090411511e03a8222a88b0624155544382822f4aa20c6bd0ea53b861b08ee0a5ff00c402592fe85d7139402182eaa87f11ec23f807706b94eb602182eca73711ec23f837922752e9617a8baa97332e64a0c8ba4a6eb07bc2679374999b012c644d39b0f8930a664e840d19a51c5e07b85a30e2d24f6129855c85eb0bd45fc46e18dc219aa234c6230b7d0bd66448cc118520bd4644893d283230c465d846906e60dc4659941318e911a628b803709aa11e423d8ccd0dea1bc436187b7266a15240b3861b08d24eb249ecc2905ea50646448c31006e32ec26a835f127a059ca1f493d86be30a417a9419191230c401b8cbb09aa24f4a1fd3350d861bd49d9493d85ea322449e8c28a75b00dc26a8cb3275a145c23c847b0a92504621d89f788822cda49ec35f0a2e01a4a0c8c31006e32ec26a893d28224eca49ec35f0a2e506461884d513ee152449e8cb293ef00dc26a93ac927b11e423d843b127a27da614cc2905e94eb63dd86f7276530a6a0c8c28a643092c12a4ccd806e50fa618c22f045230c2644c2f5283232241148c2899130bd49ae837706be00dc65d84d519121d246664c89806e325c65d42f585ea32249908cc11976133c9d68c8f00d614541b5941128822fe2a08c47908f61bd437886c32821510665d8cc1275a50fe26793b2a8730cb43e254118f6e026c2a48167281d4eb601b8bf8a64332249908cc0a70f063423c847b28214c861178bf899132f4c17a9421191200dc9904c8988f211ec644864708ce063462e4e2789e2141a644d439197650849c3847908f6322471393ad18d1389e65d8e27287b0634a1dc64d0555389e3a087ab287630242788e2716dd50ee2f7814118c150e6a10847908f64eb4629538789aa134c5f8532180722fc2856c5210449333663a82d9194b0cb45bd4c9789aa4e1a644d41d191d2f962788be498fb11e40dc81c108f64c8217ac2f517a5303e2f7833f867e2cea1d6c3ad067f2d0421a898885eb4f8c6528cb3191e10341d68cb305ea323c9f1814108f211f423d8c0f19ae0cfc66a4c0f997617bca1d8cc8981713c460743af89e2302a1d6c47b16750cfe2068b3707e62cb217ac08517a650e464b90ad18fa0e2c1b280391976134c9f08ccd00d60b1c23e847b08fe2c0c5828aff11460b741d683af067e1cfc352879d00920bd464450ad992e4f8433d943d215a3292a1ec085071550c6290855c992f021464b8c6d06de50c464e838b08f206e40e0847b160a2c1c2198435161a50f44b75431992e31b41b780850a5a50c41c889dea87b19240cb543b881a11e423d8b3708fa2cb465583f3167550e604291ad071e4ccc62e5437806e07f2a1ac40d04b53226274914f191150ce2d59394a86308bc5f94bdd89c22f723d2c7d90f4950be2cf91a121a94d2602184e52691509602190bb284950b68c2942b896e1d2aa14d1930bf1509e1b185150eda1dbc3ac87450692000c3ed54258cf619cc23c847b0706118c232818f0ca11ab6356874497ff12cc5ff5423870a46b2a10c381283f13948d8541d86ca) (ReplayFast.packedGroup 6 0x4aa447a4d6f8d2635ba805c6d308c53f8e34983f329363f8a396c1bb0386020c84e471d8e3a51aa391c2af0bba096433587230e5a37f6a3581a5834a0a1a696c1d91a591fbe6fe900b0fde0dcc1b7900c9a5b023c21f91b88417013c105471d9a5a1c72a95c45323d154a636c87b0aa4f16f434481d7057a4f5c9725007a00e52da246c1db0919465634d9194a8531a4c2ed83f328514a8e20292a2821304241e455258bba52f27e3c1b109310c36186805491f317e4a4e85db11f13c0e18180549d273a4c78182691f8d548e7648f8304d63fc2762c4f9063138e671c826d1d8954862d58264aa3f032c1d14acd8d261a545664e5d84d63972a5ec695297954760638054a06735e4819832720cd2ace29c8ab29d1b3a3477e4d599ab20ca41978d4e9ab33f641958d589fab3fd47ea832d1aa9546e21a8ae8aa3335e4808832d20cd197627c83108b0b12cc2c242d185a21972a8bc4db27dd545655d8ac307ea2a8a263c0fd098d161625a85848ec72a8c55d8a7b0ec62ada263c4c725f149d60e994f124ea05b2263c4c704c9544e2918358aa2301cc03881ccaa1f010c05550e78d0a1a0ca7c94df21cd543600a801701ad0a36082828d04c1380e028831487a7176c1798e0307a5542e2928222aa130ccc19c84050631541e03e81ccaa0b05cc0595503802a00740594cf1865a33c2a80c5bd129553fe0f981f5111652fc43454fd803a0c52526c43d08662932a7dd4990bed53e62928220a9ef14ec29e8a50a9eb1d9c39c54f380420c52a78c1d3057d3bae25f84c30b0926a64d1833d1351057e0af82228dc73bac371471783e21c5aa77c51b0ab9525628d855ea85b15fca164fe59fca52547ed54e9a9d22742a76c3e907ca04d418a42d185a20b341f254eb82f602ca4fac26d1d7d27ce4f989f907e227d24f9c3f707ea27caa74c9e707ea27ba32ec56507d517ee2d485d08bef17ec32e85f6a9cf05640c954e581ae0732465c1d51195538e22a842aa32b076c8ca513385164ca2803c663200d121e8998486a9c30dcc70054cf87d6533c1f254df80f2088aa6ed17f08591d8690b876124a9536e061876382561d8a8fdc6010296189c8fd816ea9b31f643e794d58b7a53523b1c2f30bbe1d8aa6bc45923d15346349848c9273023c49c54418046007c06b4e5b9eea0cb47af4e319c6e38c41938cfe9c6f396c71b94d11e114ca66768ef91c6609b475d5133a2664ca2692d44100bd33fe67f8d24a9ab189433185f4a9a733bc70c832d1bfd5346136826f1d853526690826b1a911d8e3b18398a99f04cc1e446a98d721aa28e0c42b084a05748bf5195887e470272ac697091938de72d8e369c63395471844b980e612ec25c80a323295336228842a9c0706a41cc4d639c06358aa65cd1b1daa0cb477a52fda5fa016aa64c03f05b94e269c48d7ea7df00c49f754c78c3a1e8aa62c16302b60f22a61c03129020c9c026910898ff31fc37654b99afe41cc19390389a9700fc6a5533fa67e1bc29c4d017064240e269bc4f71a6d4bb67af8f67064234ba78dc325206d390e72182691e353a3674682691f81353608294b88f031e043994d4b8d6251fa36ac0370daa4e22687cd0d04d2352a67fccff1a1e09a46a646e188e21b849764eeb8e3e51aa75bc38305d138c67758e3104da3adaa59c07329655306584853b1619527e349949e95c314ec29e8ae0a97f058c14f53e9a28601926a0d3e91a81349667f8d24a97b0afc9eb85f8a2bf2b04a568b3e9b0f28dca568a709adf16f48af848c9ac7361c6b78d62a977014c1ef8316a9730a3413354b78d1216f42fa540d802a5032a5ac28b26e552ce0bc80aaa9630d8c3e247038e060822a57c36b072d52b60ed9248a95700bc68b54a9935e14e44d054a783b60fdc92454a5831e02c2924c69b24920b02812c04d2049528e4d289f10b7a27baa50c0230155527e1fb9429a8521232a4ec5dd0bf1526e8c9848ca413482414d47a58f4a17e2a4cc7d90f81525e3a394389bdf37bc1b18deca92b0d946fc549380ea02baa48c10104c9523e019832d291b012c2a2944b00bd522e0ef8190a91308e42a2425f8b4203cc12f50e1a1c20b62a43c1190137003c04d54858fae17d2a36c15302154da601893688e2f0b2438b535989b64d629a7c037269d35d69f08d748e4311d439050b989b242e2a2cc5e128d93f360eb8fcc88d3135c23452e788664b9a863c03b218d4bb60ea92eca587185c961520783ae481a32cc26d0cb1514ea2c9452a68710d49a153b3806e4ecaa0ec039283935062698d40a1f70ad487d4d3583d634d2a00c03928014d9e1599366a38f10d48e352558186495290bc151242d520e0eb9242a38707648e1547f89c251faa3ac22d28e952060188dea979300fc5e453078bc24c1a96ec1e125b94b5e22b92d6a483074c15e51e183aa49023f6c45723c10b0e16187ec8fcf0b0c3f3478f83d61e3a84dc47b213551fe01f82d8a8fb07d40f9947b854a51e6155947782ae0a7aa1cc4d3287146ee0218379237551d60348517042951ce26e947186560b6aa37c41706b551b626484c70aca00a418383ea81f303e4090546b8bba09f2a34c4532531519e0ac8428a8cb078424a43bd8c1e0ef2a31c053062551860dd81b303250ef60ac83bd08ae10a2984c01f02664c22a2fc52306b9517627c8314a8b7)) (q (ReplayFast.packedGroup 6 0xbde23b847505ed55de3be83fa868b01ac1a25575a2820ed2ab9c16b088d0ed6239847501ea0ed2ab8c3452adf43243c2556d870a02c2ab5c6a1092555a6350910caacf013417c5565808a13941bb874aa9e7168c1dd406da18601b410b814d0d4953b628a834880bf00b402f46e98dda1ba2a67c7530d4e1bdc374c7a9290214f49d246e38aee1ba496540f181e203bc07986e2a97b53e49bf86fe9c570204715549d83ca125298bc6a10aee12640da83a69d6b006c01280ae9ca73ad4137826b1ca524e60488938a5df050471852b593b6267c2de89d8a4e7178c1f5520585264ad275ace2f04da3ad28bbd25104c545165788a3f0b7a2bba87ac4df262d42de2d885ad0d0d40362f086870b620fb25a8c26f17a92ae65868a4b0b7a2c2a546c36f287129e62d385a50d0d24a60eb869522ed246e0e8808d02e12426306829e91f7030c8a248f98a424dca47ac56d0b1d22de18090f503860e9a35fcdaf0d7e313a3e3c25501aa160c3e343a98d2e4bba1a9c353075122ae18092d48b23199c2c8489f83be522c326819280cb064c042811080c701940008062912f12cc25b94ed299e0f2400f83149113147c1ae48838622197443dc4fb0d0d203e8b4819290170e3c1c5880589ca0bb2401c11f023a0adc8cd81cd02aa47d2167c45d03c247b4a7982cf02821f023e3d56507491f060cc819302ae0a923b1c4b305d91d7e028831287a749e412a42f383ae0afa071c1d70d32038c15f42cf814e0bcc48082f303c253cc203847902760b3c3af840307de0f4c96f80b7156e15b43b143d3a9e60fbc20184070ebe24a416782f30d220f4c5508ab9151a29e4517850304b2527485b92a887a715b405f876285e753cc20380a702760b3c3af89290d22100c1f7808505e60f4c3e081d724091f0634882bb0e6a1c7c3ec88f90a06242447a88e911f6176c095825904f90f4e23c9279014e53cc203825503c2055c494875f056e100c1f78085039a02dc121930d23d61a44336829f04ae0aec39a871f0fb223e4281900d12110b3e1679279014e095405080a903c211e406a8583074a092c0f99041213a4b7a179c0a712361d7c93c94f3080e029c12a813b116e2b8a167c9290ebe49e4a798407014e095420183ef010a0b3c1d282f307a6202c44b88ab03ae140c2ed94bc87a7200c2b686910a0616443e087c70eea1b343b383d3101e075c93942f385e621ea401c805017e227a179c8891006220c2ed82f2925353cc09d892929e6101c577492995861d7c93c94f3080e029c12a88b7014e24a245bc2b7010a078423c930d016e073496f817916a23dfa3afd279014e0954a79840708060284054808503c211e445b8aed116a249c560909d0ebe2c8406a8583074a4b7cab2d041049545de97293d705712d4605080a908ba078417684b509320894338824a85e702fc17945cd89c617342ae475f817e075c98580e10cbe1a543638b510ebe45da3bbc5a907850bce1798776a9e71174a3251b5898253ca3bbc777236954c62b6952ca3df47bc07253f78ada046a44fc80510f64c3444f53c1896612f42ae471d808a0ba20cfc51d0ab906760cf819d0e39069639a87310e3e1c940d2827ca3ff1a44a984711a49e494c3b3871082371a648ff82ba822b13849e040058236001408a508394c228c447693f714a5410e84183272085557e166955e95a31a5c3468ad0a8e300bca384c9f89be327aaa6c4e12a992b363488acca99b182ca6652158ae24852984c5e1261151ce0199472aac700c43c153b389b64ecaa6bc60b29ad4c1e0999306a5af184c96b52c785424b1a867c2cd219d4c6607a9318aac3380c936555f89f2132aaaec54121c60b526fccd111bf1556e061809725913dde5758aef07e62b9a753cead1eee386c1148ef69ba7374c117822d1d4d374e6e9822b1b653c1e29183549a273c1c6898e289a2334446d8822b1ba134461178d10aab3556480283232029556618e8329206d555e7678df704523d62aaacabf12ba10d455e5553888a1e1c3a1555186c238329d0c439087e2cda8fcc2291ea53bfe270803f274136e66dc8efea063417c81883271aed3dde7bb8ead9d5a08ac8fc4ead9b6e08b47554dd989aa0c9c02691089a2308b47524ce39a22338a6dccdd91d5a08b46dc4f7d845a08bc7554d11845a08bc6884eff9efa388c1148efe9fab0f5c0854d599ab23f52a96d1cf22d654b2aa7cdf31d9608a47aa519da33a3632938c4e529292f765ee84e1007e49c2784c4dd1e11553626c84d31e0d552e26a84db09c240a2aa4c22b0fbd551e2d085c6aa8b167c2e3448783aa121aaa1c04b26d149b69368408aa8315ec890951e9cb7396c6974f7f9aa63fb41968fd299c7338c1158ce09a2708a47bf4cf799ee344c6914dd984563762884c031221207fa9f4c39b01691f163e2803327d104262da8108aa7f00ec681525f89b607fa04cc517045a01a492f80989e6701340258f32a37b1a648de91d0aa7b10d4582553b87de0ce2a9cc149140954960e99524aa6f37dc1178ece9bf337e47ad82291da154d697183c48e0b14f438255338036009405955319caa140c9f946d589aa1b52a97c4e11a9554b634c858ea2a7454c2c651618d2e4582a4dc6df02d94606278936c8dab08a436a415fa332057c8c051b98366070c07544138c02052c21d8412a01b) (q (ReplayFast.packedGroup 6 0x80250fc4e1143d078601b81e0a75f00c426d93ae89ef1364a58420b89ee082a95dc2cd05960cca3b0c4310ec13e360ec80e089174aec2454e519ca23e32aeac6dd2685574e1b1904eaba3158c2cc51ff87ee47faaa6d2f12432493aaa5c24f0445539e910871d032553960ee92dea9a30774a7354cf87ee2b0aa61ce691da209bc80154498c8218d434353ef87ee297a73bc431087e260a149c07f06b9089e2948293044d394e7298e76a723146c28e86869d235444a7246b189c21ac272cce911c6a09ac72c534f86ae448a857c5a907913b76aa5954d1dba133c76d46b1807e1ac416d4fbd856e033403f81cc9f7714a414d4fad831a04827d5cfad1c313ea61bf93909f4f032c062835887830b34182813307d20f042654fa189a613c48704f9d89c25122171c2e905c60b9a7cdc1d5086a122a760c1d929a13af61d5916e9cef39dc76f4eb9882e04221d8c04d05921a9c35283b105f902261b880891f1d24e649c88d89caf0bec8578544977f149c20e835a8dd3020429582228a6342dc1e44089811214c472b835f0e3914c675c82c501120dac1b9835f06363ecc72b8fa7236246b426684b71f723ed45df8ebb09de3ebc0f5822f0b3e350ca4086e90dde1e743d585309d730d7c0448eb91f6a133c18d8e571f3a46b41988fb91f623aec2f793b30de61bbc3de87ab0a1a14e484c4eb98e3a395a235c26f269d02261af808900320ba418d8f9b1a850226ae88d4306be04341b583730a5a021475e83ef1d72022417395b905d211ac7d7408986e60dac6a195d11d7a0fbc75c803501113af66a18ec11d7a0c6c7cdcebb27de3ed275ecd4306be0434296808505ce56e4174846b1f763af47cd8fbc9d833b04ae8836b2ba93e6e19793ee9d830dcc7d940899f6a0cc475d8faf1f3a07ac1179481059203d402694c30dda02243524eb9a2fe3b041eb8eb91f66573c7d54ec19f52573c7df4eb99d720c9c7d095cf1f353ae6267917f079a3ae4ae795d31d813ae626794cf1d715756ae78fa6a99f533c7cd55d39f42533ea6782fcaba33ed46a1835f096e0b9c18d8ebb27df133c01a822f29021bd49f786d70d76023c030800d0225573e20b83c89ca309ac1378e509f1b39ac1348f8ca16342c4a7651ef83ae02348f751cda39a037aac5c0ab1d4d52f610f80cf2979551618d82e6aa5306549a58190a67703b41e4425d856a4cea103c71503da1684079879d0d4a081c12e52238e721d9c2b680bf244602fc39c87370d9a1f0c07088f5010a14b41c7525788fa495a88dc43d2235068604b8a0481cb077c0ca40df81be068407245918d221cd439b87d90f8616442fc5507836e07140a254db8d1e052c21d8a04a61b02fc98646638cc60a1aa6ccbbd229e300a02ec04b09a60cb402e54b782b2535c22c9125032a065c9f9c37f2b154ef610f80792a0d4c0e34b93f30751106620c83c2a497492c70e487f90fe21f40144fd19fa23fba97bc4d503f5492e80c837120ed3eb680a837120e53e6628f835a9ecb131425d856291130e2c44483929cef394c7cc82691ced3c262698f089e730dc477b4e07a0d241341b58e149bfb14f429f8b469ba7140c8394d4b83e6092a63fcdd31eca3b741148e068faf3ce4104472989b643dc9d94723856a098238dc57129b5152628b85488e33497499a470383de01a43524625865a32ea1dcc4df277a551215ec68f057a1cd4a6c873284f703d4139c59f077109c6270832b1a95078603481e1093e1274381821483c307f40a686ed094a430c10a419d89aa52049258fac829b31fc0fe412584b2177430186890b7a1c6c38c87d70fc609cc13885f30c4a133c092872925ee0a1c142814d045606720d5c1e10935067601d81fd26061bd2092c5bd0c061a2412c871b0fc61894313842f0bba1f5c2f984cf0e3209cca5b83ef04e200ec0d2819d057a1c7c13d946b09e206ac09287230b1237f4a4e8abe9bfb11041fb81132a52141a0cec25903391c6e38d87251bf944661d49119239d12260ea8488ab975734273849503624d1cae555cd8d3e114424955cb885219b424955b3880a45ba1a8c45506a105860b095b2ab9304c4ae3c1dd0289172e2e58598ab8b07740c945cb8d3a172aae1c1e709294f7619895b883f307e401d93dcab83114491255bf8e96448aadec1630c2e0a6aaddc4e30b3156e627382e6ab6f15fc18583a6ab6b16a48b748b78ce219bc45b55b382ba00a21a7c34f08aa15441c455b183ca126aad7c69f2b5b079437c54cd87420e8c33f81c307d94a861d083a30cf24a828e4c16323913f1e34f84511f8e5332307c60f0c26132aad5c5770dfd56a606583a6ab4f0114176514189ba4502ad2c403166d568e1eb841728de130c1e14b238bde2c8aad0c039068a1d5416c559f8b2a1a1aacec47708e601bc28c834aab3711dc239847508e22d2c1808b26ab331a7c97955978d3e124aacad57b2ade55faac9c39d1c05564637b93b2ab1f11cc238845708ba2bd2ac6c77b07f51d463a882f6ab1701dc02080aeab130dfcac3c077015d56161379562868b11dc2398344a2830b6c8a0958388e611d42cf83b29faf11cc23a859f2afe3f5c1d9557f88e611c4abf5581803e45faabec47308ea167cabe87daaaff188c222557da2820eca1dac47508e20fec1da87690ef155ee23b84730a2a0d0aabcc02f2771) (ReplayFast.packedGroup 6 0x21c2370c69f248d08ee1cb80d9104d084606c81f503e609d48cc8869072e009400d80ab106e083c3704203909a211440c81d503ea07cc13a9199106a0524aff820303ea07cc13a9199106a3acc74f8833072e08ec11e8471056621f2101c84d108a20640ea81f503e609d48cc8835029257fc1088f2301b211c40fa81f304ea466441a8397056608f411d8833040620dc34d87a71a763e2426a936884232134422881903aa07d40f98275233220d40a495ff072e0844012801b0ff202ac415858710ee223c6ef808f1076155c3948f8a911f0e5c11e87f9017a11c4159883310fb1e9c34d883690ef161c00d802501561fe440c82751b8e023c41d85570e523ca2426d5ff072e009400d820f1d9208a4115884d015637c2426c25303ea07cc13a9199103a0e5c0fa81f304ea466443a856f1099219e1608868909b4804434482b872e209e11c82548ffb09a472446e183e61b846e847eb812e201a370c08d100109d61cb81f3107e0b3413a886e859b083c7a94275859a07d40f982990cda0a5c0ab95ed10ce09d421791db04ef1b84220827684eb07d40f9829702ae1ff404282cd04ea219c14c85fd2bda1fac129882a8fd71a3c31487eb0e760aea3fec877059b20fc13a88670d1e07d40f9829703620a6433685fd02ae57b4012801b015621f468887330f9e18a42178499059a1b86413843310510b3631495e904ef10ec45d427583ea07cc14b814702ae57b4433883f072e0acc012801b1116218440f8473087609dc40080ab2bd602341668dc704ea377a13bc1f503e60a5c0ab881f10ce57b4445843b08e6218414c85fd107e21dc13b87fd10ce20fc0f986e11eb614ec129888e8dc30e5c433883f056607d411e8253111e1a2c29d86291f1621343f1427783ea07cc14b81572a66021440f88672bda222c21d88610362051c14c866d0bfa0e5c159838709323e1c7ab8f27111a09dc11e868d0dc121de41f84bb098a07cc49e8df890cf20fc1cb81f503e6217c45e8877041e3d3412c8866917b22441cb81f503e60a5c0ab882d03a60ae439895ed117e11cc43382990bfa22f440b82b3118e1a542ee87a30ade094c46248bd90ce0e5c41f81f3117a21dc10781f51e9a096442f48bd9122075c1cb80bd01b220fc15981f5004a07cc00d95ed052e055c45f814710ce02ac4168473011a371c6ef82751127289c15c47e18bfa180430194fe84f31cc43868739056602f40eb87e104f206ba43ec68f05e649043fb484d84ee1e8a40ac03926691ff67868e9f04563ca2331c87d012220da1cbc8bd109a224c12681f51002093c40a83970ffe57b4408922b086a10cc3fb92c7102d0e5eb0688090ada1fe40ed802503e6006c160952d0e6a1ce43988ead0a761c7c3b387250156205c3fe960d10120e5c0d381a90cc61fea1cbc3970676535c3fd92af1021224e44288bd109a23040ec869b2c1a036491582c124920fbc449842f107a51dc05b8d4b0ace54b429e8f7ca8ef076434d80d924560b0492483ef112620f421792311efb51dc45048c1849e22d2449c7390ece10bc98680e32a62488c9d4837305e20cdc44948bd917a2134b0688ad049e2304126888d102621140eb856d03e64c347be952c8f4f0a0c13a82770f4d58668378ef304563dcab08d30523ca5842b0bc2ab12120a8ab07c68f05e54a3634e928ca8ef203491188a8a3d707d40f99476904b22cc4128435116122f6426824d23d520aeb07882b118a536c45e560f8d32583c41688bf02962812b07c53b1032536c42155bf83ae473a8f5d5bf059e47ac012801b015547aeb0791eb109a1a7c12784bb098a07cc2ae8df9107d583eadf82cf03ea47ac33681f3109a19c412581bd053e1a7c15451eb909a56fc8b191eaabb722c4412883f110a22e404694daa3d70794b0691eb049e12ec01284c5003649f424c844f05da0d7425d8025098a006caed55bf909a583c12795beac2b075ca9855bf849a5834adf56138976006c228874b0fdd584640895ed0ffd56fe26284bb0abe3ad40128359003656fab07c84d049a213475a824f097613140f9855f1d4e20eab06c0d50b06352a373c47302960744373560b9eca3a9ab04c08d1be1581e129855eac0b15b4b01c1db2a5958060488df0a3f33b248fc8df0abff07cc7a955fd8c16194aafdc43b2bb957e626484bb0ba1198e12c827d8cc609f2af6c1632bd957de2be824a8c5b0b2c0f1811f23ea4be404e80ea8c5718b432d862aabeb0a6c14b8529288d57ce0ed856d27e9515e252945695f32be44b4843b15e9142627884d50a114f1601e93c4abe300f407a93c5a78a0b6aaacca45245628aa9f8c68f27e20aea6b1d5591ac543d613590f4a173145c01990b8abdf37c47f5816b1cc1240e0ea81d303a2240aaf6c1f503e6185c14f55eb83a6074440055e9888218a29fac69927e94aee26e82da99ef1da460c4ce38c8e158a53bcce319ed226e33c86528dcb0ab40a58a76859b02f4372891a85974aec16582cd1abe226aaf3c5dd0be9579634f8498abc719dc32941a1829610e40d055e18a5a1662aedc0ab2bb51aa63548060a4f70764760809124f5577e0a7911c82df074c0a5816eabbb180434786268dcf023c37355db8aba0e32aecc08d1409575e0e08686a96308bc76543bb88ea11cc1dd524583d600dc0359244a5d707ac26d851525d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3caf0961080270e5c0098587104d004e1cb81cf017a053c00988b5018600940f9801b02e207a440c881f103a1a6c91592312bda09dc410882d0aae562a0f4c1d9072e07a4105808d24861b2c3cb873723c20b0444888690c1a53fa0f4c43503d248ac41b4171872e21144398829011a57b40e8924311761b240a586db104a05c213cc6db1235082e41a95ed108507a60ec8397011a575492141cf829e004c06187f710261ffcaf68811086a48ac400414f901a004c0618397029e22b44228829041e0744046924f2432490a0a7c397017a004c0a78823110220f434d8f5a829f0e5c0a78819106e052434d94ad058248ac9038d2d0e721cc421a808b0d9a1d9c38681cf0e79053e1cb820f2a9a493c046870d2396207a009c8b501862034049839704160cf400988c3115a0a844398845041e1c44927833b0e1e535c39392d31175004e1cb80bd03e61a6c9038085002622bc41e92311142155c7534013872e1a6c90382c10e721b3439e802d0e621c343b3922b295a15c49299215249e23ec1b4806b0026103c0e74013864a013416382c10e761a6c2388397056607a433583cf22161d4c3a680130eb24d4c0a7827910c50cf60498397110222441508869106e083c388924f06761c3ca6b872725a6222a105c33d10ca2184160922b0e721cc421e84330ece1c34454839724a6485492788fb26a61d7435a820a867b0e5c159833d111a22b434784770ae2481c17987390e621ccc3b3870d0f9e494c92783d310e647acaf688450bfa22ec11687a32566104413c43d3872e083c422433d872e1a3444294ad058248ac90387390e6210f421986cd0ece1c3439e802d1152073e9299215249e0c949a993e70eb9030e41583d31092489c0f98025003602ac0618ea7098a0d6437340c3804a006c05586a101260e5c0fa8027004213140f9852d0c6e155c326835909323f1c0e781b1053e126c19e88a1100e208443f886b01860234964433d872e0cf43fb88090ffe556c400433d872e07cc0488dd7041e21b4434833d10e1126e1cb82b30ff2206441d8843017a126a373c025003602ac1cb82b30ff2206441d80bd2c26210c24dc49b0dcd21261e988488dbb0e5c05e881f1122222c0e8808d029610ec07086dd12352126155809287a707cc1e98eb5109247b4b05484987a61fe441d883d106e22fc8f68848917f0e5c347920705e61ce439987670f9e4954929884306d60da4af688bf10690f4e1cb823907a5439e0e381cb00a901960df81b700c942766e881449ea7115c0ac8f529f2f014c89b4f7d811e449a7adc08d26151b1e78881928cbf19b4941433d817e075c0489231067a038432f92590d8d3d4e0ef91129d673b4c1368eb29e9b034c0144f27813a028c6e843e5814e522a08bc14b223a1e04920400d87ca178413240018002003408b462d80e65412286c11d0c59142e04f80ea893b143424e850a90f700bc030460f89f221ea165c2cb0c1d058616581609e230b2c93448038596200a396c2cb0e593c26165942c9e070b2c97c4ea5859647d274ec2cb222d383e1658e0e9c930b2c8cf4573859615ca6f0c2cb22613746165909c8acb0b2c2b24029859600a2265c2cb099537360f292969b8722dc8b1427d8e6a1cc438f872504f935d631185469a97168487a4d3ba1660a9a688c22b045e370a568cdab045a3a7249ec43524ed231e78882291b992316214888890df2174219885a847708ec43748c1837e575a45fc68f260922f61b295a09127076c88c488f81a20152390c2450e4121f6a3e8092891b1a6c24644198b62106243bc60b29c521d626e940090cf1384784484d870e5292423c69b15a1210603a920490670b2c11c839723351ff634494d48fd710ec8fd47a7aa8256a2390c52521cd131e0fa84c68dc316a46ba46bf85621c822c7c0d31e0510e626c8540882b1a6c90342cd88c20e3a049c83f03e60e5c166809284eb20dc915884484770e5c458888511664b4441f4093872e08e411d825504ea1a7420a8093047607cc0fa9199106a37e475a84610caa19e4946441583ea07cc13a9199106a08ec3ff85571d6a5804435423b83ea07cc13a9199106a07d40f98275233208ec90f8873082a21d434b83970ade024c0538d110b1e1f2439d8866882b024c11d80a703ea07cc13a91990aae37e441a423b83ea07cc13a9199012608ec8f6887284770e5c0fa81f304ea4664129887510d215bc43581db2a5a14f441a42119f2e02246f0420386be06640cb90930fde46b432b40cb81961bfa049c09303ea206c0f9827523322074101823b04220e5a11dc1f503e63d343fe8ea48423083c40c4203804e006c0904093842207d40f9827523320e5c11c80250036024c3fc87ff015637e410782551ba2155c3f540938422080c11d883703a607d40f98275233220d40a4921f10760e5c25d84c504a6157c42386e10d32473c42187390c0a10e43978415140a485c04986bf245108ee1018275243e54cc0f984bb098a581c6fc421181b207d40f982752332009400d80ab0422582441a421184761e9c1088203109a052c239839703a202f41598893093720cc095884103ca100c24d484d81b2009400d80ab10991e9e10880d90406009400d80ab04ea1a7c3d3884d2b82210a426c1d1072e02f40f9808d1a224b223d3c2750d3e07d40f991992b82) (ReplayFast.packedGroup 6 0x4ac21781c103721c3c0c980a7010a11ec23f84330d1a2c7449180bf26162af23f6c0bf0ada484a159c47b08fe2c7449180bf05662af23f0c70f17a51ebe23c847d27d63dda3bbc3f5165d1c3e62e818917491c3615680bf2c1e075c513465385ea2eba20ac14119ad069623d89e9082a06944f8449b87e62d220d2cc5d138611f44f389a508f227ac34d82a1137a18140ed81a51369105623c843313d509665dc826b173906be4f8843313d106962ef8259034a0afa095c70d08f2126c527847b08fa10548a3812b08f2126c3868b1313c21c3c23f8653227630a40d7822b0f5e103462a877718451ebe23d847d228e317c615877785161c4603a824f043d1056095842f0cf619cc20a864f0e21105623d847d0eee04ac23c847b09361c3458989e1082a194e32987af283230c4600822d17cd1ebe614822f035d105620a847908f6126c3868b1308fe44ec0d786e7081a317c624818904d22f5a373cc55188206241348bcc8ca72ed45c98bad045610345cc462997264f945c7412b89361c3409584e30c52105437384790ca62a12373c67b03824b1c843829e8ca711e454b8259262230da314c12b0e1e19ec0e085ab0c520434a19824f0ca61b9c32482f5053a4b345d046538e1e093c21781b903821c448ae9265259a065a314c12b0b5611ec23e9147085e06e40e0862922ba0652314c12b08f611fc9a6870d0dce19243148c54835f2fcc2068bfa82571c4423c849b0e1a11f458781af02562a120d7c47909361c3423d8b130cf619cc2178653035e052c0a8897505422a5a0d7c70d08f2126c3878ab1035e075c129891684a32ff40a08bbc835f0ab423c847f160211bc15c873926ce06bc50780bf04a2245a3cbcc93081a3322393c91908662452386c70f0b0e126c217847b082a1c345258797063632ec3f083af0fee1c9c26a85070f5e1aec3a3947f16e200c435680608e4f1fb439347f78cf619cc23d847f26ba0d54945864e8fdb11f423d93e3280e1ddca6c47e18d0619cc2cc81b903824d24a0f81928f2f07040dc94e708f211f42048b7b18ea32ac1958f768e7b2abc2198ab48e1f1c3c388c49b08f211ec3868b068e1f105424d847f0e1e1c442968b0915fe5814556472788f62fec5f88ee117e51c46217849b0e1e19ec3398655054211f423d847f16122c0c5828aff14962a5434b856d0c0a4aac541470f88f22c1a373c49b08f211ec3738b19162610ec4ba46e78dce25dc21989728e1b2c342198b048dcf10d42208b148dbb030c52846db99aa09bc5fd46cb8d962f8c5de826b17851b2e8a78c5104d2300a20ac49b08f61054364d53d12dd1ad626184b70abd18a624d847908f62c4c2068c5e8937126c647836118ea18a424d8c8f06d24d245d5449ba6ba126a356c04b1825198e00a93c88cb7134426a8c028c53126c6608367191d126e23d847f2276502c24d8c8106e62e8a24dc36d06de2ed220ac479130a11e423d93a1160d0f4e17482e7002a12cc18a43cf88a2476a19ecf0d1b8e08a474f42858b2e567a13bce3904de397213ac54f0aaa132a11fc183215104ce26e836d0c461ab43ed400d801a04cc1f3420f86fa52920b8c1630c2e48d414d86e9221e4722061ca4d149e10dc536401381861fec0b880c30026217c428820f0d2a298a107c82f012607d40f982f30e721cc436f8725041e206c151808d2bda242442d814703624d0caec885d085e5792107c82f072e02f404982a1109e4b4c42d922d2462215a0b8c17101861fea0b8c0c310560a140b8820f2bda21ba107c0930c360a920b8c82b050a08fc0618013072e07cc0b882752bda115c95387ed0bfa09dc41b8869041e3dca13bc01303ae09dc91b427590a209d491588ba84eb075c34791e5072e07cc903922b010a3ab44224171850a004c0b8881f245620a20b8c0930c360aa4af681f503e605c432d85fd0fc2180414f8843028e57620b8c0930c360aa4af682750dba05c40fa81f30d1e48dcaec852d028e0a7c336910c850b08fc009942524f2186caed42778a5a443211fc61b002609dc11f882b1eca55a213bc0c310ad08fe11f8837111a1f8429f81d9223508fe1cb868f240e053c11f4233811a4af20e7c3171abd053e21e922a818720ac13b8233072e030c3fc8837017a075c90182b8818720ac13b814f002615dc04984bb098a0a1415095d1029e0a1441592791166053c04982a1105609dc00985770b32030c29695ed046607641cb8415039d0a161cb882b04ee08cc0a78093054a47b4142820f0ffe21a420a887285671a6c9854285905609dc11980130aee57e4142928d1d690a160fa81f31b9e37741358dac846720ac009910d101a053c41595f9012608cc7b2887d054a49e42fe95ed1166221429688b103b20ae439987cf0d360a1431488b8850b10cc45c42338a5a47b42ab8663046608fe4228091114d08ce04982a1072e02f40f982c10e621ccc38687250e0e0acc41d886b041e08cc11f8665050a09ac7bc42b3812220fa061c82b04ee200404988171eca0a9493c95ed102620440ed80c284ef19b434e887c8187004c41585770866030a0a7c09310560aac151869d098a009400995ed03e607d448481bd221a15dc2ab814e841708b478541e9a89a52020e7c89125ce222a0b8c1d903a220a208bc43b022d053e1ad86fe8187200434782bf0e66)) (q (ReplayFast.packedGroup 6 0x503c0a890ef0de21edc26d840f23be308428a941918d906e608683ef024e32cc23c81b9038211ec23184650c36059c0c8915b089a11bc5d1822f190111be0188151194a32ec26a95630dea1b5c237822f177250bc5d6446f82a24354669444d82a2049c23c8415933a463c4d543ad824e2f94659431d96f6049c6598c0502a232ec3568c7517f200fc19691072ac50b5e16b8caa85eb1bbc3d593a485af0544531815108f211f412cca5f07e6296a12bc3f314c5071e26e844c834b12fc2e8415182a205042858bd282a306940938cb3038e06e40a2818d021a152412b841508f211ec23384650c360d7c18e85f102a203f49988121002a18141d682f505ae096217ac2f517710eb623e847f06360cac23742d7875a167c5be82d71829181617a8ba2875b137ca3f87450f7a16fc2f78cba82a3152420a815117d20eb461e8c0706560b5a2f8c1a5024e32cc0c6810d02a20114602812101fa0bd45ce431d834a049c65981c7037205140c6854902a20c74022812101fa311a18ec2f1063a11e423e83351eed15260a881271966312c2a48bd901fa4cc432943af80620ebc974450b882a142a2a4c41519ae09bc5fe450b998e09bc5fc4415824e32cc8ad81a4875f450c1a042b3845e0dc4a9741a596de0ebc6098cbb034a0acc0a88c61232e142c18d84e70682105462941a599760acc356815117d206945fe802f232e4b1418d84e700c22fc420ac6bd0e921f9a1d7c2b316ce04342a442b3856631a21a0c03127710ace0a88c3717da09bc5e380fd024e32cc17a93311741096617a8b9284af0eac9f093e30565094607e8fac834b049c659847908f632ec5e982f5182605045c98bfd2696062c5f8846506520d7c16b8b6482a3095c0a88c0902a2043412b81271966456c365415184ae0d045e982f5024e32cc9c3825702a209ac12c8415024e32cc9c383ef008232ec0c6867b08f211f40e082a3053e01d405983ad07060cbc19c8f7682a3049c65993871976196c1d793e303e22fec60182c90b4609442f781a50c3619342df8c010f9605443ce43418a920d045f64549978e05046308127196611e423d8cbb05ea304c5d0934b0316314c232832906be0b5c5b7450b824e32cc8ad85d10b5630da237c31316e5113613691a48823186c2df440f8456152218ec31d16fe0c8463d4341868231a21d6cb8b04d62db218ec325063a2dc20d2cbd305ea06921a0c26b186d0ace23d847d0d96451c36d8bd684e753b40078272850f137c1359546834b51145c941518a2a145c5f9941917cd04ae269803d05b9049e0958287034a0fbc2dc812708f211ecaaa81510d2a579c3ee873b29e20b044c24151824e11e423d8957150e10d4544412b834a304c0a8812b06be4fb41598c7b05ae2dfa159c1a502a20ce43d741cb971a138490d94c8834b049c23c83ac82a306940e38151172906960228151050e139c9f0812708f211f423d847f0242008c0d285d109860d743cb81cb130a26041f989888397054414393e1034a11fc23d8127008a048401184e70ba2130c1ae879708f210d40a58b41021a049c23c847b19760bd42f892752aa90696093828708f211ec59b898303aa11ec23e8b2d08f22cdc2dc8fe3167505460a0828709ce2f4c96281a5181205420d2c12b03960a1c0dc919705c211e423d8127104a0cc487381c703824f8427392c5021600a42858683034a4a341f785d1056605445e9812708f211ecaaa862902d626144c38893119d0ace1438127038201d48b682a285130bc419b42878ce619ec21781a5050e193a0d2c127034a262a143c52d024e04ac23c847b08fe06944c58557050e26144bc89870ada580caaa4287824e06944c5812b0aae14b423c847b08fe0a1c21a81d5163a2ce42b6952d2aa90a1e23f8479163e04ac09381a51316155c59f856d0a5a11ec9009554834b049c23c847b034a4a744c241a588f211eca084151824e11e423d8a5f14ba10d44a54127824e323c0a881270fc204ac21781c103721c3c0c981a502ce0d7c23f94191f5250fc9cd84c3230a0a1c5fc828901ea30ac1158cd2851300f427094c90e921b6408c826f186608ac66e4287990631e46408bf10c46327a0a8c42f038206e43878193024e04ac0a8837f191d054621781c103721c3c0c98c5d0fc204ac0538085034a11fc207828705662fe41a08cc1010a0acc23f822b158a0a845478901156e18140a886bf05110a1e09387e1025610bc0e081b90e1e064c053808518ba059c1af847908f611fc4928b1f166e2d0c22682a10f122a7455f87b90c0a0544986828717e63004a1f939b0a1e10e45f8440f885e07040dc870f0326317409381a508f2186c9db943f17e632743fb822b14be308ca5a86e6824f2fe4095842f038206e43878193014e021423c847b024e0acc59b4127824e1f84095842f038206e43878193014e021462e847908fe103c2088287068211ba35fc72b0d9a4bc2237c47d08fe2aec55b8a31120209a40ec80bf0d7e29ea1a0c69b0682294c9ff88ec868309a416087390e621b34392911506824bc449582a111f90d0659282a115310a1e4928a5f168609a41508a9d157e0a1c0eb92cf0571049e3f0803b03d60b1c095842f038206e43878193014e059c23c847d08de11ec23f87f7124a2c7c59b8b2f0682104455f870d0252049c66d81128fef) (ReplayFast.packedGroup 6 0x2db260ec2c725d530561bb93da98270c9c68d42cb860a0c1c1654c0982c2109a421c1bf1085301e1148d28980348ec6004c05853a056c416829898073d5c6fa82291d9930065f58b9f045230725fec0231b192fee6ab8b6497f30994a3d4b6f9aae44d48a58b6e97e74d240884bf1960e1b2673b86c897db3dcc1148ef297d31a54a9c4adf8666183ca844adb86de32ba56bcad715b62b7a5f3c67b24e6132a2f1c5e309f92f962658ae18bc62b825f1ce1d04523de256dc3f315b52f6615a81cc97af3b3c1158f589667010407c4af980624bf240ecaf9103a546c4b6447d8cea1a142cc405380a611f4599831880a7014c098831897a73a7c1158f0c918f231c7514bcd8cde44025e3c22b045e376a5e1cd15045634a240dc68700fa206a20fc35d083e0e4a5dec0a500512ee679683631e6d2ed626c86232ab92ebe697822b1a352eb6527918f14592eae2d08ef8974b14a422f4ba39dee36dc1b58eec97332e646f74ba1845e3bf25cecdbd045a3aba438c12710e207320e3c1c720052e661b59090838f3f6c73481c71f152b6651694ad149d2a7e56d922b153d2a46110821f097a53f22b1c6370a3a158a504cad914122b6c54f92d1152110fe4a3843f14892e5653193ef147d2e4e54f94ad15b52e3e0228804971b0a2c13184c326e50f06a2c83c1260d17e634885f88c2b18942e84611853e184430a462d808218b25c5c681038a0faa4c1c9830d0d2dfe365855c96fb04044164b7b8c2e52fa5b9c62525712dc626284bb0ab92dbe0938318955718a48bf4aa9828605040c943e3955628ac2de8aa8873b0f8c1ce81cc96db049c18b4b678c4a174425985e496cb077c0c94a998e1e1fba31cc63915312d468e083c296931014ae44b33880a051258ec12706252c666c4901f065a420258ac1d91add0036887800c95f7147430884ca93eb495c2f184ca904f396441389f51e012b8618284fc95bb512c0304abd870e11b230ac61509952ade15b860f227d299e25e8a66956b0f641e14aaf8c522a7623d917e9533191422f4a97a5aa505a547c29102f20aa24c4cb41169211044c44a898c1e0c52543c2a30556190c4168908950b08e41cb82b704320a446e881cc85970b2c541c161085529e6293845e94cf130c2f24a519c1237fc18f8e18949b394c67f832d1c6d29062f2845e944f09ac6f14a0f88be0a7c28585e493e7142c2ea49d385220a8a4c5c29100fa42b24c1c291039925de0de81c310663f5489f49738c6e190c22f43e380a60f8a4abc1dd0321248e8d0811892370cb46994919aa3a3c42303c5630c0e132a48ac3d7062522ee6a988bb1fd923f6575951b12c923ee04b80911199230e046895a917f04e409f81cc91770c9c7ef48b99c4233c470048b58f62141a459c6cb0d7e158a458c33307be0ce2457c5e50d7d22b62a591228953019c25448a980ea57d410f48a780e653aa450c6bd00c522460de81b5032922360c2817b0399222e2538506910b450c031488389c6338a440c0f516a121fe1378f9c903351cc2f788190e8120d641a8ff090fb18ec312487380860e14057487187be0c4a437c4d321c121b61378dfa90d7012c27893aa90d3194c05748659e220732431c0fd0051218607480e70399217e273934690b7216c6df84cf1b79216e26a84db1c51215e6f0864e908b211437a43cb803e0f2a427c643278121261658424908b00d436b86c3290d210e33e842a8957137c255483d8efa0fe241dc1b914c520de778906b04d63ec241ac26f1cc120be1378ff8905b142c1324423884620aa410c821105a382c1148f68905b08ac1178dd49057149c1ae4421884223023d0c2cb085512c62cf8c1885af01ac16b427389ae1454163840d0b3e1e8425887590ede09ca0dcc1b907ee0fd453348279cb209bc1348fc490473bcc0b58db6904336d4774822d1d51207e4f989d913a60fcc4ea481d888210cc4b3481b82b600a240cc7ab09390f8e1f19290902f01fc1ad48139e0603aa408d479053120360ef847e901339447598e2c900f0a2c869480389c25322400c83304951ffe1968f9c8ff7134485147f989ba46a23fbc0f90fcb05cc0e647e198ce09ac61a47dd8aee1bfc1d294de8f5f01f40e647978e76275c4e6853913b51d5e1378bdc8e772b8456e853f15f51c3e1ac83570a4e10a2386c4e325724edc2d285a7050a1572093c1271f2d183e093860e850b049c14246e7824e45da36dc1271f791b660938e908d97049c9c84531824e14c2360c12729c91afe09394488d5b049c6844687824e4ef2341c1272a6919ee093900c8ce7049ca28465b824e200a329c1272a2118a609390b68c4b049c53c4605824e220a07cc12701f117c60938fa48a93049c87d450b824e494223fc12725bd11f60938e9c88f7049c9714479824e1f92237c1270ead117e0938686839b049c0e6444d88be462a207c3a525250eb60938f9706290c7609390410dd214ac04081f300860de489091bb2926152c7d392fb02c6077c86792d485af43bc0e0c0370d8106e652283f3148105461f88b32824f2fe40938b7b0c4a049c0a88f9c824f0b5ca21831d05ae04345bd8127075a31d2093c1b9175633041af803102a243bc11786f50dae1b0c0938167290d049e0a8835f024e32cc23c847b0382504c233861b23be145464741c186be049c659847908f6))) (q (q (ReplayFast.packedGroup 6 0x13c40a650e38b664b6a467c98712ba233cb0a8978a1c3098c40450cf90ce137c26a902aa19715940b2802907da01440e64d098cf2342285bc62923053f1e532843314b9370e52e843114952fc67e391ce8d931b246e18bf0a14710cc5745091946248ac52f500b82620fa4337900aa103030c539502782b2109a806c3a9157d402e33b867f13e93fde2ea8265025a05127f1c5d516fa05120a8c1511eed3f5691a92b09f8f45ac2c64fc59462252c5328a5d03a647927c2c3c31dd63ba2373c2631dd61b9a735cff91f0a09ac7654bd98cee19fc34089f4902f147c40b477797b209920a8c1510eed20768a285cf103a119c7fe4b359cd605ac6fd449b966a126c5a145278a4e44ba7dec17f10d11b660c2817b0db133a68ab8d6706e633a24c2c985011a2492780c5151e013eb634e865f0ca13e960259384917f047408f8177106622fa7cbcb77065a32da7c9c3d908bd3c3602584f11e1908ce0ec8232877b4b5c1de84ca961f2c5c1fa8b0e8cf704c433d453f8a7e171a7c8c127039a0eb406780289f07049c0e6807900511ebe03c87ae9f0308ac7254f7b9d4e20127b4d06923be3bc27b2d4550de13d8600c94a0822b39847648fd3022a3f9a7acd4df1305359605480a11ba104e609c8cf58ca64a92482c8fb12092f0e0eb92e092730f7441e48b9917224e467a832919d124e6195832f1c0923ee47d8938861b188c18649fb82fa11b2461c8c311fd272e4e594ad13f504d65e18d5a81a704d406947db8a2e3c0221cc3711ac90c3621c87da81a7034c1864ba5a67a2e949b94f5791ae52b44704f5580f60d6a7a8c07b03991f5e43e862f0c1e1f5a78fc60d05452f861ec900a883f0e345f0841f053921be16c945710dd10e687184389e1b45ec283491b9ef6246c7b04f0189b643dc1004ee98c520f0a772c015062d3b868348e1506e6419275bd33f03f93ad675a80970122233a75ac96f011a244a759c18b01613ac608082649d5f0e1c0584593826227d42c9867f2b6a557a756c04501f13aa63198b6796ce117a751c18901263c9a10ec21d0495096612c8a62884310840e64e9d831202c2748c545291e1bf404894969783558c5e085449c0308bc7004e7788164cea71cc5831c7139be778906904563dc2734cecb1fee08ac7aa4d1d9a3a0c9c7724e3981aa092a6e0d5a7071920f622f860f0bc9082e6e0820b1d6117263a285ef1079170e2b68b1e8943172425085c291eb23d486593a88f871cdc3e18e389cbb01d472cc2452a1539268a983a881973c240654e398a761632716c10104cd388678483a09c17473c15f8acd16ad376e6ed8aea9bdf37bc7374df584d23e026f7ced704d23e425d0ce2117424202415d5371ffd10761c9838d083a20aa657c4c3195d37867da82691de9376e8c78aa29bab3fdca588df29b9f391c1348f1e9a5b3e0c1348e60906b20d476444e989aa13c427449fd93fa142669685089b5b36b476c4dc3a74226126dfcef51c3208bc8394dbd9fde37c41178ec89b6b270c91589ea97572eac75d4dafa03209ac7c74dada04e09ac7c9421184d608426b7cc9d1d9d34ce71583a49a5b0dbcaa84c8fa15a092a0c3c1bb191d05f60c3817d039915ee1d195a90af64e32694c18302f20732634c35f2a5d04060808c689a132b846f0429387120e9c1494cf18d3e173a671c4d5249a07f2291c52306a9337652294ad145511eea3784c32b9d1086210847a99b754842d58bd9820a04045ec826299af148c1ad4cd59daa3ce46db4cc7998e3bc253cceeb0c49148e2918a7899a7297c8c78a309993105c1e244198832042a284cdff06d24022172c50909aa0b92663d52f20212f9e32385cc8b27164c5f34cc18cca48da5dfcbbf08bd32ee14a939d04cd32ce533845e995f12dc2ae4cab9e120e9a652c679074d327e271863b0d96157a64ecf8904d2399a649cf5104d2393a647c1b3032120661948818990700c49b5431da7020c721d8c1d30761078611481e08cb7077432d4c81a9ee52a25bec1c516f931ee34a95e6989316cc62449378a3e24da63ac0431d6d0f3e34f83ce84eb31d413a4c798802370a447c12f111d31d6129801298db105c1ba84b506b6008c25b83c88faf154c2a682530026132a372c1ed0fad12be1639244876311cc37242b1895e0ec2036c1ef00d903c615880f08e5308bc394480f83ba203a27ec57309f922b61af88ac946744f48344a2f9c7e09a478b441f883e0e32511c0931d4a255a4fed04f1c2e0d9480945b58b6a5314869476193fa288c5198a350ec228ba634c1050399319e6d7925d21d931861f98b068eef1ddc5a0496b81263c0a4aac94712aa25aa62fc2612612098a62ece631d9609a47c2496da99e2a8a424c629109125662b283e885af0dac16b495592b225b4092895482a30fdc0a845318aca0f5c02a447b88f614c262acd7b20260cb48364c538aa61a747248de124ad27d64fa845e8cab1a7432a4c518b52042a625c041273d31261478262988f01fc1ab4c41851e19ca406c2ab101a0a9261ed4ad13f130de33c865483bf077c05380ea986b1a5415d4c2b93de30ac4f549e180860e0c453493786ee3e9a402c9e1295a270223ec80508f912268c78489126d30ce99f8200986326fca5689d484af26ac12b89a698570fcc4f34c2993a227bc1fb89ea984705e44304c218c1e) (ReplayFast.packedGroup 6 0x16fe2f785be84af095c20a4bfd9b2a342c1378d208da30c8c1978d6d0da233aa292c1cd0202149236ad06d1de6385c36a8f72969f3b347c38e65218e3fea0fccecf1f1207e4733419fa9de4f040cf4b439e0a3a541348fc8962b1624a634a6782aa424c5338cd695c308ac6ee4adb84862a1249fc4fb0631122624489c5140a24fa54dce9706e236a254ace4706e2366a47bc35f08d923d62ba8ae090fb02c40c2886880cb0ce420388f700ca173432484e30a5a05042e892c506660bc498e825510fa160c47a8a8b9a5a3b2247bc339080e23da4dacbfd0bc523de19c88f700ca14b498e921904aa0ccc321863705e2183c20281430276050489f81cd13160a3471c932911e923de19c80652782486415282ab056a055c12a8333080a44fc35642d589a60b5247aca63159a298447688f514a5220e9cb85e5193d1ff69cb86b5292a17944b945c3a95a170a3ebc3011c41019619c840506720fbc19982f1080e23dc3fe85530a9a155c2cb8595049e14b468f93d503ae26d4441819b0fae1524638811100ca2b6c54549b5849e0ce41f787fd0aae101c4da83330b2e16549ea88350c9a4ca48b6882d051a15249e68aa905452a2e4898a0d13be2a5405e8eb52591279e4f38a1315364b4c59647fd8672101c19c840506660bc419c83ef0a5a2c54a568b430d1e297c15d87350e661dd43ec87cf0ffa2a2c9068b4e962b2afc562833907de28c45618abb1202176c58a473d854a438236ec73d087a1b726a3cdb71c3a09bc6d14d1f92022afc5618a07138649ec55648f791ee24024dac9b5134920b6391882c991f2d0c21b8b3693df02c40208fbc937b1c3c21349b5991e298a490c9b513de27c44d28125137923de49288f7124248bc16040d780e2035a565c901295a2492563c62910792ac64e194ad13d529be68f8d9104d6351a061c0c3210124ce741906d1de6431c7d9492f86620e8a48bcac7086e2ac236ec73d08622b2a061c6dd018610c453748e791ce28d2393c727125a24cc48b4727925e1c9a499c437126524be21e8431125d32ee8d693d4995701ec6554c8381ea2f52620ce651d9a09a47c345018d7614020ced0351af63bcc0ce906c976b10c421e8b3c84e70d9c13947ed8d161fb2292c07d1975108e3368bb48617137c64142d7845e0b5a10ec57f06150336066821c84931494124407f80fe108a431c1f510c5227600982531139014e0298314941f0ad4507420784da081a298c0150a612a661af8a98878312dc1e047f780821fda5dac67918811a061b68bb4873b1a041ce419f995e067c3518a40a4330c6c0a091968b87170c08d456b8ad215ac3ce4fc79f8e297a90bc5e1230d3d767ae82291da5485622089eaa427226ca774eff9fa63bfc76452039e22065a900c08d12a147ee71c82549a67396422f4939811e237a320cd331c7118d6320863512721afa8facac3295a2d028f5c0d504a9477e8ce8254846f08dc8e5d41f27a947269378a52889b47e44d24237889a20d44d280b1046e139482291f8846f113441a831b0a5a08da082c26504c604148ba51018d3e1144afe42378162252c4d288ed14c228c475a81d10d3208dc7ce8dec9ea302344d041a1929626945308a4b1462297434c81a0917f024446442498492537a40bc24704a91f8640b8f511f31113635a8561117e47240c5804122025624a4994d724ca11348c395b30fc2415e82b8dc39b86297a3f0d395008202bc038817f026e1f843fb51c9917e4f3435a8561089a2d2476591a984b244c282bc25919a53b2e1328808991f46a447648bf9d96047408f81dd0d6a158412a88330baa4b1c45f889b032e055464748bf9d960adca0f88bf06713b2e0c881870d82077482b86b504ce0c6c4048ecaa353292c52f927b1401469607a80f31f5d2f663378bd891cf076447348cb83b2232a8d0c4e506712bee57d829ca33f0404130519da27e092a8cdc3272069465e41a8eca93133fac8c18988909312fc4218848980b147415a8c04a317442c821d18314c53b2e7648d531fe2410c791482f9cc620bc76551858dfe0e8c2bf831699f3338466f826f19f1460e7f48fed0bde3fc28bdd0710bde41b2784cf4d1e121bfa8bbcd4d0325433e0f284070289410e26f92fe9dbf410c6c54edb8bc245ba210d0cf10ce3b7c2688eda87b30f6c1ec84209cbf397c1378fdc9b5f36bc76a516d89f649aa7cace7304d23e5258ed31b163945ae34f91daa237177488d51579cda3a141968d06a2a735a41358d3c9a1309842d9829c80f301e402880d6967710cc59d46939a1227d22fac6930be9453e4048a3e977f123c5df4cfb806600f467d51478bde1702851d0a315e131865858c61160528b60ee8ea5213910fe51d8a2b148a10fc91547618ec228b28a1c63b227b29e42e85137a3064ed425f87a0a26328c4a568a5e832306f40da8190a23b52b45514d8d80f6363288dc5030b1a52642fc5119aa324464194832f1ac1446680a832b1af9445e76585ef1da53d360678f4ca22741d480c832d1b01442e41a93952a45226e338889aa20f2f2426f820126260a1a880c66f2bc51cb639681448bc746749a6430b8616178a5fec3c322fe2ff48e050fb98e2329c195832917052fae0c081448fc31f845f550f7826e07320c0c18102ee073287ac04b03c143be828832d1ae5439e2f79180829b)) (q (ReplayFast.packedGroup 6 0x4fa41c486c92c322504566848880ff102401080d3013204ec0a08085020e044443080e703c601fc0498f7f147e202408082610052058c0528821103901fe04c813b028202140888861051a0fbc6ca4021813204ec0a08085020e0444430824d0812039c1f781e304a600840ae807f034a0c546af81f905272a2c66e41f98b9e0fbc8ad863f054629e40b185d1096a161414986c902bf5864618407f87de094c03f415d8b6a1ddc25f85af062a49b203fc99b1abe0f5c0fc4021813204ec0a08085020e0444430824d0812039c1f781e304a60054010801f2a065474187853106be0f740ae85cf132601fc1c4915b0c7a11540af90ca80ff264c03f80b5118218fc7bf8a8b1dfd05761af825301b20574217884319a635c41469196908707e41468f7e82bb0d7c12980d9071201fc05a88c10d46195c1468d7103f228fa083c09901ce078c12991bb00864eb463a84b70976139c3bb815d02822554083802882bb05043569617108635244048fc718c5041e0ad815d020e0a8c0fc865710392556204814107de14c449ac99b03f34ca453181f90a0628dca538a70915b024c57d48a183c6452c89a8d572b4e0eb46e088ad1abe2b5214bd617052d208623286568c6b2b544e8853d15d90d662618358834b12cc0d2444d92d252b44ad42fd93c629dc4108d1311420bf220ec5cf14f2174431884b30b0a290214ec5cf04a6138c8a69142833f47e4af78835126901f603e82950fa638b204cc13b0282078c12680eb1aae44d4062819f0132433c20189a7053a4b2ca6f82490dd21a1c25e84b5098614a42f2829b08be09942478019071e4b6445d8fd115a90a760f1914b226a094c14e841d17ce37746fc8d5f13a1107645d9196853b355c0f1849922d619b4678829d117645144aa8b351ff902660f180eb018a452c89a8d57027605041f78b9d01324b2ca6f8687115a107425a84c302e21b245d685d108ca513a04cc09303c603ac06280c702822e740238029229644d46ab813b04a6026422686351012042c2e7863d0c6216a456f85d1081216147c94635a21e381408284bf0b5e5424ab0444d885e0fbc2e18415080a0ccca848df91d8a12fc31a93c08133024c0f180eb018a031c0a08b9d008e00a48a58d571b3204ec06c844d0b9e186c04c92c518a2174204cc4b3099a138ca8487f1072637e4701809913992e760f180eb018a452c89a814104a62e746ee8bd7259620d4710cdbd13492f5e6ee8bd69c0b1a8c23381710dcd377627385cf0c7a44f25cec1e301d6031489a8d5702762e7496594df0dd21a1c1c784b5098614a4904874a973b2e745eb8d9189ce4b125ebc141089b20d42264b9d8282094c5eb85cf17392f5e6ab81e301d603148a5913504a62f5c27391430ba2130c2d385a908520d741c786c91fd52f5e1298b9d9012170c462c31b232d170e8fc8b9c833f078c07580c7018a452c89a814102760aac151860d033e170c8b59227219e123c228864d15120d5c6af86d5a2462b522e1c19f05460aac30681e301d6031c8a591350b8610bc3228adf07de44d415182ab0c1a2a246af8dda8b87067c15182ab0c1a078c07580c5049a05041f780d90b864b2ca6f828b23fa0e4c3f884b509861b245d685d11ae1170e15182ab0c1a078c07580c52296355c06c9617221e2f5c462870f0d9227f436a419f85460aac0f180eb018a452c89a8d57049a094c6ee8d9109ca19349658937236e170c8f88405033d170e29683ef06be170a6faca37231e29c22e1c25301b2170c36a43ed88122a245ec83ec9bbb183409d814104a645ac91390cf0806123c17384b3096a1614a6f8a0e9b23094c126913503c6452c1558d6d02820fbc6c88d95a65244c26c8d4031d4e2ac20afc2b502be29e49ec481b8276206c35645c3a2be170caaa4d71884229346954d21820234826b6c63f14f2498a406c18f1a52203433a867d0c9d282650489cc9a9319d494d4d45813e02946e84d3f9bea3b1a69dcd3b14c521761b68a1e90b3360468d826b1a852146428885d10b252b269dc9ab294e2672695ce530f8a33fa690ceb11dd620b24ccc7971331346668c8d2a9a3f09ac8834d19865e3d8a5ccc021062d2c761258e390cb929465cc8fe4838f1e5c0e349a79aae44d458e49a393463814714836d1c49268e4d1902906de42124d1c37306e2408a4ccced11fb6356c1d78f2881334e24528809925d9220e2ad86b51105264e0df81bd0202548238dc9a3134e266438d8992883b0e3420e86e905392f5e97d8d3a978f2f5c5e34d1393c629dc193882090b3298c42c83f310b916fe26885be9a17135426884cf1e152f5e6858d19064a344a5e3cedf178e2f5c77e4bc7978e09ac6a283271f3d228645087529a3b28dc9158a708c274bec82082250c26109268ccd491b29344e773904704d63e8a685c323065e2f1c69f826b1ae12f5e1358fc0935b3efc83f826b1df5266e9948cdc84fb140c2c841f9a0e641d482f8ef51d0a55247ba4149901226b44cc8935133626740fc86910292074c15f91170e7209f4863949a826b04d403186b90dde342c5eb8ffe9a17558c88b4d099a123fda5cec9ad126a267c4ce899314c615bc28191bc93c7344c4f18b9c99d713948224bc79a3a0cbc1918d1893c72f1c6894941939225044f1919513f1067e3fe819e99af3bd4839822b1ee9) (q (ReplayFast.packedGroup 6 0x262029c021055656640f180eb23e603146ab824d2296009c129805329be1ba496584bd096a2282029d11905560a8c14b81f51fee443c07e84bf098612dc2d78eeb075a402c31c8a8705320e4c3f889cc804f008419b83390636078c013808500864d2407380f9049a05140298123025a09841519327012635143a584e70546094c06c880914c604d40a44053808600840f1814523e645a4097824d00a60a5c0fa8ff71a8a50aa013c0210672078c12680eb2372355c06280c723e60114431833f004e5664979949d055619b41c0841d102237e4490402780420cdc19c81e301d647cc022833f05be009c12680630615009e01081e301d647cc0908027018a06942e88b6f098616941e0430b83c603ac06280c7004247cc19c804510c6355c8dc841d052e048407f802706165084ab28c09079e122476d918a891330ac12c8c03211a555c6078f5c879f553c1e7430b83c603ac06280c7004247cc19c804510c60c2a20ed4df1f761a1a1e7ce6b13490c2ea918e2080c70cfc1af802103c603ac8f98339008a048407f80ed018a031c4318337049a355c8a5831b04a60aac15196170c3635b414094df0dd24b2c28784bd071e2dbc21783cd0042094c06c83cf00c626945318d1d1b7e17bc27f8d0b1f721c5c831406390b2018c35b86b90ed21bbc6da841d091208bc70e830b1bc512267db826b20ed10767778bab076d0f3e70a88371ed10cfe01081e301d647cc19c8045018a031c4318d57049a32ec8d884b5096e537c14b961723150c3e4ea89bf185252b2181c60f062d0b5e551922b15d50a666898f771b71026604c9616852347cc7fb80fd0986537c684405d9b1201747a342778c8a1a8a0e3d1930bf105961898311002a1d8a0b1c06b29d905761498ef51c320b5c8284147a23a2baa052c5030bed026625a94de8043050413b809900420fbc0528131080a100c99e80e703c60934a238525096a130c2e8899a816b0934a2388a909861dda052c1c7080e02640738021267a1ab44e9813b016a09340b29327288e547400c80a502c6130c0a3815c838f071c05a83330811071e04c802101ce4cf405a804302cb04ec0f981e3049a547440d40b584ee026401080e703c6071c05a840507ba0f5c14880e7267a078c85f80751cb20594073933d03c642fc03e80751cb228fc1268809259a1ba42e783030711059699e8075151e0a649e3816482b718fc5b340b581320084073933d0d5a071c1f780b5080e274c07381e3049a4c9c96694470dd2014c0ad84b50986540c2e883891d9610bc66940b581320084073933d0d5a09dc0f18409016a2a3c8a285cf1fe1071e19881c68523540c126805282cb0a4431c904121fa0592029d33d00ea511c94984bd00a50c0e31e863111810a664c582910c724a0213bc31b038e026401080e7267a1ab44e98f7e816b49f41e795031c5602d20e3c09900424eb425a824d288d04565518a7f12ca549457740218282008205ad1850625008601084070806026407380b52692078c0428253022204549e386b50ac2220c8b583cf28760576765815c822b4d2493e8caf0b9a0aac3bb8f7f229d02d60f1824d0042101c201809901ce0214129813b016a540c910811110c2051c08a815d079e058c155919f1efe071a0aec2530341051e1298cf1034a476c18b857b0839045604c813b010a008420381e301ce100c05a922102222184a81824d04a64ca41468777233e3dfc25f84c3246a0c5c890951f1a421a7c4cc410784ee3f3c78582691d3502d693e82ab0b9e02d47bf9196816b0aac8dd93ad18ea12cc25b84990eee19c440486ff147e0c4445d4021813200849a480850282044409d886103c6194c1f78253049a02d42028333020e024c08a85b909c61734441862f17ce4b148a180a505320c0c0b08253169e555419f8c35159a1cd439887d90e4a4b944f34115918a041e9a483330636021408880d928760aac151828d0c92190c31b816302b6183c083830302ba334c7498dad14de22143f3410788420c6c06c95092a060d7c0a340b5849a02640109349010a0504088813b10c2094c20480b51efe28fc08385cd157a20747ea8808820f024c9a480850222094c41a84e317ce4b142e8914318821ad406980a502c223f205ac09900424d240428141022204ec43083ef05560a34324899b07de29348984021816a050401084050132039c04281e3061e336c08381110dc22a2c08a410780420c3c05a81e30132039c66d814101b20cc45458106861f02d40a088c500410a4e81c8d7f1dee376483941f99ef208ac77c40b582760504010809901ce078c15182b50d5a194c0ad828d02c602d42c7815d07de0a4c8ad8932816b00840f182a3056a026407386ad02c60a340ad813b0ca605041f780b502ba07e4a8481a505274ca466941f993c224ca05ac2a3056a101404c80e70d5a0a34155860d049a04ec0a0831b07de094c06c95032a3a0d7c19883091dba051c8ad863f071202d45b341479a5644c2083cec91fda354c6ec8fde80ff139cad340218276050404c808503c6008400b809f0ca60ba40884021849a102409d81410132039c04283ef03c6041c0888861004256dc069807f1326051c0afcf7f0525051e2e78409010a0fbc129915b0c7e0a8c319816302b6051c0af815d904a2ef43644147828e0fbc6af83dd1182) (ReplayFast.packedGroup 6 0xcdc17344b98af253ba244c58304a910fe13e95be883b1684079892288333aa42e743edaa5a1ce43668767295e03821f2c2232c2d0f6e130826300461f4a1e7d2051a650c2e1858e1e8797405c804836720250cfe1b695d2861f19c461b430b8616538480f40dfa13e037a185c36f06da388a17ec3a1074e070c3f0429d82a20fbcad8426d80624e2a112c1f31ba2089411188330d81097e136825e853311840cc421d843a314a14bcaed15462b8cb0a89068527339c6038d14852335747ee832d200109362308656847714a41114227a12a45cc34341e384d63c5a0efc04b1d41057e6a18fb5065a3e3a0aecd9f10da36c20adce631be605ac7f9414f8cce527a0a4ce8520ea09bc77a41359cbe3b1a097d17b20c9049618a84010631048e32186370aa227d208ac4f927d1042e6c09075064e40ea07fcef920ee08bc70e40eb9bfa5302072c3271c1103264d5899d1342053c4d740c7987a2722062c99f13b626cc09289ba816b0f6c54e40a387960c62013c3e109f616b42f24021804231640134021804e028c01081892269028e0108027037e028c072842f12ae02141f2867d056a19d40f1825301b2541c062811124420cc4a9490db22c6194439e8d1d19020a4a051c027004207240ef80b5010a028c0638027038a072401080c51019031e8558110818b02145f940b5a26a009a053c22f1e85018e0ba90f6805332045304027804e00a401081e3014e047c08e813700c6452c8da8812814f078c0148021016a028c013809d0216031c2e791ed01ce031409d886102a61b04a0a80a707de48840af40c7818a078c0148021016a028c013809d021604ec0539221010a094c12680e70d82467c4048f7f133e27fc5238a2514561c1451d40c583c600a401080b50146009c04e80ff021502d601380290042078c129914b01d646e45fd91b5018e380c0c891f3134e517425984bd09f6456c20183d70c7209dc1f6802103c603ac0c880c50192089c8f983ef04a631242ae8934804f0084013809d014e028c05a811d1d4618b488281410be2024c51640b58052009c01080a72442357c04e80a303c602d444c909c81ff04ec61140b58276008401380a3016a024c48c8860816b009c6118020804f00840f180eb018a355c0638a23229600a406c80b5023e04740a0850d10c6063407f84bb2b860bb488c842110aa225444e8879061e009c29e93f6816b00840f180eb018a355c0638a232372452c014825317f647cc21783ef22b6045499280b5059e11841ba840904ee0a941e68123025e0bb400c801b026a38c48878c4904ca130c1f6413584a603645318df50a060572097c1e301d647cc20483cd07de032406c84b529be0bf4558412381b230c417e828b133502d60f1802101d603146ab80c714462fec99291f322b60fbc064914b04a60ba417382e3003212d425b826529be02d48f6845308060f140918e311a261c6a091d1450f2e41ea05ac0d908120f3405a41158042078c07580c51aae031c5118bfb23e6456c1f7842f0052357c2108115059e376a08ac02117f6355c1298115113e158208ac02103c603ac0628d57018e288c064914b04a6036408a82a1228a1e5c92590491b2e40948164115854a47b422c934f1411042e84e930109822e6207fd5f91e0502d61f782fd18624bbc69d40998516467a031c7f7220a25aa02ec6b5272e22ba014c1e3049a00a409b93d500ba008408e811f03c6094c8a580eb1aae204c06284c50976024c8d8818d059e018c1ae838f16e20a8411d4063812657b415291b7126e07cc753883e805300840f180290146029c04e80630e9612ec793909d10c20cc4a8e84b880c700a40738021014e2d240f18339080e04ec3568c230d8205648cf8a8b20ad00a60108b4903c6094c8a580eb2372355c5b280c5018e0644867842f22b609dc04c80631ea6118417083811f0a0a94014828b1d4e36d2014c10b00524ca442840638042078c07581911aae2d948a58253016a1b9c14582a100c6118a05ac1e301d603140108d5716ca452c05a92c708c6185c0318223049232ca05ac02103c603ac0c88d5716ca456c1528459013f4ca482b40998042078c0758191018e355c5b291b922962d24a84804715be13044098c490831018e30b80c500422dec1e386d31f4e544c25e8a0e8043008415a82a318b1017607387f680a754bc8a940279b5e1f1442c4021804e0084029805d00c648849a493ad0706139cae186571311018e02e80530042009c0f19119013247cc8b480b500c5026602981e301ce2cca031c0930042078c980814522d204b46a28d09229e173cacc8f7718ba10fa02ec0530042009c0f182a3055601740219221275a027c25a84b7097642747fb908b1d5a03ec06494df121101760298021004e446402e89d300c604dc4304063971a01d401082ab2b320a8c30681e326023ddc51f8e5902b6209a02ec05d211603f407d961680bb008415595990546078c12980d9260205148b48f77121207d47fb8d45096e18d408a87fd00ba407a029c021004e078c8a5824d01d646e46ab91f300a60a4420e8063008a2e3cad381211bf212cc07f83ad187253a47f4406380a6078c01080eb1aae093414891b9083a009c88c8063053a173c6fc9599061d018e12995230b85014e01081e301d647cc6ab824d004e014c02295a7098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c3ce859f1995072628c825d1776071408882eb056a0adc0e48b61170e2dd413786230df64c9c3ab41c98a32071408882eb04ba0c9c05181c919a22f7c64d859f2b0a1dc460c4519838a04441bc82e88393188c12e8c1109e2028c0e48c910ffa2f2a0e4cc1103da09cc65040a38cfa06fc08881c518ea10ac34281c905da321437f84b3096e028a015cbf515ba04440e286850cea16644088111008a2f3c33a86850b3248ec575802b182207b43918c4304d203cc0ff86f715da13c457d8b8916ea2da42d082c70a321baa57dcc1103da330c6128c8b0b4201ba576c111008630445d88b83193230b40258229095d2bae26a93628e4700643914ae38222010c00b82b5056e08bc115821f172d2b760888043226a4c72037c51900dd2af626f8a9784de14023c1c35f056a0adc9bf936518491d5e5c3822b16d1071654b81c5269204420e2c31b18220ad40db81bf16ee44d43ab8a9d263a161c5d88b910062135471387b10dee1e0c5cf82a3040a0a940e2864d277e064a54ed135263d21ae26d92fe8eaf44d498e8587226a0c6c608931f196e48ec2788c2517ea13549bb84d5045250da23dc37508f515ee2ee85f487d31364116857b279507165cd8b9104d62eda088ca9d022221ac62c8c7116c62d840e28b8706e208bc50f41c5838a06dc15b83e9040a2da45c482291f2e1d5a54ec111010a21ac62c81c5036e0adc9df8b6316d62a745c383e9265608145b4861b171208a468f4a9d90d62d8c0888c710566050487d4a9780424c7a435c111004231c45f78cb7263a304419684f10066161c43e886b0a0e02443d886f729022fd2088cba704ba0442547cc0118c92a1e1eb93a2914f012c53f85ef114d29fe197887a80bf012c19785ef00be229e8bc87fa8d5f0f5c453406f858e01bc3574a7986d643b2537c4171c5529067da832d1a85229e66480232b450f2620583c890fb0cb47d04861914e218443e4a2da0821ba4ade8a96944b38acade904094473a1c7c08e32941f2504719802f1a3522a628c8f348d4f0e0ca52446b86be11ac29695b91afa3bd46df831b09b617dc7a0446b9c320dcc446852d06be41d42358e85008a41b48d88c6d1dea36fc82f88a90dda1bcc3b487bd0d4e3fb2454c4d7286d1a9e0c690a70112096c87f828688d74dc41b9888d20da417c20b8ef5021211ac079808888f731b43a58017003211ea17fc6ed0de61a9c3de82ff094e1fd2446c8a920a20d8c80a888d269641d477a84db06be488418d88131d0a05246be8501807612ac99185010de92236828836720d902d60c280b5111927fe01080b08a7f09bc26b859f04f61dcc3b486f70f9614fc3c749f38dea00ec1379318915322a470c43c189860f023fbc25d0fed27be9df89f2910b0b244424851837a214209cc25d02711b9e12e86e6902b097440a481d86620f4a316c25d13dd0d4e33f881c825b04b431640cf819e0d4a4c9c1b11325108e33e842293cf0084a49457d8a42468a066c57d01991f9602080ab02fe09743f248cb83b6008446549e18cee2f82437c4cf10dd146e28d8c048c2b07cc7c144c989ce18521e0c4c90781276e2689146916f097467a430d86da0c3213ac5772322101418092a3116e2e2c33d82751799088e3d7822293b3024c0ee92029397272c2de80c693af011485049bb86b632ac1aa49af9dea304c77140a387ae028a1f4c52124763d621f3c3e907ce13ec18a49a7927648544f846c783ba1b1a4ccc4e5182926266778d2f0452346a4c1cbed1c2d25ae0fc907692ab0d840954941806200ec6834939865e35ca49bc9371dea134c76a493789aa138480a493584de40aa499c6a10b3222cc24c438791220e1c0c849238ac21ad49e68d010161246664b875c91bf0dac63348c589aa0cb42fb48c180420192072ccef01ca3862457d03d1b060c9c83c48a986d64142450c1bd2126461210ec2530026087244fcbe31df12276af7893a913706f40da81928ebf38e43af8b1c89fb155427e8274913319e4a33945e912b291c4748a3d24de2912442c1f12731031606289d891070cac26c8c8890f3062c32b425d84ba3162436d34900c9218e538825311e1215e8b48956874707748b48194874343b4035933684930e8412483a290ab008446f4851837606fc4c1484386be42aa41fcf29045e371a412c26b21cd04fe28f813e904300dc172481d8cde20b240dc59f0b8920560c581389027008475946d98cc61b64058481186ee47c2303c51d0c0d203627393ac8ffb00bc13783b8827f13941bb855e827304fc09c42f589aa520419382f48fa71354193804d04d91f16010811d1ec104e601081388ec7012c56e85448e37008412a47178c9a0e042b047058a2e14547b646e7831204f409b8cf48dc3066c22f46b98ba2066c2d489588ca74734adf46519e9a474a322c69d0b3118d61d086ff066247ca316c11d28d917e634a85f28bef012c13645f189b63ada00fc0130032007c9e686c68b87170c9e682668b8745dc0cc45b585ce0ba42598ee48b5f0f74610458f897a12d494588568b0b02d40e6457ba4ba20522bcc67f0d0a226c64f830e8a6300dc9ab94368a53273c4df88d92c2a275a292d13b188e064a286c93913bd13e67958e9f04d63c520add54f02b50b5e16b90a315d5131e36082a482b706640ad893a898b443c97d92b08983) (ReplayFast.packedGroup 6 0x4dc08e811f02ee06047a682f1824e0c4a16fd3b523e61a0a0e4c45303925454098827587d630e490b95c88393545422980518262008400981dd2b8e2a3c08e811f02ee01447a6897307ce12fc8c341298f86583a08bca070e3604a450b928f022d04a650d86950e36008447281291286483c50e869d039228342ab8997221a3d6c05f8a10839304a48ca89428253286c34a802111ca0774a5683ef07e6284c4cb82c124561ce43b38129141a10c49188a15016e056433a4129822e464438d802111ca0e5c13a8339066e284416f82f1017e0ef41cc8a150ace10cc9468a1c822f045c50d8a0b142e0fdc5004117822e286c0948a1d140e00844728a11017e1a548f689431eb6265a094c02111ca281c08b8a11017e04a4506925b132d04a650d86890042239408b8a11017e282c1af82cf1286281c7ad80e314321a842b89225261628542178128822f282c50d802111ca07241f783f707ea285c50981e52b6228643488503140e075c24a95ad2b5e19bc50e916f0756045c50685390b1a4f4c3e4411788ba50944a18117142907260e48a17140352b450341c9940e2bb450c8a1b004223940eb93d10e6a1ccc3ec87cf039228743509225085e401c50041c99436008447281d727a21ce48f689430d42008447281c9244a28342178f7c95db281c01088e5141610fc50d42fb85f601346924aeb907e36aa516ca2d1bf12b8e26d91dd03f92b7e00982551c1e4c82327c6571e3e193a56ece8f1b4a08bc71a4ac791d228ac523930d147916062c0824a83a724ec0e981d111ad2abeab18031270529864768a6114624c345294aaba162151a430cdc906e23d0a015c02b10c102d601580b488df00ac2374933805624ca10ec02b04391b6601586d88f5f00ac3d7441980561062370c02b0dc116be01585ae879f00ac1e741238056048a113c02b044d0bf601582fc860700ac181405d80560172031c02b00c501f6015807c953b00ac756409980560262547c02b17d52a26015919e94cf00ac5334a6980562b1a3f0c02b0fc10f6601583d8946f00ac85b49fb80562efa4fbc02b13f5060601581808d2700ac349467b805619ea4fac02b1dd121a601588688c2b00ac30a497380563e42264c02b0991164e0158592907b00ac41e493d80562aaa45ac02b1c590406015810082fb00ac0be48b380562dfa438c02b1a51148e015852290cb00ac4b9484b805627d23c1c02b18411dc601588708eaf00ac56f47238056308a31cc02b0c711c360158b6c8dff00ac5b946fb80562a22375c02b11651b2e015870c875b00ac1d641278056049a307c02b0c1d0a1601582848d7f00ac36546ad80561afa343c02b0d591a1601586868d0700ac3414673805619ca314c02b0c51189601586248c0b00ac302467d80564c6a07cc02b01f119d601590be8a1700ac2854479805611e222fc02b08bd073601581cc8bd700ac5574585829624f22b8c6a1089e48922adc32f1e35152648389d1011a259228cc02b0b09143659c8b471582536c4c3447d86620e221f6cc0d238e27dc59e4105820a46621e8c01721810f260eb856d017e0fb4adf43b7828244620a7d1ff0a06053a1d8c08d25e1053626a814c86c300ac0ee8864839f0c6c0e7433f867e414c1b0906e84934b54374824885e70de4ac342e58086524a15bc22b27950ad62a48ba484bb008448242239bf63b4c1179002840b00ac1114129a4821ccc3e787390e5e1b7c398868f03a60ab423991e50c0205bc8f184132bf642f401a82c700d643b42cf80f518ce1ecc8648769189e0edc05f83b107a204a43d186a50ae2212a0e4c021049e23940f2923d089e10bc91382cf1286287450d8a150d12052c50395d9132d07161e48348837f3ad4286893a836f2ab456285391581046693183328223191c2ad40618de61ef440d402b97ea046401593c30222071403f84e705da4eb4adc8b8317762d845b5801716be135413481ff0dea1b0c0db835f16be04440e2807f16c20ad415b821f039201845b441b7802e0ad415b8ae3043e06da08cc1110056139c0e282b5056e0bb49d6801702322b8c10f81b71766081460041b784522a3c1028c2e82330714088802b2b72139c9d693c300fe0ad40db81bf0392064c08c82a31789072608883811539046608884e7038a4eb4adc8cb729021bd436184d506be00c415a82b7023231345cd816b266a14c460d937f187d04660e2811109ce4eb45d380f304d2520437a86d709aa04440e295b900623044025807f095e072464a816b02310726a4086f50d8600c43c140a380620cbc172402b998632dc0158b7680c34cd40b58b808057028c5fa825d0056146460884f115d6561437787ab0a0a44d40e4402b80c20c9c5fa825d1822012c575802b0a0617ac33a826f2b0a2be437690a520b20bcc0e2847d02210bce13783ef146e529c1798a710e6a100c3ba920d14d119d65fa825d0a3305045e7406197ea2bac0188c11009613c40108061263a1af42c388b484bb00c4608804b09e22bac653832f0bde45f2051c0a316ee071408882eb04ba19f433a8c750c9e14645ef8bdb0c462bc228ccc1100962fd4575826f2b0a442437780d90f56389c0e4c5872639028e5fa8aeb0056028c653832f16ed028e0e2811105d6097460884f103da31d428c81c917b633645c08c952b0a0c9c16385150dda)) (q (ReplayFast.packedGroup 6 0x114e1b98fd687c70dd41f1443188ee313c3ad876f2b05104623b847508e20b8c57f8b0718f22c0a1f1ccb905c62de45fb831b066206b43a88c8686cb00e41b243c5882e2c121b7c16713ad0d961b8957c863f01ac23b847306d255c4229430186e655fa0d6c22f2901068e66281a306ca0c0463984dd06362ea445e8c8d035a0dec65883c50c360dba0d6c03919720c7c0d68ca8863f0c6c01c91411946137445e8c8d197200e418f83e3190e186c35783c519610c061b2831b034633141808331175232e45bc8c8705ee1d4c3a686f70eb20d2ca0f8bd12b0a2fda1a5c35f06ee0d14646430186ca0c6c0d1847508e22ea4654830106be0ddc64683452aee1d6a180cca903462ea42728365198a0c04646806b069617bc65c434b863611dc239847508e20fe43bc877b21921f34ace834b184e127c2568411210d0c0665481a317520d94662847308ea11c428f813f1332094c65c85ef0862123cae6835506022d32247c9f9162e0244498443189ca1302207cc1f2b3a31aa1b2c43118e6103c66284dd06ca068c5d442d588ea11c42f7832907f24fe416a440f881e32320d6c47508e206b2229c47308e20da4ab944339752323463984dd06c910c620781a309ca2ea46468431264a32c2218c47308e20da41a2875b0f12569cab98bd0881f068c6628ba9081e2044639440f99720f8c30d83c51962193462d43e386de32c41bd8039063e321c1f187450fce2de21f1c47508e21dbc3be958319461abc65485ef06520fe21b7c47308e221d41b787450f12316c223816705550f16239847110ea0dbcaa9436586ca0d143aa941c86ff2ea4658836f18e50c7e18f92bb21e60bda0d6c3290b924aea0d1c02106fe0f14042852d08e611c41f181ad081e186c0d180b11d5e0d7c6138cb1191a5674ab78444881f15841af8c27191a5674864873f07eb200c5fb41ad810a14b40d681a30ac20e1463941adaada31ca0d1c66908e6068c0d6866108e247b4a6b8b530d9e24b21f1c37f078a47ec7d4437fa69231cc65c83c5184e094c1f1837f191a5674864873f18b621343738cb112aa2f421bfc25326c20dfca3480b087c7094c2388925010a06b46398cb904a61984238930b00ca2de41968aa6878b4b341278cc50a5a021401083c507c601d4439852118e6468c20793f316f22f445fb8cb904de1ffa1f1c66908ee068c0d6866108e2247c3678b2a878b4b3401080850a5a19a423b8473034606b433083f507c60dfc1d283c5123a1b3c59443f5849e4b321f1c9ff23da15821e2c8f90c2e00848ea952b1d5d0be623b8475009a0c8417c43c386c655ea1d5c477189e56443ae40ad878645fc22980ac86b3188c14342f1a2b20f0a167c88d20e5031632f90f880a3031417883ab00a2100c1678021078a114c0ac92dd29a219b4a95842900ee4f3412a917f25aa0d621e2c0c500a2100c167802108620fd41e293cd00a2100c06282cf080e0bc41de91ed07c610c41fa83c309860f14011835b0da910c68f682cf0ac10fd68f685cf059e47b40288403080e0eac17880c507c60ef40b38797229245141f5907b2be240b21f1c3bd05d20b8c8f88019078a1e5c83043bd9abe0c94a0d82e8864b357c1719030818b093c1678051080e0bc494c94690d420c94886840323da00845e685990a460ef463a82e9002e0064a868e59078a04ec360817d01890ef620380211abe04ec36c86d4818b0b8c6fc903101890c96167859523da2ffc9c78051080e47c4a34805108061a8494c842f05e2101c1f791ed0042179422f85fd1abe451455193f1077a2bcc494891085e30144203840323da0b3c0ee832508a6123c17883e30e1a12cc27d857f126647b40288407064a100c0ee82cf08a6123c17886410e350fae744915722890f8e02883250806114c167848f14ce07740288407064a123c20191ed08a60b3c1788641037a56ac38d42f185e20c4430281570c310c96028840708060b3c0ee8325103a539c17482e7037a05540ac8015096a0d6c8c24325a5320eac02882cf03ba04ec1f194d1064a07221f1c3e3059e0f9e010866287c701442038403059e0c4c18b84bd114201442038403062604ec0ee9299004247ac0e641c9880e100c01081c88757050402843258fe21f844fe42e5ab7e53d49d44275807643441004051a93a09d408f811d05ca0604419802100a24a3c12a42e5826e09d216fc83304a909d6ad6805106720144947802123e619c499090cf059e09d4172818684eb0144947802123e619c4990825505be0b3c8f681dd054a02645428043101e114c994827485bf47b42e742759462292c5328a5d11da00a45e141c996062b545568b0b1612244c1fa843e80a3519422981c90262014413a41c9859e0b7c38e911903910b7e0e483ab03ba114c16f82cf22d2446491082e905ce56e417184b30e1a1b4481f83251b090ef657b890f15fa0afe0eb868f057e48ccaee41c98392114c21791ed059e0f8a1d5c3ab039247b401083bc87c70084578890715d227440eb86012b621cec91b43bd95de2bc457389072a4e28fa1d5c2cf07561c7488c43ab83ba114c16f82cf22d20f8c88c41c988a60b3c0ee81c9075657248b482df15460ef41f1c2e705c612cc38688ae877b446455143ab88a60ef402883aa877b0b3c38e81c923da358c2e783e320d50eae0ee80210026) (ReplayFast.packedGroup 6 0x18dc425864d049e05fc374801f14d2033c5bd94670545033e28f825306b6005c00e874b00ca0c0a00fc8650c9a147c00f85ad0bc60e9c0de90b31ea9007e12980130a3e154c31b864d10ca05fc127884b137626d406783a7037a06d48598a37127a007c1f2417f9096142c8b683c71a9a10a44dd41399eb6069caec40ed826e04f43fb40ad8b4e0a1201ac8710551006e09c8c87006a03b4639801b015a010c081c331247100d65bc803519522fdc65c832d02fe2f440818ca307ae0f1c62282691f3905fe01a81411951040eaba87e681db32a401accb9006a03b401e847508e20ca49fd81e681db31cc00d80ad08ea11c4273804303460c6c1fd87790e964d2484490c906be32fcabd8c8c806b2f440d6801b05aa00d40d8817f01da0794639801b00ea01dc056934b284601fc8d68cb1197e309c5fb959b045621dc4d340ed803606d40d980210fc900d60d682d507de006c0108013006a03b40b981271d4903b60d68c73015a01fc18d80ec806b006c056807100ee01cc33a909724ce0b749a5810318ee00d461d42dd88e611d42388427092a2d2a16ac139190d06b665c8b790652134c23a847100664fec16d413996f204e463982f90ea61af41909392827304e40d1c0ad09ce4eb400d41398036010c05684e7063632e417b9349215642243a68cbf06be068c6464035a16a0b5200dc01b006a04e465c4035806a32fc5d4801b06e22fdc117952e82730cb45bc4035806a4cbc056403580360b4c056847308ea0dfc01a8cbf18b6192409c8bf71946200c39f87690766166c95c41398b52457201ac01b05a632c41bf8ba9015a11cc23882c30e8a1e24178844480372ea4056801b063631cc03f813917a22fdc0d68cb1264a0dd401a8cbe835b05ac1af847308e20c7c2238c8d0f1a0ddc37b93b3197d04e60568c7309ce551400d4035991a0eac5fb401b835a2ea40568c7317a200d400d8cb102d604e4adc8ba9196205ac09c80ad08ee11cc23a82dd05f625f44bd84012b950bee5d48cb102d602b4239847518f24ff44b8898d191a0dccae58cbf27ba4c5c09f42dd82d602b4273847708ea11c44ba897f1052263c1b48373191a32fc28f8bd9254504e605684e708ee11cc23a847102720b8416e897f105226444c7834d05964a8216ec47708ea25e463c8980827311dc239847112c625a4a1289668037006c1af83750702323465f83450eba1bdc1dd401b815a139c5e890ab06c656e400c801b19520ed465185a908f642bc9d18c8d0fae04e4ae6885e827302b423b847108da2c04323836b197d00d60b38ba917a200d4056847705fe32a45bc836f19620d2c9ee8bf7190e32e409c87530e9e0bec37b87892902024416e434b86be0b743c2878d21921bdc1a58cbf07774ecc5fb436f815a0d8cac7837508ae1184198885f08ba11dc239847508e22c9ca668b4a86c702b45bc84e727ba2fdc65c8c8705ee1d4c37b956322b60c069628a8a85ff2f445d480ad08e611c417f8cb1076a328c23d932d10be323465f94d708c247b41b58b1285ff0fbc217880e835b2ea405682ff18e646b403f835f06622de465c8ca9060232c45fb80ed02ce0b743c2878d21921bdc1a581ad197d03b623a847101da56343b54301815a46b41af804509ce50841778cbf191a55ec3ae86f7035a2fda17fcc87015a11cc2388c73235a0d7c65c82f70e9e1d343b787890eb20d146468375196203b40b3844905e3186c2e740ed808a11cc23a89d7214e04846518c4501da53ca16ec47308e2111a09cc2f702722e1216ac5a301ee0eea0f3c32909a60b6a0d1c7592af504e623b84752acd040e03b8075081d02b609c82d51752068c65f8cc505ba31cc0568ca32b061dcc37b8383008611cc2088bf70a7e32e45e8818b214e2de49bd8c44815b04e416a8ba905ba31cc1c1804308ee11cc23a847108f61d2c17484bb015a2c7c59b8b2f077e1942056c2dd18e604e416a8ba90706010c65c82e9198a11dc23a80ad163610045918ca8815b436c1c1804305d231e4178917f015a106c08181e70cf90b7609c8cc5034632fc26b82d5175211cc5fb803f0602328c17f82dd0e7e43241e18c8d06fa0f1217fc30119460d7c1b18c8d082e29bc9aa8c27098608ac8c38bd10f1e1bd43a3836f05fe0d8c646935509860d7c9e7436f86c632341af841722761e9c3578ca928e62de2180c03f08e6560cabe942706be14fc646935b17a10bfe0c78c5a827333140d18cbf196204e4639836d2afe1e243a283f4827332c40d18cbf198a188c16a8ba908ee11d4021813917a20dbc1748bf704de32e41808ca906622de46439585009a0bfa1b7c35f06f20dba09cccb1034632fc66281391952188c1808cb886df5654646430196f217bc23a8471065e0fe43be877b0f5a1f3484c413985aa2ea462d818902710b560d18cc5197e0b54658830117ed0d960b58d3504de2112180c36519460c043c4878b0f721f449d8835918b6309c4038c4485ab33140d18cbf17ee0dbc16a8c7286df0d94651847b06de323216ac36519460b54654808508e611d423882d30866105cad28b2c85ab0f8c639837105aa32e21f1c365194611ec6468bf706df11dc627875d0dee1b141b58365194600dc1178d3526a20dbc5e8436586ca31cc2188c8d08a632c41f18ca92b061dac3bd837508ea11c4171831b07f5))) (q (q (ReplayFast.packedGroup 6 0x18a165d431195e2b7a0adc15b02820cda0adc02100ca0f4c02284e51332004c198815b05960c1c18280830822165c351441180ca020c02284e50026104426185d50a421474a3d851b13b20fb460189208823157426585950c523b6a0adc15b239610442a7824f082f04dc09e820482b710442ca802100ca472c2cb8a370662020c1e9899902b6409c08e882d0d96105c0d78c2b135a095a20bc9831f8e20dc24d84170b7a227a20bcb3b16811046010806509ca50c49e094ef23bd0f4e010886c811f023c048893a85ab25bc45f893a84cf232c481895e84cb0a145ec84088387008417941c18bae17fc2dd868905f252120c5cb39029657620c2c03f19f505ee01e803b295503a634a868f16b9039e9bc84aa816b07049d940b39af6466c8364029808642ac014409d84c2438c1324029828200a49a084b52242488401589ff01662244497883514962974529809d25e902ce4ff8029268212d489084b7269200ac910804307a6070c497912113ce00849e68411082e027652e8a4b1b8610dc8f68a64805700a4910802b080e1192015c0430056010c910802921564a5486d90d9096a0084a49818f031620d4507817b030a059c89084cd016a24bc20384630c3645d445a809d083225ac16a9054813b288c16a8e7c8053008404e8043005200ae0e1802a80530bcc04e89ff031e010c85590db292648d405a8459252a1b4c885865f00523fba04ec0b300860c249a09349096a12dc04e82f3015e47548f480710cf2197c133409d82b2039c074809d0a32519c65289bc8167010ca9980b10166540c8dd80e701d201cc5418c090b62146220cd42f083a3eba20bd04f2c320b52208c2652651103e1938e8487a71c8c0c1886880df07bc0374309866247c414fc309053e418419882e286130cc41eb85b4853f103c19882e305ce12cc1748015062e0f5c77793dd0662488417183d3072a0b9c25982e9002a0c5c1eb906307ba52ec00b871d1b32384c208904b2b260e6c14f89fb082d0a7e7098309053e417220bc63913ed10461178c4f0eba1bdc48c8d351d15103e19882e305ce12cc1748015062e0f5c7f34377881644821b2c0810c2638aa14fce7f1dde0a7c8314309a0ba0dcc70942a984561f6a14fc22f06c9058631c846c8107468419b83392b62058412a80830972489c938408382c204fc12a801306ee0c2438b8493092a51949a4866f0cda1a7c0d881b50ac250c49e082a90f42020c170919d053e04244ac43778b9a1a7c32384928613058411b838129390586acc83392b860e0494441118ac20444326823682b716542cb80650a9e0e141bb838105c21394009841123aa0aac42484cb081e23d48e0867709fa0cc41848c0902c244dc0ad86ff0e7a0962208c5950b2e01942a784e50026105c1558410882f27d43148be4882301941c2837707023fac8fc8fe11fce10344f4440f80ca0e046e641af835e27aa179c04305e500d6308803487f700c46bf43f98c463faa1facf61215220021dec3bd1abe0c9417482e718da106c00c84b729b90fc668888c687cb1c649e543e389b608bc29842fb8e260bea1e5c14110110efe05889050556339c6fb8df30b0e173c6fd88191bda36c41df871d1cc100e601c8033007e33821e2c6310c7a117a1e1c4d1152d0efe2f7803b04de12ac9b686f3094e1ef46a840df81be3b021ddd1390e1d0ed634a930a86530ed419583291b250ed6814832f1acd0ece26d84ab0c463d921cbcad7161e0fc41fb8b108727188c2f8437f806254fa136cf3304d90d2e1c786e91d4d09ee01d827a867f36043118d7e84f712ac37a86d70dda1da413783b904f610ec86a421f867e0f2a080c34b0ce6008c10f810083eb0e4c0fa8d9106710dbe7388e7506e636820fac3930c9618fc32485ab03ea4ce413284c50542008c1d985d10b1e139c010837f06160e5c1b789de876716ac2e893390b560994011828b0c9613141c9863f0c9212d427383b300420dfa1d9c493185231fc4f191b306520e443f78ad4872f500c6dc43938c9200841c985ab1a9a0dfc32582650046443c6c8839715324ce41458ea713bd0eae1ee883c872f0eac325863f0c6612641cb81b5091218fc17b841907ba0e9a1d5d3390516192c1f78d9106fe1fc47bd43978aee56ec37043939b220dfc325839286ff06542d58f6104c90d8e1998a87067106562d581950542098a10fc243043d099e9b99320832b16ac1b1826702a650cc0ee8957032a11849e6436fa3660e421b4d1191466331a1b1d265258a12d40ee91a319b5024e84f83a880ab18bc31d836308be0a1427194950c92024c8f6802103ba1c6c02a834d048e0e1405080a91aca16ac3fb8065151642740d6c3ef1efe337202ac62f0c760d8c22f82850e36160c324802103ba52dc32384e3292a1afc04991ed03324254847901b261e06b41b4807f2b66015419891f918563fa21b4c1dd032e055444443638b4a138c2e84361a692507c0cc435b84a6004c2b9434d84720e5c707434b848a53e21a2c1370cb5006e00d87a48643006c58a431f80361efa181c01b219903c600d80f085ff006c35942fb803619aa17cc01b0f450bde31f863308bd0b762068aaa844b07743d7822485ab26a44d041e780964df20d6c11f06c1068e07e835282ff062443c40cf8dba245a00fc5950aa6094c009851f10ca) (ReplayFast.packedGroup 6 0x3dfa09bc141060a0a4c2ab85532222050409e802100c604dc45b80210aae241434e85870596193400f838a859700e46738db11bee37b46e384e11e190a4e0a0813d0042018c09b88b70b0e0b2ca1082ab077e00e42a7824f0b2e165420b86ff08423fc495a82932aae3c3419e43e3905a132440443a3a6be23021cfc127073e0c621b4c05101610d86031918c846711041194345849e045a188c56d0d2e1d92187c99d14c626aca53899e85d3018cae3420ba0ee082c1178ae085ab0c4418984bf2b01025e07e80630241023e16a808f012d0b4677b8db71d563bcc77c94750e024ec2075c0eb13da0a7607589f10a72277a14dc063250d08ee920878123c5089e03a83ce844b008409e8137116d080e63a8f7e832f0084057418180520cca0bbc06310ad05d60288abe82ab018c407411f80c60e8a076cce919e610e46c740d79fb23c840f48d4e808f018c0ee81930c9a45149999325085e14b40288021008e1c6c8fd8529093608e480c8989029238747488f44808f018c0ee8193085e01442ca8597008e13041f78dda808f018c0ee8193264a011c32682a500a200840098b7b08c60dec39683ef1335027605b81a721ca092a03dc1dd26020542032c47f1511018e08e811f00a200840a0813700c6035c2179331030220cc0aa809d00f64cbc85d8065084200e407682932aae356412a833d02e7161c78640ed985239ac20a407b80c604740aa80d726620504028807b1bf20ce40764155823a047c09b80d7030220cc0ee87af047605d2076cc2906d101ee08e811f026e035c0c08833004209540098f4d2662018c0a0805100f61c74ad38457096a2f3444b822508323fa203dc11d023e04dc06b81811066008412a801302ee4cc4031814103ba059c32f833702ea049c6fc8ea500f603b48d884610b9e528c7f840ed89ce3eb426e40d781ae018c09b811d023e01440ee80210c5a45cc847819702aa05640b9824f04060ba42e780ed1bf2088c1129041157212d48d88a50840742b42b08579049505ce0ee80630042035c09b862d032e05640aa814102e60d847cc838a82e7018c0ee802101ae04dc3168227032e0564028871b1bf203b432a86090406277a076c5cf0535035e07680d70aae0b2a06bc0ed00c6014432f824f0caa173c0ba80d702e605646fc829ba94606bc7fe40d780c603b432f8655049e05d408e809d0b9e2f340a0811f00a20774010801308de065c7a680d70142049c1688337098a0a748a28ff882eb018c09b8141023a047c0ee82250d0a130c0ab8ff7053503b638d8175026e047408f81dd0042004c419834508de03b423f801d02b20e3c3e3945f282e4c82174c063026e047408f8657061e1c6c9458225100105d60318137023a047c01082cb0ab2154402a871b24260894419932080c7047408f81dd0042004c0c6818902ea018c41982e9024e3a9403d83e3071e0b2c2ab871a87c705040c681890042004c08e811f00c605d40ee82e9024e3a9403d838b026e185441991ad283e1d2c25b8ff707c6095432f947a87c7031438d438b871627f488c833915a90ba60c6811d023e018c41983e305960ba403d802100263d3422944c5866e40cc5e38b9488a71c6c374865f17f251ec26184c506b90f8e010801300c60ba403d8ea5023a047c7a6883302ea06340a081dd0e360f8c2ab8d8c87c71914062945b27462262174c11d023e018c4198175031206340a0805107c60a8419b91b710160ba46b189fd14110f8e08f8189031a05040b385cf05960cdc40582e908a60f8a26ed4a307c741dc82a8ef907c6387215ac69d056913660798bd482671a04256813280570e0c01543e386d60f8a1f4c37107d10ade26d82b689a700cc43e44bb8cee12ea1e0c5e10781122600b848881d31a64074437f807e0dfa266c4e70bf5132e0d8885080fb06f403e41e9809607a202ec05d0ac113062858fe2880310044f043218b160c8225dc66f0b5d048e2ac812287b30f642f54063827a018a03ec1b100f912e605f8b20815b1694056449f80aa191224dca2b11d2470c52240979ea223aa047c2d5011e025c4694279998254b2119c23323c2069c13c8792892b4e542e1419f8332067a207c40f1cf1124e03a950e891f339c68a822f1ab512260118075100111de527824f0b0e218c51a8091140602f41da8a6288eb3fbc9428ec888e7137c26d907688e347dca6b8a6c88db50840ad445d8bd20c0a229cd63228900e601c8bc91a2e00b46d944498c9e0aaa223c4e70b560d6a222caf115462594a6d8ae8886f008460b443383821e72218c40b26a50b66196803309b21bf485287470f520b6429e8e26884f271c12988d6883b02a4023441b8aae1d2a030c061095510666fc881e882316ac0fa85d287870cbc1e143d3865e229a183c32f0ff50b7e6ba85e90bda144c288830285af079c43a42cb8282056c18282cb02b60aac5c782de85970b2c2cb85950282527409e815b171e44641838063054a15f44f78b7b05ad0c1e0a0815b171e446416fc6cb228a35747ee8ed3075e3caa165c141293a056c2b08caf0b9a0d7c16f8305059613942ea95231dfd0b2e2ae851f286232bc010801305962924523899f11d229148fc81d9010a01043e287ed1e1228f2165d4310b9a4f04657910b115a06f41654305971e446216fc13d00420aac08f811d05be)) (q (ReplayFast.packedGroup 6 0x9540af82050472013c02d80591bae3aac7ba8f0f00be09bc02581131ee1016e17586e70292016c1378e6d291e390202dcea1291e3b5202cc04f0092008402e815b04aa057c10291fb047214b402c8ea11dea36dc0258545005a1bf435d805a80b309bc02c8f57045238540a08da280b3095411c80590452372470c82970a8901664f6852911c2235c46e832f2be5013e024802100ba056c12a815f040a47ec2968d1b04de341c0d6943d131235ec4f68f5711c2235c46e84832a610126010815b04aa057c10291fb04720164149826f050a349c6838d2f035a03f4677842303c201240278d6b062a213c37d42939e8a41d46c08f79009615140f086fd1c3a1d1c149420585160814856802306a50a4e175892320320d7ca1c428580b2057c010825502b614b413782851e8239040d680fd1b920d4c10291fb1e1e08a4294832f02823cf2142c05902be008412a823902b6012c1498545050a0a5e85287a904c50a4e11c8149035a03f470c835303c208147ba42858042095411c85450dfa1d1c025805904de1f9c1429011171e3a02142c1130282351c1758e6c8227008412a823902b607840a08112840b091443294088227392c4c5820480b3008402e82550472056c77c8ea11dea346c2a286fd214a1b5c3d482631de2051c68d94cb00b226bc27282eb027e1c5cad38db7074a3bcc719816b022603d4777826587ae0b52131c5ef060d057e01082550472056c99481ad287a2e3c10e8859007236bc131828504d6057c13242859e8a41d474888c484cb3ed478c8fb303ce2a32131d4cb1df23a8416b8ef283e307ac0f88eba843b38745138db682b7056c17584e500ba14b410e91f919d60e041318fe9028220d40cc95ef14c633744a9911b1289098e1f781552b4e20d4af78a63128e0fdc4a842259de2346c7198ef91dea0f4c75041a3a02a3cb42a28d6082b70174010815b0a5a068c04281ad106a3dfc44a41ad80c608920d1c05d0042056c2108255007206b42b0826323f23dfc122854b034227f428486ad2ab2548c0d1883484c727b41318f7f139e26fc1e488d884c7236c4e689c101c627720d6c42106be06b210ec30f106a05046148fe8835b00e47bf81a19aa63c8c7d28fd282b7008412a91fb074a01740ad81a1144a0d7c0d691191dfd068601091fb02b6068403e82058afa1a1a0d0d119147d056e2be952300fa11bc41a408393161a1a02ec02100ba489c2e6805d034213949139431278232bc041805106362b7c8fd8e03055622ea041c08303420174913838102b61394a779431070a14b410e8297284a081210ec89b2641056e272815b2b4d068602e9227118201741af805105563dfc8a28fdd10ce35746668f2a80bb0874271856104c6440401091ed0d3e12dc0f292252b5a100c02e81a10796205c3bb42638ac2193493f421d804215848f6826304ca230410e4265a3e2020e203808284c7158435a90450d3e19348b58499036a2b7a10ec0b11efe24146f842058a9211120e4d06d016607220ead4891e7d07269d290348377066444e41819182507c2ab815a82e318942e8415789ca46aa09cc181066d043e01081571612277c0b8896f0376244c0df8aad160e075434b8139114622948e88f5b23de1ce40d380b90176001c35486df02da043c52541bb83761a7c09c916315a906ee0b881570ac22c2414e8021016206fc70d417180a22ab458394ad07de3184098c13105d1055e0ab8aad02722b549478063160e2d2463094ac82af094c489896f037e074455682b90e721b34a4183448273055c5848171155a1a6401089131616140c028896f13be04e4094842f161a0724acb417182ae2c245838021122607640a78b0a82af2ab45858157294e2c1a0abcaad16161a540288aad04a6244c0df9207068904de19f8d7a815b38cc73c8e850fa6341a032cd531fda0cbc7f4404780ca09941028051026e165c2ca8157037610240ab82650b2a08140ee828505fa093c371859700ca02b40b38137004208748f8867b0526357c131882d02e24f340234285826e081413280650b2e16540ab81bb015a01440ee816700420c2425d8285081208749c7829304c620b414793cd234d06ee0ee91f305d25724ad583a70e1a0e743c184b317fe1ab42b1918882af16542cb80ad040a01440ee813702ae130417495c92652518c41d903319b9055e10282650b2a165c1278065015a07740b38137004204ec343950d288221a4416819115521934992829280cb0994056820500a2077409b81bb037a45a40ab81590fc201941f795ab049e4ca44cd876114c60c3ca53847684cb04dc10281dd0aae0b2c05681670042004c1498265070e01946b2818684cb07742ab82cb083a15542a780510042004c152828f051a0a2c1828d6504ca0ba2182c5550a9e01440ee80210026064c1bd82650e590b2e17583810f810a4e1f584210526057ca65932909b10a4e8a28fb9147e03cc21093c51ca502b61028055015a4ae2102c2050aa60a4c0cd862f05090a4e102855723e204dc1499157004202c488994cb04de023ca694293840a155c8f8802101621a742c389050596007ca1d89fd15a908162cb82050b2a1bfa102c1370b0e0aac1028a0f1fda3fc46a98f2309a23c32102c1370556093c7bf82eb0526153c1c08305028604ec102819e860b20d48214293a3e2) (q (ReplayFast.packedGroup 6 0x62414082a280bb01747e990191daa08ac08d8e6d00d23b54115852d27661bd4361915b0239048e19781e8823b3b5401b808520261fc486f411ba02a3b546b08f2d076e07a202ec281023639b402e92ad1f1d017608d8e6d1daa00dc14085170456136c13582830b4208043ea8fd30de21edc9d89013031a3b5426d82010de61ef46378141054e404430d89db00ba17042b7869108b9046e76a84db0456145c01b806902361e3c37887b72762404c37690c9010a14b408e8f8f1d72042480491230861047676a878f0dda09bc41882071e59046e76a87df201d044e00081119a3608bc6bf40c7818e30c40a789c5239e09f406340e186620992039c40b068501260248e8480e30c9c55740359c1240e41b5902e804b009403a807300e200d2066c60b06a102be02180ae813f1774041c5f927ae4f4202fc1d703b6238202ec4db1865016e0bd8e2e80ab340c1348d3c808f44bc10f4039a71a3d543434019958200e4023861b0032261c010892713da02340e8960f0a1a1ce436680550886043ca1284b901c1015601c8021124e27b4b0787390032261c0469126808f00644c389ed0042249c1198b3e80732d1c01c8b3f13da00644c38b450042249c04681d1158209542c293d116721ce436692f1164246548ec810e807327b45a28ac10d2a49fc00c89870042249c2178451031500660288b3f15820064a56401f8d1a10f4245401980c60fbcae48b4507e62cc2000c0010032230402340198002016c00c846d003e00e4272824f0b2a165c29680550a424b2c110908702ae008c961928f07c60fb47e2405580321b2c0008253007255b400f8ff123f2528a00cc01f0002094c01c956d0a9a020c00b954b23f2000404180190aae507c2cb8595003e0f8c4d2401f80b600e427280010b2a165c129801318fa017402a805f0aae15343498637003e19340418019127a109494786c9289e095a02ac0010072093c02a92cb002e0aac041c4e50836000202ac00104a600e4ab6805d1b3231f402d831b0b0e227c02f8557037e368c6e48db700aa386202fc0390555017602d8001287a060202dc0470001015613784e880933bd483a905f04f641b201cc001008e139400085950b2e094c009803923da155c2a6849f0d2646c41d180170032552c49e9265213619cc04f4039807200041c08bff09ca165c2ca86eb271e2664024833708021792024c03900020e045ff84e504a6004c30385970b2a1bac4cc833103560e8c682801907c224f201cc00104a621b4236819928c2226c26340018002230401084e5009241142af80550e2e095406695f710e600e4a0f889a8073008400088c109ca0124822855f00aa0954afb81bd007249c4432961706a600641d1405580920004460802100b621b402a405ba35a08da02ac021000223042728049208a47e408881ba809300e400088c109ca0e041c2804900aa0a64af7894b060220d202ac0011182016c2be806300a9016e024800111820e1401091f904aa08e47648d531e463fb401880598096053202ac13d1539012600088c105c200e401084e50c9218dc12a8049004e015402c867f069a025c2db40598072190c00088c105c2092c40089ef037a0474b0b405580b60126010803904aa1924009805d009208141229329024646a2024c0011182008409f8255074a00e431b86430c920e141c084e50636004c02e852d0092205c44d8123156e0cdc46783ef15622b2c898808d1a8d012611c8adf0496166c2b380491312015444f8abd1d563a8477a8eed03de012c2788e9909a20b1c45440559c66390472590f51b4501264f6811b138500e600088c1004213942b0943129de17342368381070a067c12a824b11360aaa013c06313ad006e79e90670a8a35e2000c01b00024c9403f82eb09c600842e686490c7609540dd91f9048a05c200dc01b0002302c7bf401b8002008400d8937004e0d7c2e681ad0c92283c0d040278ac20154058401b8072008400085cd00aa19246f888fb126e0682000c15b0042095411c8049009e00047508ef51a36151437e86d70e8e006c719802729961fe476a402785d61c5c41180048037000402e802104aa08e4024804f1d423bd468d8545214a1ea41318cdd171e532a000c02104aa08e4024804f02b6137c00d80011a0e06b4a1e8cef1af600dc0ff86f50e8e21d45c78d608003008400d8d7d1a4e095411c8049009e12ac37686f5214a1b5c0008e988037008412a82390092013c26f815b006207fc37686f5214a1d1c02c8f41009634dc1049037094e13d4279805f1d0a006c83687170c9a068c667856080373d040258cb509be00c40ff86f30f7a1bd435d805d04f6171c2e2905f0c361a2430f80270d46006c45983ef10f6139488c405f8042095411c80591e82012c0ad81ad1c3207847ba805b931615f423740598092008412a8239009e137c01881ff0dea1d1c37690a502b6151402d8f1900b215f402f8e41287a3cfc5c781ad03462a346e4405f9c22020c79e40598092008412a8239009e137c01881ff0dda429402e802104aa08e42a2805880b7012402e802104aa08e402784df006207fc37690a50a8a056c1028059a3f63c3c02c8229061d01662a2852d1b922254175832d0345013e7a28ef920ea2f046c040498042095411c815b02be081402482931df10126024802102b6) (ReplayFast.packedGroup 6 0x3a8210cd52f1d55085e834822f1de103960008217043a039416994d319de36dc2708ea70dd2448c10c8c88843b039416994d319de36dc27085f71b91085e11c80e51b6e13841698cef0002386c70c94d31b9217dc16c854481cb039470a82171c3a08742f78e18843b000470d821d1b46085c70e8db709561bd436b8d4701ca38549a280f31bc600140b3800f0de61ef43bf86ed219227cc7098dff0942186c3118e1708f638341e38109079a102c1fe94ed090223da10bcdb71be237fc273821d1b46104410b421d804e37c2072c1411bfe368c07284e71b6e4b1410bcde304d203cc10b421980963722072cdb71bfe386410e80e5023a351a072ce191c3a039410c8dfe843b38740728dff043a086610c8da300ca0cc467780711c11039618d80651b4612ac83e86f50dae09bc9dd8e1304420f5c0724221878e431c6f142199c3a13542808cee842f4c8c26a8e18829f298c6c3814f04fa382c51a421380c653420e8c1d103ae256a104c55b1ad60c8c6be42078636514c032840f1a0d018674190711de6417426f8060840b378474242018dd23dd20f9c35f065e07cc184803503ff11ec19241f386be381c23d82e320b507be1ba905283db3a1c830827b20dd0786051832d1b7d076e10c83ce806700cc16d41cd95662b4a0e0cf051b760dc476c41bb89660b9a0d5c8c707e22b420d1c8331e2207320c6c02700ca0004764818d004204920c6c31b1aa63fbc7f684cf0bee3c8a0bdc4cf0d5617c205ac0b5004e00047f782f102af0fe47f840b5804e002c05a94211fdd02d6005802700ca05047f69421008a04342678d5302ae05ec2dc84e7235a0bbc1af8dbd1be23b247f093b30a62145403586ed0e5202d4864868b01ba1faca76417b9fd23fb46a98157284210bc18d8dbd18ae460c6f88ec91fe200b49d995170c3a188467186f50dde037427584ed0efe1eac17c849d0f2245541ff41578706204a026c51509de0b14267879d009a0b1486486a50562577ca7640658016009c0a08064824b000423a83611b79019603f804505da12dc6a98ec923063c8c7f68065006246042ea952281470444677404189a24c5497b4027801604940208f4102ae3d142f78ea100023d0c0138f3b0b3e349c01881ad1b924ecc11786f31a961ef478c846903023cfa020c04102ae000468584f103da009c0c685ef01463bbc77b82c90b3e068c3fd879f0f5a14543de8eed08d216fc779853502f5068e0518041065e346a051c041031a000405181ad1d4e06840898031065e098c41287b11f6e1bdc9d98de28227044c67741a181fa0a2c13040a3808206342f780010146009c0d68cef1aee35fc01b93b30b3e352c3798d430f7a06042348d7a831b00040208157008a3be40c6819f824636020c6c0ff12d606240c5c021215101060008157008206b46df4041a0e632d483a8ef500823ed4013905f035a167c70c93b30de61bc43de87b708d60604836846905be1fca0c0c04504a101068398ef509be09ac0fd86f30f7a0d6483680411c32058601086a6808341cc77a84df04d607ec37987bd06b241b465a8085006e11ac0bd905102c201020bdc375021d058626f826b03f61bb42d081ed058e145460e856b15c613d4310815f8c3a0c0a0adc4cf1ded055e1f7807f09ce01140108063027a004c19b8121153a008c07d85cf034a174435c863f073e1892092c00b024a05048338f3d1de241ac03f831b000241a40d68e151af208bc0f441258016050408e81f1004e00042dc90671e7a3ec4778905b20d220dc26884f10b420b240928d7926f621ac376831b0f3a0b8c28a83752099049682d82c90b4241943118273050e0ee482687cb006e1da43ce8e1504b6143c1bc8376823b011404b40d989b60802065c0f30b4212a435240699eea3de42f78f7080833bd478090728017000480b8ed5001637fc9d986ed214a01a4020871a8017002c7af8ed501963f4c5c68f8f04d206b473640cba02a3b546b095630dda429408e8fd302ae032c32593b68197002c7af8ed5202a3584ab186ed214a04742958fd302ae063c26184b5097a397480c80cb01b210dc73640d9a03235841558ed5202a0f0c80884c30c360d3c31c87fd156a403a065c18f00163d7c03a8e5d202a07cc76a94a51896540c06c80cb1cda37641e1900520220c6409283dd02c1055e0058f5f1daa40546b095630dda429408e852b00020e2409fc21f021d04760058f5f0082511a08dcc350e6a1f6463d4069800240540058f5f1daa161c1298bcd1ac2046c140824f0dd201a472e82b5288e3f4c1458c171f1e39b413495630dda1c5412f93b72031046e2c3800b1ebe410438880698002405c80485151daa37fc8918728808308e40d1400b8016000480b400b80163582008c2fb0481002e0058011035a37fa008ced50062010411584db22a1002e6b08e6d0082145c76a822b09b631bc80a94810dda1bd437886ef21861aec3db87ab042e084c0058011047229fc796823d09e24dd402e85870e3501762a181c10a090106034805d1bfe046c0208096823739b408d901900d201741408ed504560474869900e823b3b543c786f30f7a1bd436b826f0076136c13d90d510362fa44ce411b80d20a0499c406985023b547c78fd300d239b413480f31daa00ec11584db04021bd436b90eb054501a602e8dff1fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a602188428007151c3dd86f71bd652040018d731af60b746bb402b80d600f4016809b0b0e00ac03c8a0f0146002c034822b0d61028e03c8a0f00020314016809b02b6197c129858700860bcc051822b0a2e07f42f886ed0dde055c09b90c30f5652cc9d78e270a0e1274215835f09d602bc0148067025e55ac10a80cf1f9a1c9a051ce4b1ef23dcc7b5851506ce0eca03cc18d005a00fc04d82530b0e01a411585172a5e17c41af8e9d02ad01a67bc8f7306da188c437402b80d600f4016809b04a6161c01588151d660d7c1c1800b28fe1d043a187ab0f6e0adc034849c805701ac01e802d0002094c0158475144625ac353887f001500ae035802d04a600ac35394a518d2002a015c06b005a20d40158bdd001500ae04d802d141e20d406c86ef0f56161c0159183093901ae01e8253063601ac1798c7506360b4c0328a0f005a026c000815b0b0e01e405181f920aa41c46c0870506ce4eba051c26f09561bc43db80cb0c46039c05184ad045615041b38f6a81973dcc6bd82a9065e0d7c0149064814709bc1c984ad01cd01e6507802d013600042c38e89144639f47418515072501ae01680790136396c28b806a80f3444c13781ad22ad01ae016800b007e026c12985872226396c18682a918aa3dfc1af94a4807b00f40008bcd288e11e49db803d264e511c0008bcd08f2094c03a836100d601e425a86e9005a026c507925f0dea1d1c05180af0016455c889832d22524372051c35f0146002c8ab90dd2225028e18d93ac80f300f40008075264e2f34a238479096a143c374825306c201ac016809b0002056c1298587141e497c27486ed0dea1bbc79b8e411a4e1da43a387ab09ee141c00584a7015e0e0c1af8f3f076630647a293471e7501ae9db9133106900f6016809b01ca08bc11486e90079015e1049032807b00b4088831b0b0e00040ad809b01ca08bca1b86f10f6e29e4005865f1ae6015c17a902f007a3f8202bc939209900f6265822f0002094c2c3830906be0e3c39485470a1e186c3ee8078805b026c000815b0cbe094c2c3803d01ca093c68d802d1d92032c005802701460c6c4d7832f1de20c241af80db1dda0e3c0358515085e015c26580dd0f66150430d80792ad21f74a5e93b705164ca4848407982ca038403c83df085a1dc40be849108cd0376184835f21920d1c1ca80e115223a84777828b0096221475d40578136036c7768515007a039403582c71a36028c1978ef1000226bc065800b06120d7c76480271c6600b4127815b0b0e3a9c75590ed11be0e843d9805701ba05a486190c90e06045c8b28349068e03bc07993670e56445206dc03d014626bc065800b1a360cbc778830906be3b240138e3301ca00b4127809b0002056c2c383750dd2208c75383e51d55032e01e8d1b01ca00042c38f3901b5028e01e80e50002346c01680fe807b00f40d68e32807b346c08680cb01e2002c01e80a3000203fe0ad85871e1a3a82078c383269600a411240db89a63a82065c0a301b6002c01e800102b60b6c3a087ab0b0e032a06dcef301b6000427380f10b520d6c2e540f19de6026c12982f31dda0d9c28a80a30002056c2c38eef01e2150430d8ec901fe1ea406540ff881a43243b49353286a3aaca048eba81e31ecc3da87690f56222c60c40db8146026c000815b04a6161c77c80f100160bcc06d8eec81e33be4086803d0d0204cc28b883526522e3475540db8c4614541b385410f6a1eac065ce271d41028e04d800102b6197c1298587063626bc68d94cb065a0cbc17980651de23bb4719830918ea203428a835f1de63be431185410f661da42588eef07ae4eb425b8b508137000477b80ff046e002c26a80010b0e35fc01880cb063652e403283091d0e049407280a31bd63d0c37686f50dde13c402590a50d861eac95b85052a86037406d80f1013609a41378fb71b2241da04dc35f013605ac83784af03dd0496000823701960c6c0328e8701fe35fc26a81731e85032e00082371afe1354129824b1e86032c0928e86849700c426a80010b0e37ac37787ab1c4e3d0a092c027024903fe00090691afe000401884d50b0e03fc7a1423789aa000411b8241865a35fa11bc0011e8604440d68d7f01963a1a0b9c00101960c6ca5c832d001600ac406906f20ee09ec83080e107ae55a420440cb805e05ca051c0010b0e039412780a3005a08bc0538dbf02b603fc83480cb06960a7ca5c8f0c81ff0cbc78640cb800236fc0ad80a301ca093c6de80a7009613c475386e9045e414c16382d3004e3a1c01681eb22b603fc13784ab0dda1bd406586d727763edc887906084670c2479e42298b0e0444005817b016a08a4119417b81ca4ecc37787ab0de21edc01b817b08d6151a119c0e527661bbc3d584db0b0e3a147138e40845303949d986ef0f561bd426d8111001600dc2c3810d045208cc2838e27094a1ca41b9836b1e7e3cdc23d93191e7508ce6be886b1e8108a61378269022203949d986ef0f56136c00585870442389c7a28d911e3108861028d9120e908767ef8fed05ea354a088c2d3049e161c072811106e21ca415985150a2e43bc3748e5a822300048398d7f065a04440f48f428223093c000858701ca3a9c6df8111045e1ba47a1912d09a5026e04d827482b713540ad405d80ba1e72100c5150a2e080482840a7814e) (ReplayFast.packedGroup 6 0x89c075824708be149c09f40eb90e21604458831880f7160c0e580d5074a0f641b2406b806a0ce4001871b13fe063c0008043015e070c24486710cf2125c034810f01d601ac8374035a442000c000800b034600d43cb8d7f1dee0ebc7a14035846e27fc031803507de01ea01ac00313fe00040c78021022e08dc0d1801900c6283c38d8c31172614f410f80470a9612f4afb8e030069068e001800b13fe05e40c78063030600046af911922ae532c62a81a30042045c1d684bd008e043a0d1c9ff030605e425d823700061c6c09283e7031e1a8c11381cb0ebe1bec1eb84230a4e409c5208269018500d666b800b1d0e35fc6a090388043008401a400f8042003a034c02100d1004e00981a2815f0084057423780420da2119c021159508a6010854884430084249421d8042099a047c021011d086601083f4832b00840ca421580422b1a0e9c02103a5083e01089848413008453041bf804206fa100c0130d8d07fe010950e83e7008429441ef804212520e8c0212641072e01091fa8393008447341b380262a0a0d7c021210505ee0108f6082e70084461416b802635920b4c0130b250596010940c82af004c84e41378042083a099c021047d04be0108902824b00849e6411780421f1a088c021296503fe009856481eb008447640f1804223ca077c02111d1037601088f081b7008447140d980422352067c0211261032e01089068193008447f40c580422362060c021121502f6010890c816b008449540b180422402055c0211249028e01088c8813f0084468409b8042233203cc02111dd004e010801280db14f4087406b976a323a02fc53b007d017629c810e807f000c00c403d83b207440288aa6806f01441554035a58e0a840ca865680674a7c10c402d87ba24fa015c52f0865009e5d78d7e804b0cbc7f6400f801e019c87580aa803f3b0c6f4822f1f9500466d4822f1d2d000e00180010022007c8398cd71dea397432281ad004a002c0138149049e072c374888c804f01d49db954a804b000c00f8011000241cc77a8fed035a3a1466b8e5d0c8a136c12985870d4e0bcc249906d059e41440b38515076641d411084e7268e320c82f401f8022000c0008dbe8023093c000800320e63bd426d8cb50b0e009c6be8f410062012c9d386ed0de21edc00890510dd23dd428b82b7005600949158839084e265403681d9017a48fc95f801f0f220fa438182ff016a03bc742402b8002000c839825306e60db470c82f300150096012861b004f000c0008587049e41cc77a8d7d006208042f84025800600042c3824f20e63bd483684db1afa00c49d386f10f6e004482886e91eea145c15b85f106be000400190731dea35f47a093a70dea1aec1298341004e55a40124027938a017c4fc89b7019216f404f40258636000432f86a12b62100c2cc865d07790046000800320e6161c19d82cf21d9000e127802d013600042c3803d00060444753800b0022019405a831b02f5004601680030222000401e8ea70016026c2c3802506be004468382f51cf20c240158e808023000c072809b004a0dcc1af85870002056c01e8ea7005a0444a1b86f10f6e29e437787ab0dda430c0058037004e17c4019896128ea0abc30180351ae635ec23d8d77059203d438180c105c60c6c7138507093a13ac2768689002100d604d800301ca00b4088800102b600f475394370dda430c012803312c20abca3a802706be1bbc3d586f10f6e002c0f5858705ea00fc1978035061208cc7038ee109e208f423d805d0592416a01ac31b0006039404d837306be00b4088800102b600f475394370dde1eac0058587006a07fc0e4403f805a000c000803d1d4e08a404d403386be00b400181110016000401e8ea70136161c69782f51ece0c247b8802b865e08a2013c00301ca026c1b9802d022200040ad803d1d4e50dc37787ab0016161c25285170a0e34bc7b9831b05ea07ca012c02d00060394088800102b600f475394370dde1eac37887b70016026c2c3872921d2151c03584a51a5e186c28382f5065e3d9c7b8830906ea3dcc31185cf1ef1000e0158003001600b401293df0dea1d1c000815b0b0e026c01e803f004e145c17885f0804f002c6978e5b006500961298001013600b401e8003004a02c41af822b0016161c69784d31e1d00961158475001600fc0c7961906da200c7878d2f1cb6079a001c02b007a00b404d800102b6094c16982f32696139c0018475045658640138f6b1c9600940b380790146320c9a38f6e81470b4c0008475004e026c016822b1c96139c13492c51e9d01e604d83670a2a139c000815b0b0e186c322854106b613340514025800211d4012934b2c32026c12982f3005a08ac7b583670a2a0b4c0138e4b0cbe010c03484e702b6161c7b080790c3619142a0835b215e028e3d9859b19ee3dba03cc00126960fb4b0c402589ce4d2c00082530d4255ac94c923d0b3200a4a8781b30aea111c91380248007094c000865f00860bcc015934b00d2139c016858700061a84ab59299247a1664014880d0662543c0d98575088e489c012821c80d3004c54191e92819000e169802b2696094c1798043005a026c000815b0b0e000c30d80b5141e07f437887b700d101ae87682b71ed501a685581af06be43b48274003a696094c179802d0136161c03484cd0005)) (q (ReplayFast.packedGroup 6 0x27a020cef5005243143118379008602147648111008202d401f812d158a0e949868b24808300fc7768515058e135c43b8109265207c45d587f50f961e7427f8a62805700a41c183ef00564314779862313e2489c558402b80520de41af838300864d241f781eb08e601840208073289e32b48278e8320da07ec163851500761bb49ac8ae30b12038481a819d09de00aa070c0e1074a04b2039c62300e603a473e40738c4600ec05784ad15c5010623980851d0e32f4829906f20e600ec137878f007e1bb437a86f321921b5c3de80730d16187c00780e7095a15a402085e7063d039e42a803f068e4c344e14073807e32f425085c7050e1a442f384ad0b3a3edc18f81090ada01ca030c02907064d240f6802907064d24239837906be0744030862301ce03a628a894115c5039e73e827b209501860f5944f00c24174656904f1d0607ec34882c90b3e145401d86ed0ad61e7457184ff0bb2057a069c04303fe07740ab405f80be2bc2061d20101b901b6036803e810309fc2ef92a909e2395c37280f707a9011e11c812c80733b7400580392a5e077c68d4039801654bc6448d1a80472ee47a1400d81ce4a2c0d2837d06ea11541af80390c96191c006802301020f14061831707ba011c0748dbd1851030e31e863101ce1154945800d0046030c1be837506be00e4325864701a610240a8911901d1030e1ae801d0df502061cd940528b9008e096864b0c7a039c22a800d06ea11841be86310c8e0ce40408df9004502060408e590185008e94589a50046160c061c6250185008e1ae841f00460f44a0a8a8a801b039c1ba8d5f06fa11541af80390c96191c2178333001a0fbc0cc8df913aa463c4df400d8666357c0748c2902a2003451640e99baa331a073c63d0c9603a407389ff037d011e02381ce837f03a431e864b01ce04fe0df80e481d34a2c325938d224200e407484648007000c09f41d1800627b20e6c0030429072e00182088393000c0f941c7800607420ddc003039504560018114835f000c0d741b780061a8a0dac00312a506ce0018a70807318f4228845b03664a2c01c41b38df206d40018e2b03963c1c0e840198006043c00c8b25036e0f2405a41998492505a0c9c2211cd10646247832f1ba9061e6e282691b3506161558d5282ff19e49b781b307d9058e1b5816282fb173c11141758d12180421d86270fd21f8c3ec82f90b1217ca0b5c38301c9053e9818e550cce071a0a2c06303ba05140b5802c825f0234097412d80061c6a01ec1d70079045e000817e8217000412640e980c6255a073c00122490086000802081870eac22f40b389be2202057c26f01cd02960318200802707744478012806b001401a800300a2018cae4831b1076029201ac005063607740318035223245a4ae4805703761c3201ac0050636000c02880630e360ba4ae4816b02a2061c0aa915b04ee209c5be85830cba015a002c03501660014001813b00a2030c057800103ba018c14c8461071e0a8438d889b0426410436d811728be0742057c3ef000202bc00581e11009030e000835f015e3eac005832d223d02be18d95b9061203a201ac31b000a0004057803506be030a057c31b015e3dfa061c00502760c6c438803505420014059831b0006186c000806301521c6c08b8a0f01a2090c41980c30626245462f812c81870c6c6af8207297226bc0e1880d04de07e43828ae28167000c1f78051014902be63a880d0cad02965318d87029e2b3413e82bb0391001618d8003014a00142e780b300a21a8c09d83ef0002018c0618379015e1c6c11c83a50216298c0c2804f0c46374c6c3410b863620d499488711892034437d80e9840e042c13789ae8187018c0ee80a50326066418d85cf07de000c0288001051a4ca453181851b0e140c83690730c4641d2059c05100520c240858213135e081c059826f0185001603181670b9e0012067c00b18aa532c42e824120e500168899157299612ac13786f50dae0012052c0510636000c09d83ef014a033c074817d00021c6c1218ea713960c3a074c063019e06440ee91a71512173c217800300a220245318d1d0a063fb2067c31b031e080a052c3ef000610bc0678847231e12143ca87930fb21f3c0528acf15a618ac8b881cd0c02115c56440a5814a15ec53e40cf80a205d4074842f05761cd439987d90f9e033c5388b59200e2d5a067c7330f9e10bc13e80cf16b60afc315853916aa115c58b41c19fda0cb46a94105a2ce04120d1c969011a02f2049c0931f1904be0a58435090d01ee09788cb00f608720c2ca4914ea03c421f8a38811f27fc047413f94ca00644a58a5f242203d2047c08f01c904e61528e60815f010c057923920e102be16980651d0635ec0018ef320da12ac37690a503aa1c6a04fc16703fd02265a1809f038202241b8826906dd027e6f38da704d236ea03dc1d7013d01ae8f689fe80b706141bf805a808f0f7488c402d800227fc031818f07ce000c01a806b004204e408b802d0c6618fc3078b49063100b600189ff0002063c0358021022e00d409c91ed0e360f9c0bc806303064dbc24480af06720fbc016866d008e0c641eb807a808f12f425f804703de4ca456c406b93fe0144035407b88521904292813e80d701ac00186a3005b00a401a80030e360f9c4ff818f0306000409c807b005a) (ReplayFast.packedGroup 6 0x36447c5822f1bbd013e5778001006a000c0c282ab1fda3b24196832f00763984137804902fa0136764826f001e05ec14895211a7d01260008d590326375201dc001035a05040c840278002335c0138ea7065a0cbc005800f1cdd00860008ec91bda08bc7ed40138002278c0d58009825a08e42788008800728c4531803f0076008407a800300660124535840718f2004c52c40498076012401080f500060134027896f2a023734217844f057e253a027c04d021e490439c872f0006008420391631b9a19bc2278a5d08263af452d404d8092008407a8003243a01344a68c79129101361e480f4807700fc2ed8049004203d40eb82ad000656fc39c87310dbe00ec4a5921d021e00048b18dcd0ce210bc2278279224e29740ba8085047605bc190833b021a06bc31a838c80930144001402194c603d401f81d700060084024804f10a628f42b680bf00a2251c920921d237a58540e687390116021c366872f0ece43c48f3839922061adc864804d0876058a027c021007e03d40718a528093008407a803f000600cc57880e314b10086010803b800600cc5324021807e03d4010850302522692010c03f01ea000c0198051128e487451d94250076290a009c28905c9000e4d2803f00060fbc8984003802603d4034804914c6000c29e853700420004027806701be024c05d8dd503260182033c0851ba9013e12c8b95009e22ac096404f8042004c07a86971296294c05f8f5b1461004e001806d14c60084009806b07de013a009c04900ce118414d815300c60a640549189025a0004006811f08fa004a034c02114c60fdc035406780ce2992001c049212210bc0348003053605647e34069a2620124848842f00d20fbc08f80210002498407a825912964a8c04691c880d752b45184069a12210bc0248021000201a432b8a630b7201ac07781d9172a3b048b087950cce1f642fa406b94c6140c1fb94fb0b1901a6033802101e22bc4531850307ee3922033c0490a7600047f74049804228c434d82c10e721e6436680490546019c034894b1f3601e41d88a5480d30084518922b085e0b0439c876723aa0cec03480f5011a072a034c0a3036a46fc4a44067804228c4024922b085e0b0439c87990546019c8eb808e80cf0084518869b12963e6c52e4049804228c416087390f3201240108a31245610bc0a28154809f04c40dc404987de1232010c9ab036603740108a31025a075cadf952d0e6615b43838a571c72083411a81b301ba28c40eb802117e2012418d8001010a3bdc08980a702b64bfa010c1b30a7629cc29e8a4f0092037451895bf0e621c9402780c3045a1184010800d08e228a2027c1b314621a64096804f0a7a293c06e816b261602fc52b83a51c720c74072404f8092013c0d9853b14e614f45278001010a030c230800d0721013e06e81b31462013c2c5853d0a6e012418d8653261602ec030cc890015013e5188a63009206cc06e95bf2a761642024ca45036603745108a63146200d42ee86910a06075cadf895117e24fd404187350e721cc433285670ade135c38f86df0e4a280c4d58f5b018604a40d381a9013a05b432c946a807710ec8a282be8067489c03591ed027d00ae184802a803b24d4739401780c65712006c017001a012200bc0410376013c019845906aa0d5c25e84b5002e00741779508806701040dd804f227249940198077024a44ec0cb90d70075013e020810b08c200cc0e181bb010a060c0bc812d23da0ce419983ef024e03ac05b803f23ea08cc1da8093157d012601980410376012403b81c3024a0d8c1dd40498066070c02080010c360c6c1af8049001654bc77b8eab2172346a024c033015200040e18195008206ec23a86330c7e06240c18179025a0ce4199860f024e25dc0754033863601040dd80490066013c17084cd2516426c1ae801d0149013e8d691392b8900ce00081670fe23b7400580e51d4e00ca024c12d0472010418d804905a600049b7818d1136071a024c0010fe2002c1688ea72a5d01069058021208100ee0e1953b01524b1c820811723da000401d842f026e202423a841480770004016865680574b54096400f801e0504507402987f63bda007c02b1aa600ac0148141001e203418d804302064d246c88a8b0076497c37a86bb22063f7a01dc06720e500ae00780430222139c2e7812d0c7e05c4123868680530504719800f09ce3b242088ebb01e64d2477a815b1a3600a41bc8eed0086040c40685cf0c7e04640cd859b044e3a840378eaa801f0b4c0c6800f1d124d2483b8f451df200ec7f8812d1b0208e40259075029a013c0fc8b8d2651003e0d6802906f20e0c02193490056003cb0c8ef31d06062c03a812d0486059c7f580b3108204cc438905d00d203fc341400f805600a41bc838300864d240078a231cfa38cc743818b00ea04b412181eb1c823984420813310e201a407f86831cfe09cc2788048801f00ac014837906be010c9a4804108e609bc030800f269241cc01483791afe0384033c0712071003e01f803b04de12ac37a86d7001e1e2c37690c90456188c05785330b36019c0b3818b02f607147b5406797aa39dc225406189561bcc3de827b20c208ac3118fe71ede0a1c099812d048602647d7404180520de41af90c51dda188c28a80411dde12c4206876d0eb21e1c1a4844b00ce))) (q (q (ReplayFast.packedGroup 6 0x19601381d1051a017628181d10d0e272406d80d501c62792023c02703a20fbc4d889b301b210fc4dc402f833e3d12014ce8917fa55e47a5402184de00bc72382631d1d007671d8e4d0246007200cc03f00ba006200ecd3919fa27cc6984015825a08e400a8001003a009c18d8005004216ac84b952129220ba40bd80711055008600181f7000200840d68d531cc23fb4137802880430084415848f107e3a44032401d802a00742d580471fee0794041831b00f1020e2d5949105d2074c03b81d0808f00744c99339025a00543438243020a173a00ec00300023b7400a801d028206b495685d517920a0426185b303fa4b042378295008e01e635880d680ef30a4063401d803a1ac409a4057a04240ac6b481231e6100760e08134802b007407e83530baa4ab488784bf051604b471c8097002a05048b78319066a358c02089d0808f1bd43a386ed2186015c45c82c3008d007600e81f50b9d011e02b88b912c2346448d401d803a011c0428b8d0376446419c8074808f0074016835f010a2e340dd804700ea01e4002952e80eb00fc02080c5139e4c344df4047803a000c016835f0002452402d831b008207f437a87470292455c095800a803b011c19c80470636007400286b0808f011c02086b10039011e020801d00060004023832d0291011e88f8a1e803b011c18d800300ea016c00e8077010304b403ec2390ec501e618d800300ea001403b81e90039011e020804680ef3cc41378e3e808f000c00e805b00ea01dc13780471e6101de001801d00ea38fc02d80478096011c0a640759a0609bc6b4406f80de3982039cd3f1cc101be1348f1480d7001419c401394ee082c6dc89e30bde004a032c223091e2bac6ea885b105601862f7800880bf07d431f84e7009e24240cd81da809f06c40de8a9d22d1013623981fc8083009c0964025804a354a017d0771a1a09bc691400784d2350a002c407025a08e4000831b000a01040db800700c607742e78003054a04e47f688092986354c017876302022f4a020c4070081001609681430276001c23f80d5048603442038005036e000c0a0804d0002013c9948ea7051e003c3ab404f800211d2003c407000d013620385cf008300140034023847201c2002c023000a04b2011c04d021e008c0728091012a0102011c04d021e018c006812d04720c6c000800f141e44ac10f8023031e1d8c7f6404d800200342308389001e0e3a024c00d0599001e03d8049025a009c1f7803f009e001c02f8e39041a08c42028141009a2d040558abf165e000c730826f1251001e01f83ef025a009c11c840504660ea4a5680930f2a2b0c4438abb14f6037ca1481a9017602e405f87750e3e001c040405f81562afc9868b1e809f0fbc38587090f321cdc8e7900d01610126096802707de01240468407041e52b405840498092083c0968407004d01261f794ad12b90106042812d004e0c6c11c80011b7e044ca4680a680531d8c7954027800a009c0148060807701ac75f4029804e00046df8029004e0cbc0894027800a00a488c8029006a08840134005807600a4002804d004d00f602485ce807700a47bf803b0002003c6fc4029807a08e40008f4320e635fc0148762807b017c019803f0a7a01bc01e80850082097454f842f02a901060428001009e0e3c11480411d4d013e2308228807b01cc02f8033007e14f4037804f007a10bc230845500f6473c39c86df245601ec57a91c512d1013e5c980e5072e04c44ff403d80e6017c019806f009e00fc348800100ee039403a838905a60194065803d2b7e488c572922b01a6028406688fc80eb01dc03980cb00be00cc027803f0d2200f4adf92230e722b94366807480ef01cc02f80331c720e948ec804100ee02f40608585013501de01f805f0066010403d91cf0e721b34027869100ea2bd44b4814b11fa281203ac53d11263e3432980e50176070c441800a80e7017c019803f0a7a03240878aa700e638e41d291d900822a944ad8435235d01ce0198aa712da01e2037c04f007e00041f7807300ee032401e814f00de41ca039c07307de013c01f869100ea017c29e8033172601e4a568ae5017a02fc01e95bf076a488c23081a280f300cc01f800101922a845538311017e0cec0498085059a05ca037c06f154d01de027803f0b2252b48e895bf017a014404d40739c720fbc03b94ad00e501de1d28e3907de013c01f80c9007a01dc240814f00ea017c29e8041172611348ec812f154901de0398e3880eb08e400080291afe1d8c7a14073807600dc00183ef009e2a9c05e81d700e6017c15e8af080e7013c01f8691154e0aec398872500060134150804129ae2a0454992af15e900de01980368077090c11c8687028201f40018d6f00e600d401d407380e2003c02d8d531cc21d8c78a82691d3d01c6000848f1b321d8c41f8e9e80df00cc02f406d8002407c7008ed680d700047e1822f1bc90186000821701c9015e1948b18809f2bbc027812d006a000c01d82a30c1a009c12282430516274c10d804d08de019c31f862500ae018488c4069865a0cbc6f7406180c220f2033ccff1c6e0cbc41340618c7e139c0b4404d825a090c4e98686809300cc31f923909ce13340cd81a5002a05c49368583062900ee00180011aa63fb4764832d065e00ec0248e61009a09bc13480210446) (ReplayFast.packedGroup 5 0x1bd435d800300260d0451788612a5d005e8ad831b008200040674015802a005c0d6800f0006004c62e8c9d1aa6006c19780310101005e0048015025a003c0a280290b9d00560048001002a005c011803d1aaa123c019403d8012005400b802300fe0c6c0008031007a00cc096882b00fa20fa019c04500fe018c2e7926307a200cc1e08c2a807b00046ea8f2503d23fd2011c0030026317464e8d53065e006c0f480230259006e009806e802f006c00b403b99be09a467240378026343a013c0010006004c0138add04d200ea00bc015001245a48ad8017005f0aac096802980be0a8a013c00300263a340f48e42800f004c0038d06803b00cc1554015802a0072012c005008100760018141002634b200ac0090b9e00cc93185a5099a0bdc00a80050012133493185a50b9e00cc17b801506620c6c009813b028605040018721015a09a48d28d430006004c00e80251c8a09a478e402589aa09b200ecd990002000c009804b03d20d042fb8c930d6e128c381885a802b456c000803d2b7249b408a838e8013002400a81ad000211cc00180131cf6016c7288cff1d12394c526802d04d60d7c7d28e3c802b000c0008009002a050400e80218672010200ec0090006000400a81412232007435880010006004c1088056803b000423980030026014ca9785f703c6015a00ac0131cf6041c7448e53149a09ac1598d9c8013000c00a800f000211cc0098e7b035a33fc71b8e89104e019c13585ef001238f200ac003000211cc0098015003a05047f68d5309f239ac19781e900c2088a00ec015003704b40a08045002604f403182ab05462b6c0278908802b000c6768013802a364400d80150026058401b81ad025a070c00793490086000ca27814502ca05fc10c401b8006005408e88348027004c2d592630029004e00980150036047400080031cc205744178d531fda530c1378025045e07a4795401b8006050441a4013800200540968013008a03f40c081a1100219c40318448802704b411c804700360c6c6cc800108e6000c88780790026013437686f521861aec00e802904de36a474b94751c9d00766cc8001063611cc009804d0dda429400e802f0041006e6cc8001025a009c02686ed214a011c11c8003221e01e400d8149003a00ba010cf490a8a362a00ec6ef0f561bb485290c30002000c1378021003a51d43cd8cf8808f0fbc023800500bb101c55840478006052409680471b320004013804d0dda430c03c81bb051a0fbc11c806500ba26fc03a81c902362084a3a8f1280bb009c02e81d080cb04b401383ef00ca01c203cc28b07b501c60e889bf018a224c4ea80332569)) (q (ReplayFast.packedGroup 4 0x1ca003c009000606b40038009035a002c00180130409002e004812d047200b41af8015035a000c0058017002254ba00bc003002a00240d6812d0472002c0098a2f03d2004603580408017016c009831b065a010402c8a2e801300540048d531fda002c0a08bc9000235640088081107d004600581411ab200040f480d71b8e0acc794400b8006004c0398c9d0036008c196802503d1002600a80090022456c00b800b02820082005c00101da00441db952f0015005e00480150022456c0a0801f004200044d1801102820edc00b82710015007e00a800900220504010801500022f2476e81fd0dea1d1c3f380150015005e000830b002e2e84a97901c802f2f24000801700da50e43a481e70dee3d1c9d98dca802f54bc0f48f2e802300040018013002200dc00f8017056600ea00fc01300a900460008003002600a40138033007a011c021801f04d20042023c013030e08bc6e74043825a08e45e48762807b000c0198bc900023b7400981fd0dea1aec01e804b024621ec7ca8a9b04e100f65e481fd0dea1d1c0098a2f04e251c454a403380260cac1978f94804f000c0098e8d00d2009a014cbc900023b74001801322b6005c014800503fa1bd43a3803303d228bc0c3952f151a0222019c0131f2a268ca9740299792000476e804103fa) (q (ReplayFast.packedGroup 3 0x1ec001803f008201da001c00d0012003c00280030282002c009802d0022173c0ca8a8a80270c6c1af8038802305040168834801b002c00680490b9e0024002800729463be2006c0070012001418d80110012002c0028013000e00345d189de802700ac00380191ded00260058013028a0022009c0070016018c0bb815522b60892008ccd50071002e005800507de0172005c0090016004408e833880230ce40058045027a048407c80fb2c2e090c096400b8672001c005802f1d91002e003822480133b24003c0150012001c6a980030026002c0d68d6e8017000c00581ad0062000c040801a8017004c1968d590282) (ReplayFast.packedGroup 1 0x40028051006a000c00383ef028d001e02881dd00c60104980881f186100160038ec9003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30681 : (runProg 6 (evenMask 217) (s30681,get4 s30681 0) p30681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h42 h76 h84 h86 h88 h92 h104 h106 h116
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4006 u96 96),(R (R Z7731 u30 30) u116 116),(R u1 Z3 1)⟩,⟨Z889,(R (R (R Z5424 u42 42) u90 90) u106 106),Z889,Z889⟩,⟨Z2273,(R Z6228 u82 82),Z2273,Z2273⟩,⟨(R u63 Z3127 63),Z6996,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4522 u96 96),(R Z7846 u116 116),(R u65 Z239 65)⟩,⟨Z1447,(R Z5613 u91 91),Z1447,Z1447⟩,⟨Z2454,Z6564,Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4852 u42 42) u96 96) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1796,Z5792,Z1796,Z1796⟩,⟨Z2653,(R (R Z6737 u30 30) u68 68),Z2653,Z2653⟩,⟨Z3517,(R Z7286 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z710,(R (R Z5172 u42 42) u106 106),Z710,Z710⟩,⟨Z1967,(R Z6014 u68 68),Z1967,Z1967⟩,⟨(R u127 Z2850 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R Z7578 u30 30),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4154,Z7762,(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R (R Z5517 u90 90) u91 91),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2340,Z6312,Z2340,Z2340⟩,⟨Z3188,(R Z7028 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z282,Z4590,Z282,Z282⟩,⟨Z1536,(R Z5709 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2511 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4883 u42 42) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1822,(R (R Z5820 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2733 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,(R (R Z7343 u30 30) u83 83),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5331 u86 86) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2024 u104 104),(R Z6060 u30 30),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),Z6891,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3769,Z7601,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4290 u86 86),(R Z7788 u116 116),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R Z5545 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2364,Z6420,Z2364,Z2364⟩,⟨Z3217,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z317 15),Z4710,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5735 u42 42) u96 96) u106 106),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2533 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,(R Z7223 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z5086 u86 86) u124 124),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1886,(R (R (R Z5848 u42 42) u106 106) u124 124),Z1886,Z1886⟩,⟨Z2774,(R Z6810 u68 68),Z2774,Z2774⟩,⟨Z3633,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5364 u86 86) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2125,Z6118,Z2125,Z2125⟩,⟨Z2987,(R Z6916 u82 82),Z2987,Z2987⟩,⟨Z3828,(R Z7624 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4426 u91 91) u96 96),(R (R Z7821 u40 40) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5569 u42 42) u90 90) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2394,(R Z6516 u30 30),Z2394,Z2394⟩,⟨(R u63 Z3235 63),(R (R (R Z7121 u30 30) u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4795 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1751,Z5760,Z1751,Z1751⟩,⟨(R u49 Z2551 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z7257 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),Z5148,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1929,(R Z5958 u68 68),Z1929,Z1929⟩,⟨(R Z2803 u86 86),(R (R (R Z6841 u40 40) u68 68) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3682,Z7448,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z788 79),(R Z5386 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2229,Z6166,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6961,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3868,(R (R (R Z7705 u30 30) u40 40) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4018,(R (R Z7741 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z5464,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6252 u30 30) u83 83),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3152 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z251,(R Z4532 u96 96),Z251,Z251⟩,⟨(R Z1471 u30 30),(R (R (R Z5634 u42 42) u91 91) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2477,Z6588,Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4862,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1801,(R (R Z5799 u42 42) u106 106),Z1801,Z1801⟩,⟨(R Z2671 u20 20),(R Z6744 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3531,(R (R Z7291 u82 82) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z714,(R (R (R Z5176 u42 42) u106 106) u124 124),Z714,Z714⟩,⟨(R Z1971 u104 104),(R Z6026 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2860,(R Z6876 u68 68),Z2860,Z2860⟩,⟨Z3746,(R (R Z7585 u30 30) u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4174,(R Z7766 u116 116),(R u65 Z34 65)⟩,⟨Z1082,(R Z5528 u90 90),Z1082,Z1082⟩,⟨Z2344,(R (R Z6324 u40 40) u104 104),Z2344,Z2344⟩,⟨(R Z3201 u30 30),(R Z7034 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z291,(R (R Z4622 u42 42) u106 106),Z291,Z291⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5715 u96 96) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2516 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,(R Z7193 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4887 u42 42) u106 106) u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1832,Z5829,Z1832,Z1832⟩,⟨(R u113 Z2744 113),(R (R Z6782 u30 30) u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,(R (R Z7351 u30 30) u83 83),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5335 u86 86) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,(R (R Z6075 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6898 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3793,Z7607,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z88,(R Z4310 u86 86),Z7796,Z88⟩,⟨Z1171,(R Z5550 u90 90),Z1171,Z1171⟩,⟨Z2372,Z6428,Z2372,Z2372⟩,⟨Z3221,(R Z7071 u30 30),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z334 79),(R Z4754 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5745 u96 96) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6656,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,(R (R (R (R Z7241 u30 30) u40 40) u82 82) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z621 15),(R Z5107 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1896,(R (R (R Z5852 u42 42) u106 106) u124 124),Z1896,Z1896⟩,⟨Z2778,(R (R Z6815 u68 68) u116 116),Z2778,Z2778⟩,⟨Z3641,(R Z7391 u83 83),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2134 u106 106),Z6130,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2991 u42 42),(R (R (R Z6925 u40 40) u83 83) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3832,Z7628,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4470 u96 96),(R (R Z7825 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1296,(R Z5574 u90 90),Z1296,Z1296⟩,⟨Z2398,(R Z6532 u30 30),Z2398,Z2398⟩,⟨(R u63 Z3244 63),(R Z7126 u30 30),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4816 u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1760 u106 106),(R (R Z5769 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2594,(R Z6721 u68 68),Z2594,Z2594⟩,⟨Z3464,(R Z7263 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z676,Z5153,Z676,Z676⟩,⟨Z1933,(R Z5970 u68 68),Z1933,Z1933⟩,⟨(R u63 Z2808 63),(R Z6847 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3697,Z7459,Z3697,Z3697⟩⟩,⟨⟨Z811,(R (R (R Z5398 u42 42) u86 86) u106 106),Z811,Z811⟩,⟨Z2238,(R Z6184 u82 82),Z2238,Z2238⟩,⟨Z3074,(R Z6968 u116 116),Z3074,Z3074⟩,⟨Z3876,(R (R (R Z7713 u30 30) u40 40) u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4030,(R (R Z7749 u40 40) u104 104),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5481 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2304,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z7014,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z263,(R Z4550 u96 96),Z263,Z263⟩,⟨Z1481,Z5663,Z1481,Z1481⟩,⟨Z2493,Z6606,Z2493,Z2493⟩,⟨(R u63 Z3269 63),Z7166,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4867,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1812,(R Z5805 u124 124),Z1812,Z1812⟩,⟨(R u49 Z2701 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R Z7305 u83 83),Z3542,Z3542⟩⟩,⟨⟨Z718,Z5183,Z718,Z718⟩,⟨Z1975,(R Z6034 u82 82),Z1975,Z1975⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6880 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3758,Z7592,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4259 u86 86) u90 90),(R (R Z7776 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2350,Z6344,Z2350,Z2350⟩,⟨Z3209,(R Z7044 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4654 u42 42) u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5721 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7201 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4899 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1846,(R (R Z5840 u42 42) u106 106),Z1846,Z1846⟩,⟨Z2756,(R Z6787 u68 68),Z2756,Z2756⟩,⟨Z3614,(R Z7361 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5341 u86 86) u91 91) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2099,(R Z6090 u116 116),Z2099,Z2099⟩,⟨(R u113 Z2955 113),(R (R Z6906 u30 30) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3800,(R (R Z7613 u40 40) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4378 u90 90) u96 96),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R Z5558 u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2377,Z6448,Z2377,Z2377⟩,⟨Z3225,(R Z7096 u30 30),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z343 79),Z4764,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5751 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6666,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7246 u30 30) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),(R Z5111 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1906,(R Z5860 u124 124),Z1906,Z1906⟩,⟨Z2787,(R (R Z6831 u30 30) u68 68),Z2787,Z2787⟩,⟨Z3649,(R Z7420 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5375 u42 42) u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2205,(R (R Z6143 u40 40) u104 104),Z2205,Z2205⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6935 u30 30),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,⟨Z3848,(R Z7689 u30 30),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4494,(R (R Z7829 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5581 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6542 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7133,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4822 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1765,(R (R Z5773 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z6726 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z695 u30 30),Z5159,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1943,(R Z5992 u68 68),Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R Z6855 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R (R Z7469 u40 40) u104 104),Z3704,Z3704⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2247,(R Z6196 u82 82),Z2247,Z2247⟩,⟨Z3088,(R (R (R Z6985 u30 30) u40 40) u104 104),Z3088,Z3088⟩,⟨Z3883,(R (R (R Z7717 u30 30) u40 40) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4126 u86 86),(R (R Z7753 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z1063,(R (R Z5491 u42 42) u106 106),Z1063,Z1063⟩,⟨Z2327,(R Z6292 u83 83),Z2327,Z2327⟩,⟨Z3175,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z270,(R (R Z4562 u42 42) u106 106),Z270,Z270⟩,⟨Z1495,(R (R Z5680 u42 42) u106 106),Z1495,Z1495⟩,⟨(R Z2504 u104 104),(R Z6618 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),(R Z7171 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4875,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1817,Z5813,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3563,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z722,(R (R (R Z5327 u86 86) u90 90) u91 91),Z722,Z722⟩,⟨(R Z2002 u40 40),Z6044,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6884 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3762,Z7596,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4271 u86 86) u96 96),(R (R Z7780 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z5541 u90 90) u96 96),Z1129,Z1129⟩,⟨Z2357,Z6410,Z2357,Z2357⟩,⟨Z3213,(R Z7051 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4670 u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5726 u96 96),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2528 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z7219 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z595 76),(R Z5078 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5844 u42 42) u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2767,(R Z6792 u68 68),Z2767,Z2767⟩,⟨Z3618,(R Z7376 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5350 u86 86) u91 91) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2108 u42 42),Z6100,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2965,(R Z6912 u82 82),Z2965,Z2965⟩,⟨Z3814,(R (R Z7617 u40 40) u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z154,(R Z4398 u90 90),(R Z7815 u116 116),Z154⟩,⟨Z1236,(R Z5565 u90 90),Z1236,Z1236⟩,⟨Z2384,(R (R (R Z6506 u30 30) u40 40) u104 104),Z2384,Z2384⟩,⟨Z3229,Z7102,Z3229,Z3229⟩⟩,⟨⟨Z353,(R Z4789 u86 86),Z353,Z353⟩,⟨Z1735,Z5756,Z1735,Z1735⟩,⟨(R u49 Z2547 49),Z6694,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z7253 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z648 79),Z5128,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1920,Z5870,Z1920,Z1920⟩,⟨Z2796,(R (R (R Z6836 u30 30) u68 68) u116 116),Z2796,Z2796⟩,⟨Z3665,(R (R Z7441 u30 30) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5380 u86 86) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2218,Z6152,Z2218,Z2218⟩,⟨(R u63 Z3023 63),Z6941,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3860,(R (R Z7694 u30 30) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4514 u96 96),(R Z7834 u116 116),(R u65 Z232 65)⟩,⟨Z1361,(R (R Z5600 u91 91) u96 96),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6548,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4832 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1787,Z5785,Z1787,Z1787⟩,⟨(R u113 Z2632 113),(R Z6730 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z705,(R (R Z5165 u42 42) u106 106),Z705,Z705⟩,⟨Z1957,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1957,Z1957⟩,⟨(R u127 Z2841 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3725,(R (R Z7473 u40 40) u104 104),Z3725,Z3725⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5413 u86 86) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2263 u42 42),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3096 u28 28),(R Z6990 u30 30),(R Z3096 u28 28),(R Z3096 u28 28)⟩,⟨(R Z3986 u86 86),(R Z7726 u30 30),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4008 u96 96),(R Z7732 u30 30),(R u1 Z4 1)⟩,⟨Z934,(R Z5427 u90 90),Z934,Z934⟩,⟨(R u76 Z2275 76),(R Z6232 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3128 63),Z6997,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z244,(R Z4524 u96 96),(R Z7847 u116 116),Z244⟩,⟨Z1465,(R (R (R Z5618 u42 42) u91 91) u106 106),Z1465,Z1465⟩,⟨Z2467,Z6568,Z2467,Z2467⟩,⟨(R u127 Z3260 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4855 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1798,(R (R Z5796 u42 42) u106 106),Z1798,Z1798⟩,⟨Z2664,(R Z6738 u68 68),Z2664,Z2664⟩,⟨Z3519,(R (R Z7287 u82 82) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z711,(R (R Z5173 u42 42) u106 106),Z711,Z711⟩,⟨Z1968,(R (R Z6018 u68 68) u116 116),Z1968,Z1968⟩,⟨(R u127 Z2852 127),(R Z6869 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,(R (R (R Z7581 u30 30) u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4158,(R Z7763 u116 116),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R (R Z5521 u90 90) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2341,Z6320,Z2341,Z2341⟩,⟨Z3194,Z7029,Z3194,Z3194⟩⟩,⟨⟨Z284,(R (R Z4593 u42 42) u106 106),Z284,Z284⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z5710 u42 42) u96 96) u106 106),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2512 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7186 u82 82) u83 83),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4884 u42 42) u106 106),Z512,Z512⟩,⟨Z1826,(R (R (R Z5821 u42 42) u106 106) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2738 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R (R (R (R Z7346 u30 30) u40 40) u83 83) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5332 u86 86) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2025 u104 104),Z6064,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3771,(R Z7602 u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u86 86),Z7790,(R u65 Z68 65)⟩,⟨(R u88 Z1158 88),(R Z5546 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2368,(R (R Z6422 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3218,(R Z7063 u83 83),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z320 15),Z4718,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5736 u42 42) u96 96) u106 106) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R Z7224 u82 82) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z5095 u42 42) u106 106),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1892,(R (R Z5849 u42 42) u106 106),Z1892,Z1892⟩,⟨Z2775,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2775,Z2775⟩,⟨Z3635,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u106 106),Z6120,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2988 u42 42),(R Z6917 u83 83),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3829,Z7625,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4442 u42 42) u91 91) u106 106),(R (R Z7822 u40 40) u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R (R (R Z5570 u42 42) u90 90) u106 106) u124 124),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R Z2395 u106 106),(R Z6518 u30 30),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7123 u30 30),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4797 u86 86) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1754,(R (R Z5761 u42 42) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2572 113),(R Z6716 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),Z5149,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1930,(R (R Z5962 u68 68) u82 82),Z1930,Z1930⟩,⟨(R Z2804 u86 86),(R Z6843 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3683,(R Z7450 u116 116),Z3683,Z3683⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5388 u86 86) u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2235,Z6168,Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3873,(R Z7708 u30 30),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4020,Z7744,(R u1 Z8 1)⟩,⟨(R Z941 u20 20),(R (R Z5466 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2295,(R Z6256 u83 83),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7007,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z258,(R Z4534 u96 96),Z258,Z258⟩,⟨Z1478,(R (R Z5648 u91 91) u124 124),Z1478,Z1478⟩,⟨(R Z2478 u40 40),(R (R Z6602 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7160 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z455,Z4863,Z455,Z455⟩,⟨Z1808,(R (R (R Z5800 u42 42) u106 106) u124 124),Z1808,Z1808⟩,⟨(R Z2672 u20 20),(R (R Z6745 u68 68) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3533,(R Z7292 u82 82),Z3533,Z3533⟩⟩,⟨⟨Z715,(R (R Z5177 u42 42) u106 106),Z715,Z715⟩,⟨(R Z1972 u104 104),(R Z6028 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2870,(R Z6877 u68 68),Z2870,Z2870⟩,⟨Z3747,(R Z7586 u30 30),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z35,Z4178,(R Z7767 u116 116),Z35⟩,⟨Z1083,(R (R Z5532 u90 90) u96 96),Z1083,Z1083⟩,⟨Z2345,Z6328,Z2345,Z2345⟩,⟨(R Z3202 u30 30),(R Z7035 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z294 u86 86),Z4628,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5716 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2517 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4888 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1833,Z5832,Z1833,Z1833⟩,⟨(R u113 Z2745 113),(R Z6783 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,(R (R Z7352 u30 30) u83 83),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5336 u86 86) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2083,(R (R Z6076 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z6901 u82 82) u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3794,(R Z7609 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4341 u42 42) u106 106),(R (R Z7797 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z1181 u83 83),(R (R (R Z5552 u42 42) u90 90) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2373 u42 42),Z6432,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3222,(R (R Z7075 u40 40) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z335 79),(R Z4757 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5746 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6658,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R (R Z7243 u30 30) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1897,Z5853,Z1897,Z1897⟩,⟨Z2779,(R Z6816 u68 68),Z2779,Z2779⟩,⟨Z3642,(R (R Z7396 u83 83) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5372 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6927 u83 83),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3842,(R Z7630 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4478,(R (R Z7826 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1297,(R Z5576 u90 90),Z1297,Z1297⟩,⟨(R Z2399 u106 106),Z6539,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7127 u30 30),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4817 u90 90),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1761,(R (R Z5770 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2595 49),(R Z6722 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z7264 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z689,(R Z5155 u124 124),Z689,Z689⟩,⟨Z1934,(R Z5978 u68 68),Z1934,Z1934⟩,⟨(R u63 Z2811 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3699,(R (R Z7461 u40 40) u104 104),Z3699,Z3699⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5399 u42 42) u86 86) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2240,(R (R Z6190 u30 30) u82 82),Z2240,Z2240⟩,⟨Z3082,Z6970,Z3082,Z3082⟩,⟨Z3879,(R (R (R Z7714 u30 30) u40 40) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4034,(R (R Z7750 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z1045,(R (R Z5488 u42 42) u106 106),Z1045,Z1045⟩,⟨Z2318,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z265,Z4554,Z265,Z265⟩,⟨Z1482,Z5668,Z1482,Z1482⟩,⟨(R Z2501 u104 104),Z6612,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3270 63),(R Z7167 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4869 u42 42) u106 106),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1813,Z5807,Z1813,Z1813⟩,⟨(R u49 Z2705 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R Z7306 u83 83),Z3543,Z3543⟩⟩,⟨⟨Z719,(R (R Z5313 u86 86) u90 90),Z719,Z719⟩,⟨(R Z1976 u104 104),(R Z6036 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6881 u68 68) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3759,Z7593,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4262 u86 86) u91 91),(R (R Z7777 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5537 u90 90) u96 96),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2351,Z6348,Z2351,Z2351⟩,⟨Z3210,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4658 u42 42) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5723 u96 96) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z7216 u30 30) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),Z4900,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z5841 u42 42) u106 106) u124 124),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2757,(R Z6788 u68 68),Z2757,Z2757⟩,⟨Z3615,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5342 u86 86) u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2104 u42 42),Z6094,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),(R Z6907 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3810,(R (R Z7614 u40 40) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4381 u90 90),(R (R Z7801 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2378,(R Z6496 u30 30),Z2378,Z2378⟩,⟨Z3226,Z7097,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4785 u86 86) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1712,(R (R Z5752 u96 96) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6668,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,(R (R Z7247 u30 30) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z645 79),(R Z5112 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1912,Z5863,Z1912,Z1912⟩,⟨Z2790,(R (R (R (R Z6832 u30 30) u40 40) u68 68) u104 104),Z2790,Z2790⟩,⟨Z3651,(R (R (R Z7437 u30 30) u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),(R Z5376 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2214,(R (R Z6144 u40 40) u104 104),Z2214,Z2214⟩,⟨(R (R Z3016 u90 90) u106 106),Z6936,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3849,(R (R (R Z7690 u30 30) u40 40) u104 104),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4498,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z225 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5583 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7134 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4825 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1770,Z5778,Z1770,Z1770⟩,⟨(R u49 Z2607 49),(R Z6727 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3493,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z702,Z5160,Z702,Z702⟩,⟨Z1944,(R Z5996 u68 68),Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,(R (R Z7470 u40 40) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5404 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2248,(R Z6204 u82 82),Z2248,Z2248⟩,⟨(R Z3093 u28 28),(R Z6987 u30 30),(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨Z3885,(R Z7723 u30 30),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4134 u90 90),Z7759,(R u65 Z22 65)⟩,⟨Z1064,(R (R (R Z5492 u42 42) u106 106) u124 124),Z1064,Z1064⟩,⟨Z2328,Z6298,Z2328,Z2328⟩,⟨Z3177,(R (R Z7020 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z272,(R (R Z4564 u42 42) u106 106),Z272,Z272⟩,⟨Z1496,(R (R Z5687 u42 42) u106 106),Z1496,Z1496⟩,⟨(R Z2505 u104 104),Z6622,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3274 63),Z7172,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4876 u42 42) u106 106),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1818,(R (R Z5817 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2727 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R Z7327 u83 83),Z3572,Z3572⟩⟩,⟨⟨Z723,(R (R Z5328 u86 86) u90 90),Z723,Z723⟩,⟨Z2015,Z6050,Z2015,Z2015⟩,⟨Z2912,(R Z6885 u83 83),Z2912,Z2912⟩,⟨Z3763,Z7597,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4278 u86 86),(R (R Z7781 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z1141,(R Z5542 u90 90),Z1141,Z1141⟩,⟨Z2358,Z6411,Z2358,Z2358⟩,⟨Z3214,(R Z7053 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z305 15),Z4694,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z5732 u42 42) u96 96) u106 106),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2529 113),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1871,(R (R (R Z5845 u42 42) u106 106) u124 124),Z1871,Z1871⟩,⟨Z2768,(R (R Z6807 u30 30) u68 68),Z2768,Z2768⟩,⟨Z3619,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z747 79),(R Z5353 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2109,(R Z6102 u82 82),Z2109,Z2109⟩,⟨Z2966,(R Z6913 u82 82),Z2966,Z2966⟩,⟨Z3817,Z7618,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4402 u90 90),(R (R Z7818 u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨Z1248,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1248,Z1248⟩,⟨Z2388,(R (R (R Z6507 u30 30) u40 40) u104 104),Z2388,Z2388⟩,⟨(R u63 Z3232 63),(R Z7104 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z354,(R Z4790 u86 86),Z354,Z354⟩,⟨(R Z1736 u42 42),Z5757,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2548 49),(R Z6706 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R Z7254 u82 82) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),(R Z5138 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1922,(R Z5871 u124 124),Z1922,Z1922⟩,⟨Z2800,(R (R Z6837 u30 30) u68 68),Z2800,Z2800⟩,⟨Z3666,(R Z7442 u30 30),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z768 15),(R Z5381 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2219,Z6154,Z2219,Z2219⟩,⟨(R u63 Z3024 63),(R Z6943 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3861,(R Z7695 u30 30),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4516 u96 96),Z7842,(R u65 Z233 65)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5601 u42 42) u91 91) u96 96) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6552,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7144,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4839,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1788,Z5787,Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7283 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z706,Z5166,Z706,Z706⟩,⟨Z1958,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1958,Z1958⟩,⟨(R u127 Z2846 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3726,(R Z7480 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R Z886 u20 20),(R Z5414 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6212 u82 82),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3097 u28 28),(R Z6991 u30 30),(R Z3097 u28 28),(R Z3097 u28 28)⟩,⟨(R Z3994 u90 90),(R (R Z7727 u30 30) u116 116),(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4012,(R (R Z7734 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z935,(R (R (R Z5436 u42 42) u91 91) u106 106),Z935,Z935⟩,⟨(R u76 Z2277 76),(R Z6236 u83 83),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3140 63),(R Z6998 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z247,(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z7849 u116 116),Z247⟩,⟨(R Z1469 u30 30),(R Z5621 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2475 u40 40),(R (R Z6574 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3261 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4859,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1799,(R (R Z5797 u42 42) u106 106),Z1799,Z1799⟩,⟨(R Z2669 u20 20),(R Z6740 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3527,(R Z7288 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z712,(R (R Z5174 u42 42) u106 106),Z712,Z712⟩,⟨Z1969,(R (R Z6019 u68 68) u116 116),Z1969,Z1969⟩,⟨Z2855,(R (R Z6871 u68 68) u116 116),Z2855,Z2855⟩,⟨Z3742,(R Z7583 u30 30),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4162 u42 42) u106 106),Z7764,(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R Z5522 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2342,(R (R Z6322 u40 40) u104 104),Z2342,Z2342⟩,⟨(R Z3199 u30 30),(R Z7031 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z286,(R (R Z4595 u42 42) u106 106),Z286,Z286⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5712 u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2514 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R (R Z7191 u30 30) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4885 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1827,(R (R Z5822 u42 42) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2739 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R (R Z7348 u30 30) u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5333 u42 42) u86 86) u90 90) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2027 u104 104),Z6072,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z6896,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,Z7604,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u86 86),(R Z7794 u116 116),(R u65 Z70 65)⟩,⟨(R u88 Z1159 88),(R Z5547 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2369 u42 42),(R (R Z6423 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3219,(R (R Z7065 u83 83) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z328 79),Z4726,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7225 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z5102 u90 90) u91 91),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1893,(R (R (R Z5850 u42 42) u106 106) u124 124),Z1893,Z1893⟩,⟨Z2776,(R Z6813 u68 68),Z2776,Z2776⟩,⟨Z3637,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5369 u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2131 u106 106),(R Z6126 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2989 u42 42),(R Z6919 u83 83),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3830,Z7626,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z4454 u91 91),(R (R Z7823 u40 40) u104 104),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R (R Z5571 u42 42) u90 90) u106 106),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R Z2396 u106 106),(R Z6526 u30 30),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3238 63),(R Z7124 u30 30),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4806 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1757,Z5764,Z1757,Z1757⟩,⟨(R u113 Z2573 113),(R Z6718 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,(R Z7260 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z669,(R (R Z5150 u42 42) u106 106),Z669,Z669⟩,⟨Z1931,(R (R Z5964 u68 68) u82 82),Z1931,Z1931⟩,⟨(R Z2805 u86 86),(R Z6844 u68 68),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3684,Z7451,Z3684,Z3684⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5395 u86 86) u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2236,(R (R Z6172 u82 82) u83 83),Z2236,Z2236⟩,⟨(R (R Z3068 u91 91) u124 124),Z6966,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,⟨Z3874,(R Z7710 u30 30),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4022 u42 42) u106 106),Z7746,(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5474 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2300,(R Z6260 u83 83),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z261,(R Z4538 u96 96),Z261,Z261⟩,⟨Z1479,(R Z5655 u96 96),Z1479,Z1479⟩,⟨(R Z2479 u40 40),(R (R Z6603 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3267 63),(R Z7164 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z459,Z4864,Z459,Z459⟩,⟨Z1809,(R (R Z5801 u42 42) u106 106),Z1809,Z1809⟩,⟨(R Z2673 u20 20),(R Z6746 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3536,(R (R Z7296 u30 30) u83 83),Z3536,Z3536⟩⟩,⟨⟨Z716,Z5178,Z716,Z716⟩,⟨(R Z1973 u104 104),Z6030,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6878 u68 68) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3749,(R Z7587 u30 30),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4186,Z7768,(R u1 Z36 1)⟩,⟨Z1086,(R (R Z5533 u90 90) u96 96),Z1086,Z1086⟩,⟨Z2347,(R Z6338 u116 116),Z2347,Z2347⟩,⟨(R Z3203 u30 30),(R (R Z7042 u30 30) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z295,Z4634,Z295,Z295⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5718 u42 42) u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z6637 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z7197 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4894,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1834,(R (R Z5838 u42 42) u106 106),Z1834,Z1834⟩,⟨Z2753,(R Z6785 u68 68),Z2753,Z2753⟩,⟨Z3596,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5337 u86 86) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2095,Z6080,Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R Z6902 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3797,Z7611,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4342 u42 42) u106 106),(R (R Z7798 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5554 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2374 u42 42),Z6434,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3223,Z7077,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z340 79),Z4758,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5747 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,⟨Z3397,(R (R Z7244 u30 30) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z630 15),(R Z5109 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1899,(R Z5855 u124 124),Z1899,Z1899⟩,⟨Z2781,(R Z6817 u68 68),Z2781,Z2781⟩,⟨Z3645,(R Z7412 u30 30),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z757 79),(R Z5373 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6930 u83 83),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z3843,(R Z7631 u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4482,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u1 Z211 1)⟩,⟨Z1298,(R Z5577 u90 90),Z1298,Z1298⟩,⟨(R Z2400 u106 106),Z6540,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,(R (R (R Z4819 u42 42) u90 90) u106 106),Z406,Z406⟩,⟨(R Z1762 u106 106),(R (R Z5771 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2596 49),(R Z6723 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z692 u30 30),Z5156,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1941,(R Z5980 u68 68),Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z6850 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,Z7467,Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2241,(R (R Z6192 u30 30) u82 82),Z2241,Z2241⟩,⟨Z3083,(R Z6982 u30 30),Z3083,Z3083⟩,⟨Z3880,(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5489 u42 42) u106 106),Z1046,Z1046⟩,⟨Z2319,(R Z6272 u83 83),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z266,Z4558,Z266,Z266⟩,⟨Z1490,(R (R Z5673 u42 42) u106 106),Z1490,Z1490⟩,⟨(R Z2502 u104 104),Z6614,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3271 63),Z7168,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4871,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1814,Z5810,Z1814,Z1814⟩,⟨(R u49 Z2706 49),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R (R Z7321 u30 30) u83 83),Z3553,Z3553⟩⟩,⟨⟨Z720,(R (R Z5316 u86 86) u96 96),Z720,Z720⟩,⟨Z1977,(R Z6040 u83 83),Z1977,Z1977⟩,⟨(R u88 Z2889 88),(R (R Z6882 u68 68) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3760,(R Z7594 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4266 u86 86),(R (R Z7778 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5538 u90 90) u96 96),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2352,(R Z6406 u30 30),Z2352,Z2352⟩,⟨Z3211,(R Z7048 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4662 u42 42) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5724 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7217 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5074 u86 86) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5842 u42 42) u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2761,(R Z6789 u68 68),Z2761,Z2761⟩,⟨Z3616,(R Z7369 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5345 u42 42) u86 86) u91 91) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2105 u42 42),Z6096,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),(R Z6908 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3811,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4382 u90 90),(R (R Z7802 u40 40) u104 104),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5561 u90 90),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2382,(R Z6504 u30 30),Z2382,Z2382⟩,⟨Z3227,Z7098,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4786 u86 86) u91 91),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1733 u42 42),(R (R Z5754 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2545 49),Z6672,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),(R Z5117 u91 91),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1918,(R Z5864 u124 124),Z1918,Z1918⟩,⟨Z2791,(R (R Z6834 u30 30) u68 68),Z2791,Z2791⟩,⟨Z3661,(R Z7439 u30 30),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z762 15),(R Z5378 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2215,Z6146,Z2215,Z2215⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6937,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩,⟨Z3854,(R Z7692 u30 30),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4502,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u65 Z226 65)⟩,⟨Z1355,(R Z5585 u90 90),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6544 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7135,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4828 u91 91),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1783,Z5779,Z1783,Z1783⟩,⟨(R u49 Z2609 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z703,Z5161,Z703,Z703⟩,⟨Z1955,(R Z5998 u68 68),Z1955,Z1955⟩,⟨(R u127 Z2837 127),(R Z6861 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3719,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5406 u86 86) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2250,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2250,Z2250⟩,⟨(R Z3094 u28 28),(R Z6988 u30 30),(R Z3094 u28 28),(R Z3094 u28 28)⟩,⟨Z3886,(R (R Z7724 u30 30) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R Z7760 u116 116),(R u65 Z24 65)⟩,⟨Z1065,(R (R Z5493 u42 42) u106 106),Z1065,Z1065⟩,⟨Z2329,(R Z6306 u30 30),Z2329,Z2329⟩,⟨Z3182,(R (R Z7021 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z275,Z4578,Z275,Z275⟩,⟨Z1497,(R (R Z5689 u42 42) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6624,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R (R Z7173 u82 82) u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4878,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1820,(R (R Z5818 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2731 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3574,(R (R Z7329 u83 83) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5329 u86 86) u90 90) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2016,Z6052,Z2016,Z2016⟩,⟨(R u49 Z2917 49),Z6888,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3765,(R (R Z7598 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4282 u86 86),Z7782,(R u1 Z44 1)⟩,⟨Z1142,(R Z5543 u90 90),Z1142,Z1142⟩,⟨Z2362,Z6412,Z2362,Z2362⟩,⟨Z3215,(R Z7055 u83 83),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z308 15),Z4698,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R (R Z5733 u42 42) u96 96) u106 106),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2530 113),(R (R Z6645 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7221 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z5083 u86 86),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1873,(R (R Z5846 u42 42) u106 106),Z1873,Z1873⟩,⟨Z2769,(R Z6808 u68 68),Z2769,Z2769⟩,⟨Z3620,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5356 u42 42) u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2121,(R Z6104 u82 82),Z2121,Z2121⟩,⟨Z2978,(R (R Z6914 u82 82) u116 116),Z2978,Z2978⟩,⟨Z3823,(R Z7620 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4406 u90 90),(R (R Z7819 u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z1259,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1259,Z1259⟩,⟨Z2389,(R (R (R Z6508 u30 30) u40 40) u104 104),Z2389,Z2389⟩,⟨(R u63 Z3233 63),Z7105,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z364,(R Z4791 u86 86),Z364,Z364⟩,⟨(R Z1737 u42 42),Z5758,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2549 49),Z6712,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R Z7255 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,(R Z5872 u124 124),Z1923,Z1923⟩,⟨(R Z2801 u86 86),(R (R Z6838 u30 30) u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3670,(R Z7443 u30 30),Z3670,Z3670⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5382 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2223,(R Z6158 u116 116),Z2223,Z2223⟩,⟨(R u63 Z3025 63),Z6945,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3864,(R Z7696 u30 30),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4518 u96 96),Z7844,(R u65 Z237 65)⟩,⟨(R Z1364 u28 28),(R (R Z5605 u91 91) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6556,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4842 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1789,(R Z5788 u124 124),Z1789,Z1789⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6733 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3505,(R (R Z7284 u82 82) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z707,Z5167,Z707,Z707⟩,⟨Z1959,(R Z6008 u68 68),Z1959,Z1959⟩,⟨(R u127 Z2847 127),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3729,Z7481,Z3729,Z3729⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5420 u90 90) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6216 u82 82),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3124,Z6993,Z3124,Z3124⟩,⟨(R Z3998 u91 91),(R Z7729 u30 30),(R Z3998 u91 91),(R Z3998 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4014,Z7736,(R u1 Z6 1)⟩,⟨Z937,(R (R (R Z5457 u42 42) u96 96) u106 106),Z937,Z937⟩,⟨(R u76 Z2286 76),(R Z6244 u83 83),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3151 127),Z6999,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z249,(R (R (R Z4527 u42 42) u96 96) u106 106),(R Z7852 u116 116),Z249⟩,⟨(R Z1470 u30 30),(R (R (R Z5633 u42 42) u91 91) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2476 u40 40),(R (R Z6575 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4861 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1800,(R (R Z5798 u42 42) u106 106),Z1800,Z1800⟩,⟨(R Z2670 u20 20),(R (R (R Z6741 u40 40) u68 68) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3528,(R (R Z7290 u82 82) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z713,(R (R Z5175 u42 42) u106 106),Z713,Z713⟩,⟨Z1970,(R Z6022 u68 68),Z1970,Z1970⟩,⟨Z2859,(R (R Z6875 u68 68) u116 116),Z2859,Z2859⟩,⟨Z3745,(R Z7584 u30 30),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4170,Z7765,(R u65 Z31 65)⟩,⟨Z1075,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1075,Z1075⟩,⟨Z2343,(R (R Z6323 u40 40) u104 104),Z2343,Z2343⟩,⟨(R Z3200 u30 30),Z7032,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z288,Z4606,Z288,Z288⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5713 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7192 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4886 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1828,Z5828,Z1828,Z1828⟩,⟨(R u113 Z2743 113),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R (R Z7349 u30 30) u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5334 u86 86) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2028 u104 104),(R (R Z6074 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),Z6897,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,(R (R Z7605 u40 40) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4302 u86 86),(R Z7795 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1165 88),(R Z5548 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2370 u42 42),(R (R Z6424 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3220,(R Z7066 u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z331 79),(R Z4730 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5743 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R (R Z7238 u30 30) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z618,(R Z5105 u90 90),Z618,Z618⟩,⟨Z1894,(R (R Z5851 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2777,(R Z6814 u68 68),Z2777,Z2777⟩,⟨Z3639,(R Z7390 u83 83),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5370 u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2133 u106 106),(R Z6128 u30 30),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u42 42),(R (R Z6921 u30 30) u83 83),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3831,(R Z7627 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z194,(R Z4466 u91 91),(R (R (R Z7824 u40 40) u104 104) u116 116),Z194⟩,⟨(R Z1286 u90 90),(R Z5573 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2397 u106 106),(R Z6530 u30 30),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3241 63),(R (R Z7125 u30 30) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4815 u90 90) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1759 u106 106),(R (R Z5768 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2575 113),(R (R Z6720 u30 30) u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R (R Z7262 u82 82) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z671,Z5152,Z671,Z671⟩,⟨Z1932,(R (R Z5968 u68 68) u83 83),Z1932,Z1932⟩,⟨Z2806,(R Z6846 u68 68),Z2806,Z2806⟩,⟨Z3686,(R (R Z7454 u40 40) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2237,(R Z6176 u82 82),Z2237,Z2237⟩,⟨Z3073,Z6967,Z3073,Z3073⟩,⟨Z3875,(R (R (R Z7712 u30 30) u40 40) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4028,(R (R Z7748 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z1025,Z5477,Z1025,Z1025⟩,⟨Z2303,(R Z6264 u83 83),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z7012,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z262,(R Z4542 u96 96),Z262,Z262⟩,⟨Z1480,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1480,Z1480⟩,⟨Z2492,(R (R Z6604 u40 40) u104 104),Z2492,Z2492⟩,⟨(R u63 Z3268 63),Z7165,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z465,(R Z4866 u124 124),Z465,Z465⟩,⟨Z1811,Z5803,Z1811,Z1811⟩,⟨Z2700,(R Z6747 u68 68),Z2700,Z2700⟩,⟨Z3538,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3538,Z3538⟩⟩,⟨⟨Z717,Z5179,Z717,Z717⟩,⟨(R Z1974 u104 104),Z6032,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6879 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3756,(R (R Z7590 u40 40) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4258 u86 86) u90 90),(R (R Z7769 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5534 u90 90) u96 96),Z1095,Z1095⟩,⟨Z2348,Z6342,Z2348,Z2348⟩,⟨Z3208,(R Z7043 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z296 u86 86),Z4646,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5720 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),(R (R Z6638 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,(R (R Z7199 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4897,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1838,(R (R Z5839 u42 42) u106 106),Z1838,Z1838⟩,⟨Z2755,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2755,Z2755⟩,⟨Z3613,(R Z7357 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5339 u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2096,Z6084,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6904 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3799,(R (R Z7612 u40 40) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4374 u90 90),(R (R Z7799 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5555 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2376,Z6442,Z2376,Z2376⟩,⟨Z3224,(R Z7079 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4761 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5750 u96 96) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6662 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R (R (R Z7245 u30 30) u82 82) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z631 15),(R Z5110 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1905,(R Z5858 u124 124),Z1905,Z1905⟩,⟨Z2782,(R (R Z6829 u30 30) u68 68),Z2782,Z2782⟩,⟨Z3647,(R (R Z7416 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z758,(R Z5374 u86 86),Z758,Z758⟩,⟨Z2197,(R (R Z6142 u40 40) u104 104),Z2197,Z2197⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6933,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,⟨Z3847,Z7632,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4486 u42 42) u106 106),(R (R Z7828 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1308,(R Z5580 u90 90),Z1308,Z1308⟩,⟨Z2401,(R (R Z6541 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7132,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4821 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z5772 u42 42) u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5158 u42 42) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1942,(R (R Z5988 u30 30) u68 68),Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R Z6851 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R (R Z7468 u40 40) u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z5401 u42 42) u86 86) u106 106) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2242,(R Z6194 u82 82),Z2242,Z2242⟩,⟨Z3085,(R Z6984 u30 30),Z3085,Z3085⟩,⟨Z3881,(R (R (R Z7716 u30 30) u40 40) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,(R (R Z7752 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z1048,(R (R Z5490 u42 42) u106 106),Z1048,Z1048⟩,⟨Z2326,(R Z6276 u83 83),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z267,Z4560,Z267,Z267⟩,⟨Z1494,Z5676,Z1494,Z1494⟩,⟨Z2503,Z6616,Z2503,Z2503⟩,⟨(R u63 Z3272 63),(R Z7170 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4872,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1815,(R Z5812 u124 124),Z1815,Z1815⟩,⟨(R u49 Z2707 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R Z7322 u83 83),Z3561,Z3561⟩⟩,⟨⟨Z721,(R (R (R Z5320 u42 42) u86 86) u106 106),Z721,Z721⟩,⟨(R Z2001 u40 40),Z6042,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2900 88),(R Z6883 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3761,Z7595,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4270 u86 86) u96 96),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5539 u90 90) u96 96),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2356,(R Z6408 u30 30),Z2356,Z2356⟩,⟨Z3212,(R (R Z7050 u82 82) u116 116),Z3212,Z3212⟩⟩,⟨⟨Z300,(R (R Z4664 u42 42) u106 106),Z300,Z300⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7218 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z5077 u86 86) u96 96),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5843 u42 42) u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2766,(R Z6791 u68 68),Z2766,Z2766⟩,⟨Z3617,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5348 u86 86) u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2107 u42 42),Z6098,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2961,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2961,Z2961⟩,⟨Z3813,(R (R Z7616 u40 40) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z148,(R Z4386 u90 90),Z7813,Z148⟩,⟨Z1235,(R Z5562 u90 90),Z1235,Z1235⟩,⟨Z2383,(R (R (R Z6505 u30 30) u40 40) u104 104),Z2383,Z2383⟩,⟨Z3228,(R (R Z7100 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨Z349,(R (R Z4788 u86 86) u96 96),Z349,Z349⟩,⟨(R Z1734 u42 42),Z5755,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2546 49),Z6688,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R Z7252 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5120 u42 42) u91 91) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1919,(R Z5869 u124 124),Z1919,Z1919⟩,⟨Z2793,(R (R Z6835 u30 30) u68 68),Z2793,Z2793⟩,⟨Z3663,(R Z7440 u30 30),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z766 15),(R Z5379 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2217,Z6148,Z2217,Z2217⟩,⟨(R u63 Z3019 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3858,(R Z7693 u30 30),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4510,(R (R Z7832 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1356,(R (R (R Z5591 u42 42) u91 91) u106 106),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6547,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7136,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4831 u42 42) u91 91) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1786,(R Z5781 u124 124),Z1786,Z1786⟩,⟨(R u49 Z2610 49),(R Z6729 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z704,Z5164,Z704,Z704⟩,⟨Z1956,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1956,Z1956⟩,⟨(R u127 Z2840 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3721,(R (R Z7472 u40 40) u104 104),Z3721,Z3721⟩⟩,⟨⟨Z881,(R Z5408 u86 86),Z881,Z881⟩,⟨Z2259,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2259,Z2259⟩,⟨(R Z3095 u28 28),(R (R Z6989 u30 30) u116 116),(R Z3095 u28 28),(R Z3095 u28 28)⟩,⟨Z3978,(R Z7725 u30 30),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u96 96),Z7761,(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5514 u42 42) u90 90) u91 91) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2330,Z6311,Z2330,Z2330⟩,⟨Z3183,Z7027,Z3183,Z3183⟩⟩,⟨⟨Z277,Z4580,Z277,Z277⟩,⟨Z1499,(R Z5708 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6628,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R (R (R Z7177 u30 30) u82 82) u83 83),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4879,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1821,(R (R Z5819 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2732 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,(R Z7330 u83 83),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5330 u86 86) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2022,(R Z6058 u30 30),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R Z6890 u30 30),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3767,Z7600,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4286 u42 42) u86 86) u106 106),(R Z7784 u116 116),(R u1 Z45 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5544 u42 42) u90 90) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2363,Z6418,Z2363,Z2363⟩,⟨Z3216,(R Z7058 u83 83),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z309 15),Z4706,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2531 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7222 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z604 76),(R Z5084 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1885,(R (R Z5847 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2773,(R Z6809 u68 68),Z2773,Z2773⟩,⟨Z3632,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5363 u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2122,Z6110,Z2122,Z2122⟩,⟨(R Z2986 u42 42),(R Z6915 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3826,Z7623,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4418 u90 90),(R (R (R Z7820 u40 40) u104 104) u116 116),(R Z164 u20 20)⟩,⟨Z1260,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1260,Z1260⟩,⟨Z2390,(R Z6512 u30 30),Z2390,Z2390⟩,⟨(R u63 Z3234 63),(R Z7118 u30 30),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4792 u42 42) u86 86) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1750,(R Z5759 u124 124),Z1750,Z1750⟩,⟨(R u49 Z2550 49),(R Z6713 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z7256 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),(R Z5144 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1924,(R Z5954 u68 68),Z1924,Z1924⟩,⟨(R Z2802 u86 86),(R Z6839 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3680,(R (R Z7446 u40 40) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5383 u42 42) u86 86) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R Z6960 u30 30),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3866,(R (R (R Z7698 u30 30) u40 40) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4520 u96 96),Z7845,(R u65 Z238 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5610 u42 42) u91 91) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4849 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1791,(R (R Z5789 u42 42) u106 106),Z1791,Z1791⟩,⟨Z2652,(R Z6735 u68 68),Z2652,Z2652⟩,⟨Z3506,(R Z7285 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z708,Z5168,Z708,Z708⟩,⟨Z1960,(R Z6012 u68 68),Z1960,Z1960⟩,⟨(R u127 Z2849 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3730,(R Z7486 u116 116),Z3730,Z3730⟩⟩,⟨⟨(R Z888 u20 20),(R Z5421 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6222 u82 82) u116 116),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3125 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z4002,(R (R Z7730 u30 30) u116 116),Z4002,Z4002⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30681 ok30681)
