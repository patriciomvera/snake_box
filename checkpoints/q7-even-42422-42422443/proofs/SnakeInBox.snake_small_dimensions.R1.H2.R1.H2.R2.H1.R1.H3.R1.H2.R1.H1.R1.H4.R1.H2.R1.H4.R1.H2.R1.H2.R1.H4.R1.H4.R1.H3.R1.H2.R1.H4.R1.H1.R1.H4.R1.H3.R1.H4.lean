import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s30116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8707664924895688933396) (lf 57349)) (node (lf 10805813393) (lf 7084387473004291375120) (lf 10805813393) (lf 10805813393)) (node (lf 6241738821) (lf 9150485876150976970798) (lf 6241738821) (lf 6241738821)) (node (lf 16040911055) (lf 14965735462) (lf 16040911055) (lf 16040911055))) (node (node (lf 3020038157) (lf 3506557) (lf 1098971775351849002) (lf 3020038157)) (node (lf 63225878437907) (lf 7379481339386699038744) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 9150666024534118629430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1062954528037240892) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 117660831105068) (lf 1098981670956892220) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 1008892084880769052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 8855446071655795523656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131196) (lf 765688905285599240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559293) (lf 1008905279020367916) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 129755190755336) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 666609717644263436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 873778601320824964) (lf 3424599) (lf 9002857866071852417044) (lf 873778601320824964)) (node (lf 15302295684) (lf 8043681215233716191248) (lf 15302295684) (lf 15302295684)) (node (lf 1695823) (lf 7379562419573154644020) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 882810541734133802) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 878287698908119056) (lf 8707746006181656166450) (lf 3154239495)) (node (lf 1089973376486105234) (lf 8264961083723387158552) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16443482309) (lf 8043744288718243676218) (lf 16443482309) (lf 16443482309)) (node (lf 13872528070710125199416) (lf 1062972120760156228) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838921751) (lf 927848737702264884) (lf 909835983359918150) (lf 5838921751)) (node (lf 68723839311931) (lf 9297978754052024352796) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 8855419057754612645974) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 129749620146184) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719763613) (lf 7895891089861657165840) (lf 121508719763613) (lf 121508719763613)) (node (lf 1026930679425286276) (lf 1080966172666970156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 882782499154460684) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522845) (lf 801717703244398604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 9003001981259928535060) (lf 4764803079)) (node (lf 33538124898317) (lf 8855446040869469945872) (lf 33538124898317) (lf 33538124898317)) (node (lf 794703) (lf 9298167918430513791028) (lf 794703) (lf 794703)) (node (lf 68727597867123) (lf 909824987639660594) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956877) (lf 878300893584719896) (lf 909834881834975288) (lf 9731956877)) (node (lf 16443154611) (lf 9298023787849274884120) (lf 16443154611) (lf 16443154611)) (node (lf 9076798001593970114710) (lf 9298059838636526469184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 1062960575552520266) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 1116999922454822970) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570745373) (lf 8043681221830785957916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 9298276029010826690656) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 891816085010481160) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 8855139796094808195088) (lf 778267) (lf 778267)) (node (lf 8486466154191170060422) (lf 1117002666804314156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 1098955282677751820) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 8117414146134136815628) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2885804043) (lf 3277173) (lf 103361072824358) (lf 2885804043)) (node (lf 131403384971407) (lf 9297861658262689251352) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510157841) (lf 8855337975369133785142) (lf 6510157841) (lf 6510157841)) (node (lf 16712114405) (lf 120959097602104) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 7453367414664683094076) (lf 14161240211)) (node (lf 35737953558581) (lf 8265123213309972791320) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950537) (lf 9298276011418640646208) (lf 16711950537) (lf 16711950537)) (node (lf 114852675792886373586534460) (lf 120953259155548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 1080973874818842696) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898681500) (lf 9298167905236374257692) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1876163) (lf 122607492284424) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 1098987168514752520) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 8855220860888101011472) (lf 1826967) (lf 1826967)) (node (lf 6107553867) (lf 6863008546213539004462) (lf 6107553867) (lf 6107553867)) (node (lf 1135039063399416036) (lf 945860935041040404) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473723) (lf 1062926485121990668) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286727) (lf 3342663) (lf 909808493555810324) (lf 286727)) (node (lf 12953329817) (lf 8855274904083629555728) (lf 12953329817) (lf 12953329817)) (node (lf 6241738765) (lf 9150566940944269787182) (lf 6241738765) (lf 6241738765)) (node (lf 1974385) (lf 122608834625574) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 3408255) (lf 882798992432857130) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 6715425574329711493144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728661) (lf 7600923351756606799930) (lf 1728661) (lf 1728661)) (node (lf 16577650871) (lf 909834889686761540) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537345173) (lf 136352529055788) (lf 8117459212916736180292) (lf 10537345173)) (node (lf 103916399583387) (lf 7379481341585722294300) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 891789696731021320) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 1135030259721961539) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 864791188308672556) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 134148203995144) (lf 1876165) (lf 1876165)) (node (lf 3178773) (lf 76969572352012) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 882786897804951572) (lf 4630585349)) (node (lf 32438747504683) (lf 9298059812248247402512) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302181903) (lf 9298023803242437673012) (lf 5302181903) (lf 5302181903)) (node (lf 7718199347) (lf 1004413778987139114) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 878307490117713936) (lf 9003001997752602951730) (lf 9731956871)) (node (lf 31339638579221) (lf 7084387477402337886232) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8855446063959214129210) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1004413780866187334) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 900827140072210486) (lf 1062958370959196230) (lf 14429659287)) (node (lf 33539064438813) (lf 8264979100320919928860) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766813) (lf 9150593984532266614870) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 93465468026888) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730829) (lf 9297843639466133225488) (lf 121508719730829) (lf 121508719730829)) (node (lf 47833655336967) (lf 927847081589604396) (lf 47833655336967) (lf 47833655336967)) (node (lf 13282196222757368004680) (lf 1004413776973873164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 8707664920497642422284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 93462246801446) (lf 13355901063)) (node (lf 1351112876580225036) (lf 9298239956233342550032) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7583948873) (lf 8043618185729653817398) (lf 7583948873) (lf 7583948873)) (node (lf 13724918087124272316468) (lf 1062954527366152242) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675923) (lf 900827138058944536) (lf 108858631045176) (lf 1543675923)) (node (lf 16443154581) (lf 8265042148516679974936) (lf 16443154581) (lf 16443154581)) (node (lf 1761433) (lf 9298086860234290741312) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 1099000918181838922) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 981891934036115520) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665309) (lf 9298059818845317169180) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450695200) (lf 105015977697340) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 1062952873400696840) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 810727101253910544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 1117005965339246636) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 860280997248581652) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 7305793435686459179020) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11476770955) (lf 3424633) (lf 1062957271447273510) (lf 11476770955)) (node (lf 1974447) (lf 837753097467297816) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 8855364996966898057270) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 129757338239032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496403) (lf 963877533110681628) (lf 8707746011679214305340) (lf 15944596496403)) (node (lf 66524816023607) (lf 9150593950447406153752) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 8855365006862502707272) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 1098999268176199772) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 819750793317302316) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 107758515421192) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 115455700910088) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 7084360451406527102992) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 7084387489496965791790) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 105013293416468) (lf 138554573168868) (lf 138554573168868)) (node (lf 3375425) (lf 81370840088596) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1098959680723943444) (lf 1204357)) (node (lf 15101075617) (lf 7600923328666862616592) (lf 15101075617) (lf 15101075617)) (node (lf 565261) (lf 9298239972726016966702) (lf 565261) (lf 565261)) (node (lf 7584194665) (lf 12818645030) (lf 7584194665) (lf 7584194665))) (node (node (lf 85771571798154) (lf 107212852977692) (lf 846774590507515954) (lf 85771571798154)) (node (lf 102816485367955) (lf 8264952076524132401176) (lf 102816485367955) (lf 102816485367955)) (node (lf 14161584277) (lf 9298023806540972556346) (lf 14161584277) (lf 14161584277)) (node (lf 66528440295481) (lf 945863680263340100) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99516339626117) (lf 927848737299611694) (lf 8117477227315245695044) (lf 99516339626117)) (node (lf 9224227824150620029098) (lf 6862999529118679597084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369947) (lf 8855401038958056620110) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 1098955282677071880) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186381) (lf 1135043458626453624) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 1008906378532012076) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 105012756004876) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1062926485121449996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 891794097059708948) (lf 10000375941)) (node (lf 129205167055019) (lf 9150512881256066826256) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 9298059832039456702516) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1004423674591936554) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 981891930814890000) (lf 882808885621522488) (lf 13892706443)) (node (lf 64324987412501) (lf 9150422813661565763608) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248573974) (lf 9298239979323086733370) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 1062972120894373958) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1080971125167358006) (lf 8707854110164899299410) (lf 14429642887)) (node (lf 35738221977629) (lf 7379562406379015110684) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353181) (lf 8855446081551400173658) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 1098976173398310920) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939724) (lf 6715317483540607893520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 1080969471201902636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1004423672578670604) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 891789696731381772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 1098976173398310950) (lf 40133852274697)) (node (lf 1433647) (lf 6715317487938654404632) (lf 1433647) (lf 1433647)) (node (lf 7583948817) (lf 7600923349557583544374) (lf 7583948817) (lf 7583948817)) (node (lf 16712114419) (lf 122608163455032) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 1008913529116033048) (lf 115455700910136) (lf 5570453523)) (node (lf 65424767508531) (lf 8265069170114444247064) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711868617) (lf 8265123235300205346880) (lf 16711868617) (lf 16711868617)) (node (lf 68727329366077) (lf 115455701016658) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 1116999922857476160) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472885) (lf 8043744272225569259548) (lf 139101174472885) (lf 139101174472885)) (node (lf 843877) (lf 129755190755423) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 107759119400968) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 900799095143497744) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 1080983764853276716) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389533805) (lf 846758098034458644) (lf 8389533805) (lf 8389533805)) (node (lf 3326259) (lf 8707745985290935238668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11476885643) (lf 3539321) (lf 1099008059235991590) (lf 11476885643)) (node (lf 1581201) (lf 981868287690637336) (lf 1581201) (lf 1581201)) (node (lf 12470404365078690807826) (lf 8265105215404137693238) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 882808887433527356) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 1116999920441557020) (lf 8117477222917199183932) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 9298275989428408090648) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 8265105225299742343240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 129749620686943) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 1135020368882270286) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 1008901980485435436) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 122609103093768) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 134148204068872) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 8855247882485865283600) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 9150422825756193669166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960495) (lf 1098983322371915796) (lf 7449960495) (lf 7449960495)) (node (lf 3506497) (lf 6936741465019331723284) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 7748479269057321205780) (lf 1597575)) (node (lf 417827) (lf 9150449830861283524624) (lf 417827) (lf 417827)) (node (lf 7315628101) (lf 8855256909476329340980) (lf 7315628101) (lf 7315628101)) (node (lf 17248952557) (lf 134153237332006) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 138551552344099) (lf 1098976173398360114) (lf 3154255887)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810581) (lf 8855337977568157040698) (lf 1810581) (lf 1810581)) (node (lf 113643749955258445950943288) (lf 107759119622212) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237015) (lf 1116999921649516590) (lf 1062957271447568452) (lf 1237015)) (node (lf 1548349) (lf 9297969746852769595420) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 9298167932724164952142) (lf 6510321693) (lf 6510321693)) (node (lf 974959) (lf 990873288056143880) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 6715299469142098378768) (lf 103914654638229) (lf 103914654638229)) (node (lf 6778593349) (lf 864793387331960876) (lf 6778593349) (lf 6778593349)) (node (lf 135255904018630) (lf 122604942196748) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375389) (lf 7231889365801174908940) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3539297) (lf 9002920916466635718676) (lf 1613957)) (node (lf 128655344124075) (lf 9150548910053085855760) (lf 128655344124075) (lf 128655344124075)) (node (lf 1071978770998050958) (lf 8265123228703135580212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 1099000916034355242) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 1135014318145765392) (lf 103361072824376) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 8043645190834743672856) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134423) (lf 8043681241621995257920) (lf 14430134423) (lf 14430134423)) (node (lf 16980599003) (lf 990902975072010314) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 963877535123947578) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311901) (lf 9150449837458353291292) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 9298239996915272777818) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 6979780616) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 7600761199080276983824) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 963880277192015916) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 1062954524816015372) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 1062926485121597452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143287027277828) (lf 3482023) (lf 129749620293670) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 8043483061248158040088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925793) (lf 9150449851752004452406) (lf 925793) (lf 925793)) (node (lf 16443662517) (lf 111063492804664) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 107212853051420) (lf 129749620686904) (lf 14161191059)) (node (lf 104465887019158) (lf 8043744270026546003992) (lf 104465887019158) (lf 104465887019158)) (node (lf 1843353) (lf 9150593972437638709312) (lf 1843353) (lf 1843353)) (node (lf 114852675792889672658419772) (lf 1098993770618060882) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107127819) (lf 981894683016511560) (lf 6107127819) (lf 6107127819)) (node (lf 1135012671898730676) (lf 9150566931048665137180) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 106994141370981130044981282) (lf 12818104328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 945864778902454280) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 1116971880478507024) (lf 1564827) (lf 1564827)) (node (lf 7047028745) (lf 1135030259721961516) (lf 7047028745) (lf 7047028745)) (node (lf 8389500973) (lf 882786897200971796) (lf 8389500973) (lf 8389500973)) (node (lf 3178809) (lf 8707773006888699510796) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1155085) (lf 3391869) (lf 882798990016839722) (lf 1155085)) (node (lf 131954281660560) (lf 1134990677302935576) (lf 131954281660560) (lf 131954281660560)) (node (lf 14698602707) (lf 9298140897932261146678) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 1004418178241675324) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931262867980292) (lf 107214597963820) (lf 990895279094595644) (lf 10182836931262867980292)) (node (lf 33539064487979) (lf 864776894657429532) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 8265123239698251857992) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527037) (lf 1099008064269221996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129505521685) (lf 1117010368419266646) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268288241696) (lf 837768490630152236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 120959097602056) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 6936642381429482881036) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 7379517363785671557136) (lf 4362346513) (lf 4362346513)) (node (lf 614469) (lf 9298023799943902789678) (lf 614469) (lf 614469)) (node (lf 16175194343) (lf 122606955348006) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 801722101290909716) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 9002812830075578630164) (lf 155653)) (node (lf 12953329821) (lf 7379535378184181071888) (lf 12953329821) (lf 12953329821)) (node (lf 7315480645) (lf 9298059828740921819182) (lf 7315480645) (lf 7315480645)) (node (lf 16040911023) (lf 105015977410598) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020005381) (lf 3539325) (lf 8117414162626811232298) (lf 3020005381)) (node (lf 92484965266054652776169490) (lf 8264925054926368129048) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810643) (lf 9298239977124063477814) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 1062972120223285308) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 119859854393388) (lf 9003074060844199149628) (lf 10537312403)) (node (lf 103916399648939) (lf 1080949679992438812) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 76969572139016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85835946946058649289785356) (lf 1135026965952036954) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 1080962874132037676) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941733) (lf 129749620613128) (lf 1941733) (lf 1941733)) (node (lf 3260681) (lf 8707529812508821061644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7305793440084505690132) (lf 1089541)) (node (lf 10847144907794593103878) (lf 8265042144118633463824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 8265006135112823734324) (lf 5302214727) (lf 5302214727)) (node (lf 7986896979) (lf 882798991828877354) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 107212047745040) (lf 9002893911361545863218) (lf 5301723143)) (node (lf 1089973376620322962) (lf 8855256894083166552088) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832672917) (lf 8265105217603160948794) (lf 14832672917) (lf 14832672917)) (node (lf 16712130805) (lf 1098986074036666436) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 945864780378947654) (lf 10268893331)) (node (lf 33539064504365) (lf 7084387479601361141788) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977949) (lf 9150566962934502342742) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 846770192460890120) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 8264825971336519286800) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1116994970222805036) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1004410478438940684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 6936777489418304241676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 1062930883168501780) (lf 2617368583)) (node (lf 59927477723179) (lf 9150593946049359642640) (lf 59927477723179) (lf 59927477723179)) (node (lf 925775) (lf 9150666023434607001652) (lf 925775) (lf 925775)) (node (lf 68727597867109) (lf 990896933328093234) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805715085) (lf 878301993096364056) (lf 990899676335603768) (lf 10805715085)) (node (lf 134702322573461) (lf 7600959361861928157208) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843415) (lf 8265069192104676802624) (lf 1843415) (lf 1843415)) (node (lf 16846250171) (lf 1062960569982378058) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330320810210796666888) (lf 1135014320964337722) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115557187765) (lf 8265042150715703230492) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827031) (lf 9298276037806919712880) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 909830483788398600) (lf 8658067577) (lf 8658067577))) (node (node (lf 516119) (lf 9150287701274697891856) (lf 516119) (lf 516119)) (node (lf 8486466157489704943750) (lf 1135017065582231596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 1099000914021089292) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 846753702739410956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033517067) (lf 3309941) (lf 1062952873400696870) (lf 5033517067)) (node (lf 1071961176664260750) (lf 783709901133545496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583899665) (lf 9150485880549023481910) (lf 7583899665) (lf 7583899665)) (node (lf 136905641205941) (lf 122610311200824) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 878307490923020316) (lf 7748515319844572790844) (lf 14161436819)) (node (lf 31339772813337) (lf 8855419023669752184856) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101141145) (lf 7896134315027861192776) (lf 15101141145) (lf 15101141145)) (node (lf 139105067245805) (lf 122610311299164) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 1117002671837872200) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 9150666010240467468316) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 12818251784) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 990902974870536200) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 9150368766067990708240) (lf 1564815) (lf 1564815)) (node (lf 7181393995) (lf 7084369475098456277038) (lf 7181393995) (lf 7181393995)) (node (lf 131957302051044) (lf 1004418175557320724) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506491) (lf 1098955282677825548) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 990873288056438804) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 9150422809263519252496) (lf 15100813465) (lf 15100813465)) (node (lf 7315480589) (lf 8855446057362144362542) (lf 7315480589) (lf 7315480589)) (node (lf 62129856946281) (lf 122609103093798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 702640716170477700) (lf 3441023) (lf 891806191687614506) (lf 702640716170477700)) (node (lf 102816619602099) (lf 6862999526919656341528) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832787653) (lf 8265006138411358617658) (lf 14832787653) (lf 14832787653)) (node (lf 9150697582724241866934) (lf 909834883244310596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190661) (lf 878301994572759086) (lf 891820485338775620) (lf 99516071190661)) (node (lf 138001394393259) (lf 8264925057125391384604) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321755) (lf 9298276015816687157320) (lf 6510321755) (lf 6510321755)) (node (lf 1056891) (lf 990868890009567240) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 1135030264486920288) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 900819985864507436) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 134155384815624) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 846753699786440716) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 8707745989688981749780) (lf 1409392645)) (node (lf 25841543503883) (lf 7896134284241535614992) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028197556295) (lf 8265042163909842763828) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 945860936517435434) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 900827137522073616) (lf 1062947375842918450) (lf 11745239183)) (node (lf 64325255864371) (lf 7379535382582227583000) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 9150593969139103825978) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615731) (lf 990900776048754758) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 927848737836482614) (lf 1098987168515031110) (lf 12282159251)) (node (lf 68723570860077) (lf 8855274910680699322396) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 9298167937122211463254) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 1062942977795899400) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 702640709660016656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768226848834) (lf 963875879145439276) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044872) (lf 945832893937762316) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 9002812825677532119052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 108861718642823) (lf 3309929) (lf 97860293378086) (lf 108861718642823)) (node (lf 1351139265865949226) (lf 9298275985030361579536) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 5302198289) (lf 8855274924974350483510) (lf 5302198289) (lf 5302198289)) (node (lf 13724936101522781798452) (lf 1062972119552196658) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1812111379) (lf 927848735823216664) (lf 990902974870536248) (lf 1812111379)) (node (lf 1098981675319574676) (lf 8855337958876459368472) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101255881) (lf 8043744292016778559552) (lf 15101255881) (lf 15101255881)) (node (lf 68727732084845) (lf 990907373118521426) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805780629) (lf 1008911876090257472) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 8265069172313467502620) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 107764958093380) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 1098981670956531720) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 819734300642869264) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 1008923970718318636) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1004400583371014164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 7453367388276404027404) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13624254603) (lf 3449251) (lf 1062958370958917670) (lf 13624254603)) (node (lf 12953444497) (lf 864774695634173976) (lf 12953444497) (lf 12953444497)) (node (lf 63228026216531) (lf 9150512902146787754038) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 134153237332024) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496389) (lf 981891931620196380) (lf 9002893916859104002108) (lf 15944596496389)) (node (lf 66524279136281) (lf 9298167903037351002136) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 9150512912042392404040) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 1098999263142862940) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 837765192095219756) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 122608700391432) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 120953259130888) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 7379508356586416799760) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 7379535394676855488558) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 81370840555540) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 1062930883167961108) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 7231970434992514236436) (lf 1597573)) (node (lf 8265006124671490523280) (lf 7896071233846752313360) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 893021) (lf 7084369478396991160372) (lf 893021) (lf 893021)) (node (lf 8657969261) (lf 14966128678) (lf 8657969261) (lf 8657969261))) (node (node (lf 85771370446980) (lf 107214597963811) (lf 945853783786061874) (lf 85771370446980)) (node (lf 133603213615283) (lf 8855247886883911794712) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443400341) (lf 7896107285733515526202) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 990899676537126980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 981891932828155950) (lf 8707773037675025088580) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 7084360458003596869660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 8265123242996786741326) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 846758097832804360) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 5756068777307456864272) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 1080963973643681836) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 122604942049292) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 6567806579146423091212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155205) (lf 3440993) (lf 9002902902068126203924) (lf 1155205)) (node (lf 129204361715851) (lf 8043744265628499492880) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 8265069185507607035956) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 105014769811498) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 909830483788398648) (lf 11745222791)) (node (lf 33538930286613) (lf 9297996766251510611992) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 9298276008120105762874) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255135803) (lf 1098987168514957382) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 1116999922186387510) (lf 1062970465587101788) (lf 14429905047)) (node (lf 68723839311925) (lf 7600923335263932383260) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520860) (lf 9150593986731289870426) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 103358120001544) (lf 2056383) (lf 2056383))) (node (node (lf 8117414155484147122316) (lf 6862891436130552741904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393167559) (lf 1116998268757737516) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 105012756545548) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 909804095509299212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3375473) (lf 103358120001574) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 6862891440528599253016) (lf 25841409253391) (lf 25841409253391)) (node (lf 794697) (lf 8043645207327418089526) (lf 794697) (lf 794697)) (node (lf 136905641320629) (lf 107764957872184) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 1080971123154092056) (lf 120953259130936) (lf 10134659219)) (node (lf 31339772698647) (lf 8855364980474223640600) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430052505) (lf 8855419045659984740416) (lf 14430052505) (lf 14430052505)) (node (lf 68727329235005) (lf 1062964973599031378) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 1135014321366990912) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 8265105201110486532124) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 105012755791880) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 1062957271447273480) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 927820693310373904) (lf 1826977) (lf 1826977)) (node (lf 7047028805) (lf 1135026961187029036) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930605) (lf 860290892853379092) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 9002893890470824935436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624369291) (lf 3187075) (lf 6936777505910978658346) (lf 13624369291)) (node (lf 1974465) (lf 1008889885857513496) (lf 1974465) (lf 1974465)) (node (lf 12470512451469747699730) (lf 8265123229802647207990) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 909830485197799484) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 1135014318951071772) (lf 909830485801779260) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 810733698323677212) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 8855401035659521736776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653533) (lf 129757338239080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944730714125) (lf 981902379597906006) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1116988373152940076) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 115461539381256) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 1099008059235991560) (lf 3260675) (lf 3260675))) (node (node (lf 2214797329) (lf 9150395787665754980368) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 7379562416274619760686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 1098959680724262932) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 8117333085738890510356) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 8117414150532183326740) (lf 1204363)) (node (lf 1482885) (lf 9298023783451228373008) (lf 1482885) (lf 1482885)) (node (lf 6241689613) (lf 9150404814656219037748) (lf 6241689613) (lf 6241689613)) (node (lf 140753663541484) (lf 134155384815654) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301739535) (lf 684626310546522128) (lf 8707709977384637136946) (lf 5301739535)) (node (lf 837769598330101906) (lf 7379517368183718068248) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 2007237) (lf 9150485882748046737466) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 122608700686404) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910035) (lf 1135014320159031342) (lf 1098986069003403332) (lf 1677910035)) (node (lf 35738222026805) (lf 7084369465202851627036) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 9150666037728258162766) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 81370839941128) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 7084234350616960499728) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940559313576148996) (lf 900822184887795756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 860290892316508172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 765688909446594572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8117513229723985657876) (lf 1105927)) (node (lf 128654538793098) (lf 9298122862643030704144) (lf 128654538793098) (lf 128654538793098)) (node (lf 1071978770998018190) (lf 9298140896832749518900) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 105015306289202) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 878287699444989976) (lf 1062952873400696888) (lf 1187857)) (node (lf 12685058227) (lf 8265006119719660945432) (lf 12685058227) (lf 12685058227)) (node (lf 16577650887) (lf 8265042170506912530496) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 1004423676739420234) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759301653) (lf 981891933633462330) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538661785629) (lf 9298023790048298139676) (lf 33538661785629) (lf 33538661785629)) (node (lf 778327) (lf 9298276025712291807322) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 129749620293640) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 7895909104260166680592) (lf 778273) (lf 778273)) (node (lf 8486466157489772093634) (lf 981894675969933356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 1062926485121916940) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 1098955282677432332) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3539313) (lf 134148203675686) (lf 1138699)) (node (lf 11142328850567594819598) (lf 8264843990133075312664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794641) (lf 9298023804341949300790) (lf 794641) (lf 794641)) (node (lf 139104933028069) (lf 122609103093816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 134148204068920) (lf 12013723795)) (node (lf 135252682399922) (lf 8265105198911463276568) (lf 135252682399922) (lf 135252682399922)) (node (lf 2040009) (lf 9298167925027583557696) (lf 2040009) (lf 2040009)) (node (lf 114852675792889672658288700) (lf 1098993765584724050) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 1008916280780783688) (lf 6107389979) (lf 6107389979)) (node (lf 9298023808194401697948) (lf 9298140883638609985564) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892581) (lf 14965587976) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 990900775847247880) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 1134986279256424464) (lf 1826971) (lf 1826971)) (node (lf 13490512069) (lf 1117024657037197356) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 1004410478975811604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 990868890815528972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 24740957888523) (lf 3416479) (lf 990885382684344362) (lf 24740957888523)) (node (lf 1466419) (lf 6715398552731947221016) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8855446061760190873654) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 990895278490615868) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331460) (lf 107214866432044) (lf 8707854098070271393852) (lf 10182836931263069331460)) (node (lf 94902964506261946789871642) (lf 900805692213264412) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855819) (lf 8855419050058031251528) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 1099008059235991647) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 864790088797028396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 122610311200776) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7231790286609372577804) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 8264961079325340647440) (lf 6509830161) (lf 6509830161)) (node (lf 761931) (lf 8043681231726390607918) (lf 761931) (lf 761931)) (node (lf 16175194319) (lf 105015306240038) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 6936777493816350752788) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 846758097833099284) (lf 286725)) (node (lf 15100813469) (lf 7896044212248988041232) (lf 15100813469) (lf 15100813469)) (node (lf 5033730061) (lf 8265105211006091182126) (lf 5033730061) (lf 5033730061)) (node (lf 16040714415) (lf 122608163455014) (lf 16040714415) (lf 16040714415))) (node (node (lf 3020136461) (lf 3359103) (lf 9002857878166480322602) (lf 3020136461)) (node (lf 92487031319406406334308386) (lf 8855220865286147522584) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728709) (lf 9298276005921082507318) (lf 1728709) (lf 1728709)) (node (lf 16577781975) (lf 1099000917242314812) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 123158389325868) (lf 7453376426261984362564) (lf 86321931657349)) (node (lf 103916399648923) (lf 1116978477548273692) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 9298167929425630068808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 846753699786227720) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127537679366701088780) (lf 1080987068958376032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 1135006070465789996) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 129757338238984) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 9002677717688710758412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3359067) (lf 7748515297854340235284) (lf 872488965)) (node (lf 10847144912192639614982) (lf 8855337954478412857360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214671) (lf 8855301945472603127860) (lf 5302214671) (lf 5302214671)) (node (lf 8255332435) (lf 909832139498405930) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301985295) (lf 878300893047848976) (lf 9002920932959310135346) (lf 5301985295)) (node (lf 1482805) (lf 9150404799263056248856) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 8265123232001670463546) (lf 16443285653) (lf 16443285653)) (node (lf 17249018101) (lf 1098986069003329604) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893319) (lf 837769590745808950) (lf 990900776652734534) (lf 10268893319)) (node (lf 33539064504349) (lf 7379535384781250838556) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 9298140915524447191126) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 882798990016725000) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 8855121781696298680336) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 1135009369000722476) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 891789698409218060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 8117369110137863028748) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1098959680724336660) (lf 4765048839)) (node (lf 59926403964941) (lf 9298167898639304491024) (lf 59926403964941) (lf 59926403964941)) (node (lf 647185) (lf 9298239976024551850036) (lf 647185) (lf 647185)) (node (lf 68727597867061) (lf 1004423675128807474) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87970662170764) (lf 878304192119652376) (lf 107759119401016) (lf 87970662170764)) (node (lf 12685058197) (lf 7896107267041817853976) (lf 12685058197) (lf 12685058197)) (node (lf 1761481) (lf 8855365002464456196160) (lf 1761481) (lf 1761481)) (node (lf 16846119099) (lf 1062972121162809418) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 900827140743299136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115557187741) (lf 8855337961075482624028) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 105012756471820) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 990895278289027080) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 9297861653864642740240) (lf 778263) (lf 778263)) (node (lf 1646665) (lf 1008919572671741996) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 105013292875796) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 8707709956493916209164) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3375481) (lf 1098981670956531750) (lf 9597722763)) (node (lf 1581231) (lf 810731499300421656) (lf 1581231) (lf 1581231)) (node (lf 7584096273) (lf 9298059833138968330294) (lf 7584096273) (lf 7584096273)) (node (lf 16712114357) (lf 12818645048) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 900827138327379996) (lf 8117450201319434911804) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 9298140881439586730008) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711753881) (lf 8043708267617806041160) (lf 16711753881) (lf 16711753881)) (node (lf 139105067245789) (lf 1062970465587028060) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 1135017070347386952) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 9298239962830412316700) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 105015977410568) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 111057654333448) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 9297942718657935556624) (lf 1826959) (lf 1826959)) (node (lf 6107521035) (lf 7379517380278345973806) (lf 6107521035) (lf 6107521035)) (node (lf 138554573168874) (lf 990873288056496148) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522875) (lf 9003074034455920082956) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 81370840236052) (lf 1106053)) (node (lf 12953329809) (lf 9297996761853464100880) (lf 12953329809) (lf 12953329809)) (node (lf 761925) (lf 9150593962542034059310) (lf 761925) (lf 761925)) (node (lf 7584211053) (lf 122609640030246) (lf 7584211053) (lf 7584211053))) (node (node (lf 702640716170477700) (lf 3506559) (lf 1098971775352242218) (lf 702640716170477700)) (node (lf 100617462112403) (lf 7084360455804573614104) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482323) (lf 8855301948771138011194) (lf 16443482323) (lf 16443482323)) (node (lf 2039929) (lf 1004413780731969604) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 878304193596047406) (lf 8707755023276515573828) (lf 10268876933)) (node (lf 102816351084699) (lf 8855220867485170778140) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 8043744299713359953998) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 76972793364488) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186389) (lf 1117024662070427760) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 963870381587218476) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 666609717040283660) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 990868890009780236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 9002893894868871446548) (lf 4630618117)) (node (lf 58827026554891) (lf 8265069165716397735952) (lf 58827026554891) (lf 58827026554891)) (node (lf 43435743043599) (lf 8855337974269622157364) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 945849386612178986) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 1098976173398753330) (lf 13892722831)) (node (lf 33538661834773) (lf 8264979098121896673304) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 9298167921729048674362) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615723) (lf 108858631249990) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 8707854105766852788298) (lf 14429642899)) (node (lf 68723570860061) (lf 9150422815860589019164) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304989) (lf 9150666042126304673878) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 97860293378056) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 6420169578360718196752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 981890277923356716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860028488) (lf 990868890009985036) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 846753699786588172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 846774590507466790) (lf 13745036271623)) (node (lf 11068532865973856059404) (lf 702645107706527768) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096335) (lf 9150422830154240180278) (lf 7584096335) (lf 7584096335)) (node (lf 13724936103172250566708) (lf 1099000916571226162) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 963877532842246168) (lf 111057654333496) (lf 3422724115)) (node (lf 1499191) (lf 9150485864056349065240) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 8265105220901695832128) (lf 16711950551) (lf 16711950551)) (node (lf 70926889558125) (lf 1004423677276291154) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87971199107220) (lf 1008913531800387648) (lf 87971199107220) (lf 87971199107220)) (node (lf 139100906021021) (lf 8855364982673246896156) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 111063492976714) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 891820483057057800) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 837748699420786704) (lf 1319063) (lf 1319063)) (node (lf 7047028807) (lf 1080981565829988396) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 105013293023252) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 8117450174931155845132) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11476787339) (lf 3473785) (lf 1062970465587003430) (lf 11476787339)) (node (lf 16174817455) (lf 900803493190008856) (lf 16174817455) (lf 16174817455)) (node (lf 50033618214931) (lf 9298086854736732602422) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 134155384815672) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 1008913529384468508) (lf 891816087292264508) (lf 29139004497941)) (node (lf 35737953542169) (lf 9150666008041444212760) (lf 35737953542169) (lf 35737953542169)) (node (lf 67626206978131) (lf 9298086864632337252424) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067049149) (lf 1099000919389798492) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 900815587817930796) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 111063492804616) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 1062970465587003400) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 7600869285471334072336) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 8264979110216524578862) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 1062954525352886292) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 1098959680723795988) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 7305757411287486660628) (lf 1138823)) (node (lf 319523) (lf 8265006115321614434320) (lf 319523) (lf 319523)) (node (lf 761869) (lf 7379517383576880857140) (lf 761869) (lf 761869)) (node (lf 13577380161132323242088) (lf 129755190755366) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798148) (lf 109964249595939) (lf 97863514652722) (lf 85771571798148)) (node (lf 133602810945683) (lf 9150395792063801491480) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810629) (lf 8043681238323460374586) (lf 1810629) (lf 1810629)) (node (lf 70926621024313) (lf 1004423676336767044) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12147990677) (lf 1008913530592428078) (lf 990899677141106756) (lf 12147990677)) (node (lf 9224227824150619963546) (lf 7379508363183486566428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 8855446074954330406990) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 882786895388639240) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 684626311150501904) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 1116992771199516716) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 801717705861644300) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 765688906225369100) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 8117477200926966628372) (lf 13221601413)) (node (lf 129205167022219) (lf 8265105194513416765456) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998051014) (lf 8855364995867386429492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 1062954526829281322) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 945859281344233528) (lf 13892706439)) (node (lf 64325524332597) (lf 7379562404179991855128) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430134471) (lf 7600959383852160712768) (lf 14430134471) (lf 14430134471)) (node (lf 16980599027) (lf 945866978798223434) (lf 16980599027) (lf 16980599027))) (node (node (lf 7896026202252887867526) (lf 1135014320695902262) (lf 9003074078436385194076) (lf 7896026202252887867526)) (node (lf 35738221912093) (lf 8265006121918684200988) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 9298167939321234718810) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 107756703383560) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615890572) (lf 7084252365015470014480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 1135012667535654956) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 76972794044428) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 990868890009927692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143286557491204) (lf 3441009) (lf 108856349229094) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 7084252369413516525592) (lf 61026049777679) (lf 61026049777679)) (node (lf 925769) (lf 8265006136212335362102) (lf 925769) (lf 925769)) (node (lf 16980549875) (lf 122608700391480) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 1116999920173121560) (lf 1062970465587003448) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 9150512885654113337368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843401) (lf 9298140903429819285568) (lf 1843401) (lf 1843401)) (node (lf 68726792364093) (lf 1062964968028889170) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107127827) (lf 927851487487967304) (lf 6107127827) (lf 6107127827)) (node (lf 139100905971869) (lf 8265123215508996046876) (lf 139100905971869) (lf 139100905971869)) (node (lf 827459) (lf 105013292728328) (lf 827459) (lf 827459)) (node (lf 8657838145) (lf 1098986069003108360) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 1008885487811002384) (lf 1269911) (lf 1269911)) (node (lf 4899512329) (lf 1080987063388209196) (lf 4899512329) (lf 4899512329)) (node (lf 7584194605) (lf 1004406080929234964) (lf 7584194605) (lf 7584194605)) (node (lf 3424567) (lf 891789699013197836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624500363) (lf 3219847) (lf 9002812842170206535722) (lf 13624500363)) (node (lf 1974417) (lf 1080947480969183256) (lf 1974417) (lf 1974417)) (node (lf 12470512453668770955282) (lf 8855419040162426601526) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896983) (lf 1004413780195098684) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182836931263069331474) (lf 107214061027372) (lf 8707773033276978577468) (lf 10182836931263069331474)) (node (lf 11511308765289750364184) (lf 819740897712635932) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 121510733439179) (lf 9150548940839411433544) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653501) (lf 134153237332072) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537051025429) (lf 1008923977362178134) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806208975238779568160) (lf 1135002771930857516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 122609640030216) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 6567707499954620760076) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 9297969740255699828752) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 8265006131814288850990) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110620845065368920025317422) (lf 1099000914557960212) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3547567) (lf 765693307493105684) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 846758100785922068) (lf 1597579)) (node (lf 1876149) (lf 7600959357463881646096) (lf 1876149) (lf 1876149)) (node (lf 7315431437) (lf 7084387492795500675124) (lf 7315431437) (lf 7315431437)) (node (lf 1990771) (lf 105014769418282) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 684626312694005776) (lf 9002857882564526833714) (lf 3154239499)) (node (lf 1089973376620331187) (lf 7600878297068635340824) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1613973) (lf 9298059835337991585850) (lf 1613973) (lf 1613973)) (node (lf 13872496543863466164280) (lf 1062957277017636932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 878307492533633076) (lf 9003074065242245660740) (lf 3691192343)) (node (lf 35738222026797) (lf 8855256896282189807644) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369885) (lf 9298239990318203011150) (lf 8389369885) (lf 8389369885)) (node (lf 974911) (lf 1062930883167813640) (lf 974911) (lf 974911))) (node (node (lf 103914654638221) (lf 7379382255796850196496) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369576645) (lf 927843783054671916) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755017) (lf 846753702135431180) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473693) (lf 8707628891700623392780) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 9002956945263654748180) (lf 1006706695)) (node (lf 128655344099466) (lf 8265123208911926280208) (lf 128655344099466) (lf 128655344099466)) (node (lf 8781650092016033906830) (lf 8855446060660679245876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 882810542271004722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973577) (lf 107212584615960) (lf 1098981670956531768) (lf 1140973577)) (node (lf 134702859460787) (lf 8855301930079440338968) (lf 134702859460787) (lf 134702859460787)) (node (lf 14430036119) (lf 8855337980866691924032) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 111057654505546) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 1008913531397734458) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723570810925) (lf 7600959364060951412764) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 9150666047623862812768) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 134148203675656) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 8043483056850111528976) (lf 221207) (lf 221207)) (node (lf 7896134315035445444742) (lf 1008916274136809516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 1062972117002059788) (lf 15906726091) (lf 15906726091)) (node (lf 3440941) (lf 7231970430594467725324) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2885787659) (lf 3178869) (lf 882808885621522470) (lf 2885787659)) (node (lf 11745452175) (lf 8855139800492854706200) (lf 11745452175) (lf 11745452175)) (node (lf 925713) (lf 7600959378354602573878) (lf 925713) (lf 925713)) (node (lf 16980582645) (lf 115461539381304) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 1099008059235991608) (lf 14161207443)) (node (lf 1107989974220161174) (lf 8855401009271242670104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1646745) (lf 9150666030031676768320) (lf 1646745) (lf 1646745)) (node (lf 114852675792889672121417788) (lf 1099000918718709842) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 1080973869248479267) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 8855446047466539712540) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 105014769303560) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 108858631045128) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 6862972500923845558288) (lf 1237135) (lf 1237135)) (node (lf 13490503876) (lf 1135039055815114796) (lf 13490503876) (lf 13490503876)) (node (lf 139104396091621) (lf 909808494965243924) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 8707854071681992327180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 93465468141610) (lf 24740957921293)) (node (lf 32439284441139) (lf 6862972505321892069400) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 9150593966940080570422) (lf 16309248211) (lf 16309248211)) (node (lf 16712130775) (lf 1004423675799896124) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 109964249595948) (lf 9003002003250161090620) (lf 86321931657363)) (node (lf 94905178124558541550665770) (lf 927827290380140572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 9150566955237920948296) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104127525053) (lf 1099008066416705644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 1008926176385433690) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 900818886352863276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 12818645000) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 7748299120674179547148) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 9150404794865009737744) (lf 6510092321) (lf 6510092321)) (node (lf 893003) (lf 8265042160611307880494) (lf 893003) (lf 893003)) (node (lf 16040943823) (lf 122607492284454) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 8117369114535909539860) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 882786895388934164) (lf 155655)) (node (lf 10805780625) (lf 8264979093723850162192) (lf 10805780625) (lf 10805780625)) (node (lf 7315628107) (lf 8855401021365870575662) (lf 7315628107) (lf 7315628107)) (node (lf 8855513644349823500462) (lf 122608700391462) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 3383707) (lf 7305793452179133595690) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 9150368770466037219352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007251) (lf 7379562422871689527354) (lf 2007251) (lf 2007251)) (node (lf 16577781943) (lf 891820484734795844) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339658901) (lf 131954482479148) (lf 7748524331441874059332) (lf 99516339658901)) (node (lf 138001394393267) (lf 1134992876326191132) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 9150666034429723279432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 882782497342062600) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 1117015865977405536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 837769590141796396) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 134153237331976) (lf 2007269) (lf 2007269)) (node (lf 3326217) (lf 765688905285812236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 8117450179329202356244) (lf 1409359877)) (node (lf 1400875) (lf 9150485859658302554128) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9150449850652492824628) (lf 7449731143) (lf 7449731143)) (node (lf 8255332403) (lf 909820589593149482) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 8707854092572713254962) (lf 9731956875)) (node (lf 33538930286643) (lf 9297978751853001097240) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269451923604) (lf 9150566947541339553850) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140754200477940) (lf 1099000917779185732) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282175639) (lf 878307492667850806) (lf 8707854103567829532742) (lf 12282175639)) (node (lf 68723570860085) (lf 7600896313666168111132) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 8855446079352376918102) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 891806189405683720) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 9150269686876188377104) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687899719) (lf 900825483422728236) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960349040712) (lf 909804096918732812) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440927) (lf 801717706465624076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 9003074038853966594068) (lf 13355835527)) (node (lf 59927477723149) (lf 9150666003643397701648) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510207049) (lf 7084387493895012302902) (lf 6510207049) (lf 6510207049)) (node (lf 13724936103172250681396) (lf 105015306682418) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1204243) (lf 878307490654584856) (lf 1062957271447273528) (lf 1204243)) (node (lf 16443220149) (lf 8043681219631762702360) (lf 16443220149) (lf 16443220149)) (node (lf 2040023) (lf 9150512907644345892928) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 1098989367538212938) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 927848738507571264) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139101174472891) (lf 9150485866255372320796) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 14965792806) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 103361072824328) (lf 8658067553) (lf 8658067553))) (node (node (lf 516111) (lf 783705503087034384) (lf 516111) (lf 516111)) (node (lf 4899528773) (lf 1080977167783411756) (lf 4899528773) (lf 4899528773)) (node (lf 16846250155) (lf 122605478920212) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 9002857861673805905932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3408249) (lf 107759119400998) (lf 10403029131)) (node (lf 1433745) (lf 819738698689380376) (lf 1433745) (lf 1433745)) (node (lf 12396716473472877395984) (lf 8265069186607118663734) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16980549861) (lf 129755190755384) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 927848736091652124) (lf 882808888037507132) (lf 1220629)) (node (lf 35737953558553) (lf 8855446045267516456984) (lf 35737953558553) (lf 35737953558553)) (node (lf 1117015867253129368) (lf 8265069196502723313736) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105067245757) (lf 1062972122370768988) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 9298275991627431346204) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 107764957872136) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 990907372917112840) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 6715425569931664982032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 8855256906177794457646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 1004423673115541524) (lf 138554371817700) (lf 138554371817700)) (node (lf 3350935) (lf 846758097832951828) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1062930883168108564) (lf 1138821)) (node (lf 15100813457) (lf 7379562399781945344016) (lf 15100813457) (lf 15100813457)) (node (lf 892997) (lf 9150666020136072118318) (lf 892997) (lf 892997)) (node (lf 7584211049) (lf 122610311200806) (lf 7584211049) (lf 7584211049))) (node (node (lf 79174300680324) (lf 3539327) (lf 9003074050948594499626) (lf 79174300680324)) (node (lf 133602945179827) (lf 7379508360984463310872) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443400389) (lf 9150449853951027707962) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393785) (lf 945863686705791044) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12147957909) (lf 900827139535339566) (lf 9002902928456405270596) (lf 12147957909)) (node (lf 7010609527555859234970) (lf 9150368772665060474908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 8265105228598277226574) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 1062926485121237000) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 1135039060579942512) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 981884780365135916) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1004384090159480844) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 76972793577484) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 7748524305053594992660) (lf 4630683653)) (node (lf 102816082649227) (lf 8855364976076177129488) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 9150485879449511854132) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 990896932791222314) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 9003074055346641010738) (lf 11745222795)) (node (lf 64325524299827) (lf 8855274908481676066840) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248672278) (lf 9150666026733141884986) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 1062958370959122502) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 981891933365026870) (lf 1062960569982451786) (lf 12282159239)) (node (lf 35738221977645) (lf 9297996768450533867548) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 9298239994716249522262) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 1062947375842476040) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 6641530507245635469328) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 1008911876090232876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 990868890211549196) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 882782497342423052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209159) (lf 3211631) (lf 1062947375842476070) (lf 40133852209159)) (node (lf 1351139265865949196) (lf 6641530511643681980440) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 6510206993) (lf 7379562420672666271798) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028083) (lf 105015977410616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 981891931351760920) (lf 1062960569982206008) (lf 5570207763)) (node (lf 31339772796967) (lf 9298059816646293913624) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101255833) (lf 8855401031261475225664) (lf 15101255833) (lf 15101255833)) (node (lf 68727329366109) (lf 115461539561554) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 106115557138589) (lf 9150512887853136592924) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564941984) (lf 12818645087) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 990899676335603720) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 864770297587662864) (lf 1319055) (lf 1319055)) (node (lf 4899528713) (lf 1008926169741606956) (lf 4899528713) (lf 4899528713)) (node (lf 62129722712109) (lf 122605479067668) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309875) (lf 882782499758440460) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 129749620686886) (lf 13624270987)) (node (lf 16174669969) (lf 927825091356885016) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668972421186) (lf 8043744286519220420662) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 882810542942093372) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029701) (lf 1080971123422527516) (lf 8707755018878469062716) (lf 29138736029701)) (node (lf 66524816023605) (lf 9298239960631389061144) (lf 66524816023605) (lf 66524816023605)) (node (lf 67626072694811) (lf 8043744296414825070664) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719085) (lf 129755190755432) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 1117005970372755534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 963865983540641836) (lf 1564855) (lf 1564855)) (node (lf 1089999768121016514) (lf 111057050353672) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3195139) (lf 129749620686856) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 8264952072126085890064) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 8855274920576303972398) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960527) (lf 1062972117538930708) (lf 7449960527) (lf 7449960527)) (node (lf 3473729) (lf 6567806583544469602324) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 7453331363877431509012) (lf 1204359)) (node (lf 352291) (lf 8855301925681393827856) (lf 352291) (lf 352291)) (node (lf 892941) (lf 8264961099116549947444) (lf 892941) (lf 892941)) (node (lf 16175194349) (lf 129757338239014) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 113262784528419) (lf 1062947375842525234) (lf 1171471)) (node (lf 102816619585683) (lf 6863008534118911098904) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007261) (lf 8265042167208377647162) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259515496) (lf 107764958167108) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6641530511650192507012) (lf 1080971124630487086) (lf 8707854102468317904964) (lf 6641530511650192507012)) (node (lf 9224227823600260169882) (lf 8264952078723155656732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402717) (lf 9150593980134220103758) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 891794094777597960) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 6641512492847125954576) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1135007169977434156) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 105012756152332) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 6936741460621285212172) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1220741) (lf 3514795) (lf 8707773011286746021908) (lf 1220741)) (node (lf 102266259726474) (lf 8855401004873196158992) (lf 102266259726474) (lf 102266259726474)) (node (lf 999912930287337614) (lf 8265105214304626065460) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 1062972119015325738) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 1116999919636250640) (lf 990895278289027128) (lf 13892968591)) (node (lf 64325255864341) (lf 7600923333064909127704) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 7896107289032050409536) (lf 16577650899) (lf 16577650899)) (node (lf 16980599019) (lf 1004418179181199434) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 927848738104918074) (lf 1099008059235991656) (lf 1253401)) (node (lf 68723839311917) (lf 8855301932278463594524) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 9150666044325327929434) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 120952453529608) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 7379400270195359711248) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 927851479636181036) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 122604942589964) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 76972793724940) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143287027277830) (lf 3457393) (lf 6979780646) (lf 9740205143287027277830)) (node (lf 11142328850567594852390) (lf 7379400274593406222360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 598033) (lf 8855301946572114755638) (lf 598033) (lf 598033)) (node (lf 139104664576181) (lf 108858027065400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 1135014318682636312) (lf 1098999263142838328) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9298086838244058185752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2040033) (lf 8855446067257749012544) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658419804) (lf 1062972121699680338) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644171) (lf 963880284506996808) (lf 3959644171) (lf 3959644171)) (node (lf 864795044787683484) (lf 8855419025868775440412) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 942183) (lf 122605478772744) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 909835981346619400) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1080943082922672144) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 1117015860944044076) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 882810540257738772) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 8117477196528920117260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7453250302387237781643) (lf 3375485) (lf 846770192461004842) (lf 7453250302387237781643)) (node (lf 16174817425) (lf 1116976278525018136) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020456222074355730) (lf 9150566945342316298294) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 945860937725395004) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 100060054863916) (lf 8707809062073997606972) (lf 10182836929063844724740)) (node (lf 1531963) (lf 837755296490553372) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 9298122893429356281928) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 134148204068959) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237069845) (lf 1080981571400237142) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601592) (lf 819754091852234796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 120952453586952) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 666609714423037964) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 7084369458605781860368) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 8855301942174068244526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 105014769303590) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 9002776801278559600660) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 8707709960891962720276) (lf 1597587)) (node (lf 1876101) (lf 7896107262643771342864) (lf 1876101) (lf 1876101)) (node (lf 7315628045) (lf 9297996781644673400884) (lf 7315628045) (lf 7315628045)) (node (lf 7852679251) (lf 122606955462698) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 878285499884830736) (lf 882803390479368242) (lf 5301723147)) (node (lf 1089971177462849682) (lf 8043600154838469885976) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 2007189) (lf 8265069188806141919290) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259417144) (lf 1062957271447494724) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 900827139937992756) (lf 8117477228414757322822) (lf 5838675991)) (node (lf 35738222026781) (lf 9150404801462079504412) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305051) (lf 8265123247394833252438) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 1098959680723648520) (lf 909407) (lf 909407))) (node (node (lf 121506840682637) (lf 7600743184681767469072) (lf 121506840682637) (lf 121506840682637)) (node (lf 13490495621) (lf 1008908577555300396) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642341) (lf 882810539720867852) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 9002776796880513089548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 8707854076080038838292) (lf 2617319431)) (node (lf 1053944579064422538) (lf 9298140877041540218896) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 647241) (lf 9150593965840568942644) (lf 647241) (lf 647241)) (node (lf 2007157) (lf 882803389875388466) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 878297595049787416) (lf 891820483057057848) (lf 1140957193)) (node (lf 12148170901) (lf 9150449835259330035736) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 9150485886046581620800) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 122609103339594) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338296188949) (lf 1080971125435793466) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570810909) (lf 7896107269240841109532) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 9298240000213807661152) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 882808885621522440) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 8264843985735028801552) (lf 221199) (lf 221199)) (node (lf 8486430125394151096454) (lf 1080973869248479276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 1098983321835044876) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 7453331359479384997900) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033271307) (lf 3195253) (lf 990895278289027110) (lf 5033271307)) (node (lf 16040452267) (lf 9150287705672744402968) (lf 16040452267) (lf 16040452267)) (node (lf 7584096329) (lf 8265042165009354391606) (lf 7584096329) (lf 7584096329)) (node (lf 139104933028021) (lf 122609640030264) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 7305793462074738245692) (lf 12013756563)) (node (lf 135252682399894) (lf 9150548914451132366872) (lf 135252682399894) (lf 135252682399894)) (node (lf 2039961) (lf 9298239982621621616704) (lf 2039961) (lf 2039961)) (node (lf 114852565098911132447113276) (lf 120959097700444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537361547) (lf 1080973869248479299) (lf 10537361547) (lf 10537361547)) (node (lf 1135011022429913244) (lf 9150593952646429409308) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990885) (lf 105015306240008) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 1062958370958917640) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 8264925050528321617936) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1135043453861691436) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 1004413777510744084) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 9003001976861882023948) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1946296333) (lf 3473789) (lf 1062942977796014122) (lf 1946296333)) (node (lf 32439150206995) (lf 7084333434206809341976) (lf 32439150206995) (lf 32439150206995)) (node (lf 14698569875) (lf 9298167919530025418806) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 105015977771068) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 113262784528428) (lf 1062952873401057340) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 963856087935975452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 9298140907827865796680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 666609712007053320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569877) (lf 1080983770423492698) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559201) (lf 963869282075574316) (lf 12953559201) (lf 12953559201)) (node (lf 16443613413) (lf 6980100104) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8117234002149041668108) (lf 3178761) (lf 3178761))) (node (node (lf 10805813401) (lf 9297978747454954586128) (lf 10805813401) (lf 10805813401)) (node (lf 614413) (lf 8855337970971087274030) (lf 614413) (lf 614413)) (node (lf 16040943791) (lf 12818251814) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 801722104512135188) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p30116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21643df482190d62082430c87b10f11f7643d87dc8f7721ec3dd483f910e20fa3bdc8870ef520964438824903b221c40e47db910e1f6a3e9c8870fa5214642888608beb21d42fa481190ea204241dc87310751dae439876a902721cc4094721911e1c82427c8890e41210e44687209083222c390483f910a1c822fac84f0be9156641f8558907b20f42ac483b907615623d6c8430ab11eae420855883931eac0e447a98f5207223d3c7ad03911e8e3d381c88ef71e8c0e4400b8ef6002a3bbc77700151dce3b9800a8edf1dbc005476b8ed6002a17dc36505f50bfe1b282fe86030d9418044f18a7213c2257c53b095d12ce29d84b2896314ec2584475871a11d22a4c5370a9148262a09208a40707f490151fb86da47ea8b9c54122e547761b591dca3bf0db48ef51978eaa465a8d4c39323510fc61c983f0a35b18ec8d6519d872646728c9c3652325467e1c9919ea2ff0e3c8bf519b8a82466a8a7c529229d098e1b88262887b151421e43a1871e0e8227fc54109fd0fde1c983f687df0e4c1f744378a8a10da21ac545086910ee2a2843a85b70dbc16d42df86de0b7a18bc36d062d0c461b68310861f0db41874481872a12021e0c391078113062a184c085b30dbc16c42dd86de0b721e1c39107850efe1c883be87770e441dd43bd87220ef21f9c39307e50fd61c983f487070dac1c145078a82141a281c5410a0514062a085008a0b1504282514b8726452a2a7c53f0a9d46161b79184a43b051490dc8330f2b21ac3ca50499f12416412290488f4b1e940e45219805e0e6a90bc5650cd9208e41b88228fab21ac3ea52158c920e6c3fe8862a42703348f8521184ba483e036823aa41b1e3c431520b8bb617742b7520982d645ca903c6bb0d6a0a8a902c0b3015e00821cdc3870735480e29b87550a91480635c85290e0547fe0f7831f02a2061a3d0c7f50f4147860fe91e0a3fb081c0a651fb8d760c428fcc5f90bee15ba8fbc36f024e0b628fac83310d321ac43451f38e4a1cb437f51f1870e00bc07b91c1073547be5d18b39165a0c7458251ed957e2ac418e8a76a3c314dc3aa8549233231625d1d1e117660c7c5d1431386da0c4a8f5c1cb03aa05328f4c1d303c205328f3d1e303fe07540d751e585460084117816906290a1e10c8286a3c707fc0a651e186520cd464751df8d760c4a8c7c759231d47763ae8382a3b7163c02085a923b30154425c84b0f0b20b43c251d786d608241a88382862b0db418a51d586da1aec18a51d38b9201d411e51d18e86191436d51cf8b0e0b0411051cd8aee16a260dc6030bfe15ba609cc1318363f342018fdc9837304c60d84011fa1309e1eb85770735306e2038c139fb23f5c20c8fca952b105420883ff22212a2654c8a89152a304c1798c1a952b0b9c1758c2695132a6454a8a8905d22a328e5c037022d47262048405222d471e1b6862d0c620c423fec82d0ff947162c3866c8f1f20b43c751c3806608828e0c7ff0f231f9c3c846c78ac6159436351bf8e5e1cc41d98434887314fc0568438a37b0dac3b48211070546ee3b4854ea3731d7438251b78bda0da404c825886f71d1c1b181fd066e0dea8dac74906f11f2643987c8a36717542e88bd8a363081c8d7c0ad018946b6071848085ab0d9c16a51ab8f021fe28cbc363232d0fc603583f0a353058c0af83f0a34f150c096802102ba079a3e1c8870f8546960e881e30189468e418879b90f61e6a8d0c6b70d6a15ba04ac5c10c0d0246048800f0129467e03583f2a2d3151405b9168a33b01ac1fa519b8d7a11f428151998fe220d641b8834a32f07f41be51958062034c01051938d66056c17f519186da1b0c8c7c5f70e7d46362a0836d0d8a1cfa8b7c65d0e0506d631d80e3053d06ce0d981cb0369211e15880cd01f11e0643a87808ee31fe43b8884722dd462e35d873ea3131d6437f51878da2192a3bac77510c2192a8c2c68902660b728c1c0cf01f146060f881c90a921e8c443882e8f1b21443c6517f806a0e828bec11f0ce245ee0a391798d3e45de3cb883710dd45d63e9888710c945ce35c8502a2e301a4045485f8726172403a83f28ef315d43c087850ee21de442f884b0c9245be2ab85a8a2db0b1c15d900281a7035406981e6a2d71f24439885ca2c316a43d7d1610f5d45a630284388e131514302843c8e0f1c1c3918708a2cf01240105165824e05323dbc54508711df63be87b6900f1ed44168806901721cc405515b859220062c382208edb1db44004005800a000c157915aa2c720048b0c87310891f6609481e685eb1f6417a48178eea205a8afc58f075d45763b88846a2b70be431082888f9b1dd43e648038ee2200a8acc6931fa51ec643a87b0a2af21cc3d745e98b2216a2098c201011206b2096c12d026200822f2c5e90aba17928aac12f025600828a9c541015a02a4010847f0a0614042e283f2a2a304940918020a29f1ae40b18502838f071c0df86b106021b743ed888710ed31661b1837a9533453c62c82f105ca2a6262cd14f18b20b8c55f514f85de0b841768aa4a29b07340ea81b0a297057c0b183f4a2931ca43938391072610f28a3d147219e107486051478816101486351458e561c8c0b08312a28742e430890baa283340422d8a24a27f114c22b843f145944f617682ef11a944ee22a84590886339a89cc1fd06f1) (ReplayFast.packedGroup 6 0x5b43628502a2db1d1c8b652fb814e02a401052f982a21ac417f486b842221aa97bc3410452499a97ac51b03114bbe08f8671095d493628e924c94df1134537524d865a49323ebc7d7107146560349194a3674bbc8d98bd4a5e707c40a9850f2347468c2a452bb83e24aea978c2eb023a0b5e33982d6a5df46cc2ec8d3ea5db04cc26052eb8a1a2982974c1f7028d4446338869a971b047408f8b8c81c3304c43a9111083a44b206ec0e101ba079a973c5d50ba22f7a971c5170a32142c5ad52e194f2174453a52d18baa2bba965c161069206aa962c1f506661d241768378a3774b148dd8a42a58b116c9624c438e921abc2888c42a50b0db40b081e6a44f148c2a75083816a17ec9424e2f82c20c5269bc05124f91c3e297870f257e1c3c29782012596263469e8bdb25c21514056826704e2303c9728cdd00f2022404381fd251a49ec6578229063a4b449138d370fd614a40b187bb049a104c717908303ce0d548a89155151241ea965c26708b214bc5eb92e3015a1c3c9728079010e175413892cb24f64a3611d85fd25194b9610091aea5c714bc9718d178886345a971c45925c314bc38792df9a7a110468d4a31946234f4523844f1a3528c6518846508a2345a518ca43089a28c296ec605016e10ea952c12125494b6e18e822924914b6615f926ca5af129438152d586024b3c62c52d383fa4b46114831d0d66056c9138301259f1f743f552cd80d24b22965ccd91a7a2f5c60692c719554b262df823aa58f17b418e8229049a1ee43df87c30fde09640dc922a8e1f09d4387527b869a49ea505c1fd244d1c3e38792c7141646ee2208a3094171c3c13992c7143209a43ac85fb1416186a8afc7db0601282e2fd89e313b2176c8af8a0b04520c748dd52458d664912963c45b0e1d457e35d834d22bd1c3e297827304d2290c66c870f258b111468b470f8a5e303404c81f917ae1d642fd861b0b9a176c04092c50e1e32ac35d915f82c24754908915f04751c3e114831d0e1d4b1618c834d195608a4387c24d0f721efc3e187ef04b21c3c62c52c38882116c2298a1ca57f4afc5218459148d4b060b091dea57f116c22e8d3ca57b0b844fe521183ae484418a52bb82a21acc287929986024a640c452b9807e089295bc6af0db94ad628b851d16bd4ace09582d8a56309f417f52af81ae0a6a8b6c54922da1b6a956c481094d071e11481c6a55711e43968502a5530e541c98500a54f05840d752a58cee0b52951c16b0a094a863918727253f141494ec1d70f6d4a6e9258188a5331e7c3f1524d82a21ac49268188a52f075c2825295a2ba20f2932c20524c9497692e837ca52745b42a45291866a4a0a947c7950fda0df2946c5c90f6d4a2e2cb83c0a393083c3ad91c8a49f08ec11b85c9249d4a2613a85e4a50f160c1105285876e10ea91dc2050eca48ea941cc5903121e7c3f852818112469a3b9c7cd0ee549fe0ae815f004149f608e8146a4f705848ea527982ba040c0d752778e4a1cb43825275a402124c0d752738d021cfa938c6350e7d49be2f98258a4db00dc110526b8d860c52934c151063e062291ec3392479495e1969256a4cf05443588300a4cb1d942a752358b7e08e23ecc5430fb1310e62c86dd187f21843f54105820a03f40104c2f84520c02297c75b0a5d27ce9328c3f185e310c13a89f308ae48d2617d265187e135422a8c2ea4cb1164621827508b627ca931c1dd0299498635983e109e5497e1bc925d8f2e051a92dd15505bd49663628506a4af054428d81f110621e6c03f8188a4ab049c16e52538abe0a7a928c0310119493e0b68504a49b1b74925c7a1110549260ad86b30601491e32a86fea48b056c2794297852e0b62921c12705bd49061da856ea47f047c0a3523d8e92316291dc52d0a9d48e60b18504a46f075c062523589aa30ba919c1530a2a48c635784f2a36b214c3e187db236a09620e3c6b10dba071c43b87c304b148be0b686c50a0948b60f7922b8ea631628ddc1fd0eaa31643f587bb0492105c125452f8a5e46ea914cc59049e1efc3f752278eaa31628d1d1a3031148963b5878901ed488e0a88188a44301ac049521f8d72141242dc7f310b5476e107854ea39314ac2a751bb840a153a3cbc7970fe146d60df8300a31f14b40d6425b8be6096a8c0c8170ff545be35784f0a2db218441847fd90c21b723d5c7fd0f55457e03a87b6a2a71ddc3d551398392210a613c5fb0875223e2be9214911b17ec30d488b8e8e222628d8548910f038c31d82a0910b029c8a9487b8a6e460243cc3d123b521d620591c890e700a461346b78d6e463a435c53f237521661b191b4908f0e248af4837805e211a416c75722dd20a6162916c85070864141437d86c60df212cc36904b10f9e1c583e687570e241d543b187120ec216bc36705ad089610a822484470854111425b86d2096a17ec36505f9095e1b4825685130864144428584320a123fac36322710de61b1837886ef0d8c1bb437586c60dd2239c38d08e50eb61c483ac875f0e241d7446f871a11ba23bc38d08ed11c61c6847089e714e427947a78fea1e9a3f9c7f50fe51f963fa87e48faf1fd43eb41c9906e07223cfc8370f3d1f9e41b88288f2f20dc3cb400b8fce002a3c3c7e70f0d1f463f387d08eef20b43bb4819905a206242bc85910ad1f1e42c87c68f7f)) (q (ReplayFast.packedGroup 6 0x155c143422d86da0dbc1168d5985360a74008855f044108b66dc82bb054a08b49b78d59100208542078d9f1d1e39bc6c8838d0c3e461c710885d0b6a20ec2c88e969b730a945d18d9b26de4cb46f88e6b1db236e477a422d9746366c9b7822d265a37c46df8ef91dea3b6498e82a51cd636e66c38d7387a605048f84ba386da0dbc9b6422d9b364dbc6ac836d0e561ce41b5863f1d3a08b46f68db91da600bc067861f1cce0adc6b982bb1d021a9c5d18eee9ae70db41b7829d0abe470a116cd9b26de08b46b98d969b370db41b782bf255d35ce1b6836b1ae60aec98c83589ae707440ec8d9b035618fc1b6872b0e720dac6d986a70d2647ba116d3170b06356498e92d9054a0aec1168dc91c56387401780cf1ae603dc0a08d5c9ae7033c30f8789102611d42748e0307f23892116cd731b9a3974017861f019e0e1c40082151cca358c2c88873007e1fdc8ab876b107608b41114d73a63a0a946f08dd31cee033c73f8d651ae60f5c8f84ba38d262e8c324920d01f1378698e82a50c7e077c39581d10e721a9c0a68de11d9e37a46be80cf02820f548f84de186da0dac34991ed1ae637846aa861f00520f5c90a4d738d2600bc0a08d730c3e0f4c90a4e9d8c7e077c1b6872b03a21ce41b58d9f1d3a160c98e92d90576375c7378e531d2e1a9c6b3814d0d2605048f6536fa6de15d42be8e96a6df0db41b7932d0aee3bd49b6c63105820a72996c27b265a0b04751536b8022006c0475369802a023a76cc0c71db14d9e008801b0125461e30f9186a6cb157c2b485e6a6c71a4c324532b87b2163c020932aa6bf163c308935ea6c30dc41b58278a6bf0f342d3535d80a64d6e42585a6a6b34d6401480251b3d4d666b3802d1aa54d5e2c785a6a6ab313c1758cbe9db3033c1b6836f1ab20a8c3188ed8a6a702ec046535180ba017c71093291d1146ae014839b2356014a9a7c0cd1b994d362418504a6971fdc1cd53498eea20129a3c0290ffe1fe43c3915d00aa0bac8e653458d1a2a229a1c2eb05e62e229a0c5630bcd4cfe2b185dea67b18242f1533b8ab6158c2f153398b4e18242f25337823e444499ad17702894cce34989f2a66315a4336532f8082050402a532d86da0dbc751931f1c794cae423805308a2169a994c36d06e24c9e2e48075047d4c962da883aa647205c40253218a7a02940e4531593320ba44cd52c3892a153a70cd2c3227e339c2228a229c2b1ccc0ec848f0942140a708c73303b2121424a85029c0716f48ce4dff802a02326fdc031034a48821d5c58f075537de27a919c9b8b0cb45cc4d5986da0dbc57ac0e30c760a8a543c5bd0bbd29fe66e82eb18ad200657a8d911bee37fc400836d0e560dbc39c836b1c2229fc6e282c9057e0b1470c86a71bf6380c34991ef05f231340838c8f05ce47b253fcaf51b2237dc6ff880103be0db40e8836f06d6039c53f8a8705820b1c6fd8e0305f235640a68141152e29a4174833723da197c5594a8781ce384457a8d911bee37fc0ef836d0e56074439c83711c321a9c3498d59029a05045438a7704522ac253fc0e715ea36446fb8dff03be0db40e8837106d635640a68141155229fc1148a6a9b230db41b8931295eb37fc40081df0e56074439c836b15ea0b141638dc51c32364470886a70d2635640a68141157d36467088d9110022bd41628dc500560b1c70c82bb1bf637fc152857526292bd66c88dff10020db40e881d906de0dac7018e1526420b246e281ab02f62bd457b8af905d20c848f7865f160d4c866c88e031c2a37fc1b6872b03a207641b7873906d64c846e281ab02f62bd457c82e90d4e47ba990ce191b2238546ff88010e561ce470886a70d260db41b591ef2642041c53b4e15848e090470a532186de0dac98dcbb305ce2e5270ace151bee4c5e1b6837124694c5631080cd262a0a1c3e787c90f1e217407b82f30c914c5617482e7151b03dc9068648951716248e148019002371498a8e032642077c1b681d106d635640a68dff02822a34545831d14c94c56400931703be0db439581d103b20dbc39c836b262a4c6c0a68dff06ae2a240d686fb0d4d4c6e399836d0e560dac8e183570b0e06a437f531786da0dac98d835926364c746c88dc506da07440ec836b1c0606ac0bd931726430db41b79320a63737141b6836f2632380c98d932185720ab470c8dfb263f18c414e531ba63a36446e293191c0605ec0e881d903560dac98d8b12a6334c741b681d103b20dac37e9318a6374c741b681d103b2380c98d81ab16220c74579531d8b06470a98dc36d063e0cd45bc4801806e20049438e1490034c6c4008e1906de0db49578dfb0e661cac1b585cd263a380c38082af0da230a458c831f183d4c7698d836d06d60d5a98dc80106de0db49578dfb006e1ccc395837106d608842ae8583047238546fb931b034e1bfc1ac531b8b9a3864399836d0e56380c38082af0da20be460f4801806e200298cc1ad06ad4c5e5898b1106422c6298ac36d06d60d62989c069046d0ec61e8858f00820ec2988cc15151e0b9c610530f8c421922986c33310b14c2e1b286b1107d4c26984930b19ce1144511530b88ca113450e5309944a33a42278d00a4e318e4938530780fe07b40c453058eca476a981c6550cce306a2acc8170ab14c06338811f0961459e0f380dd22cd4bfe1d183dca5fb) (ReplayFast.packedGroup 6 0x101c6e38d8f1c11368e0a085910aa2155c6b980f7274e1e3c24d886326c6386a6c7c5910aa2162c2a18545077637f46ad83c507b603340a091f1274d101e07384069877455c3bf4bd3807e16a43d78222905701a411d47318f0e2022324c49f01b112862c0917e891b15042a283f086bf101c06cc4ab01b20d7c324848d1bde12846ed85410a8a0fc42018dde891b12846ed93af0aee12346f1838d0b0e371c98e86f7058217942f38dcb0c1216bc10c8629252a169a324c4ab080e0d7c06c87290e6e1a9c2a0854507e2377c3248def092a100c6ed46499bea373c34985751b8e00cc98e82a50e6206a416593a11bc6187c29885e50c12169632493970b491cc639887290a7e074c0ed85410a66024c37e80691baa0e0c18a91ee880f126406c435f81b220ac24c8d8e8593085c2b9932481b31cc439482c9080e4e7420382c9105603641af8db11b7a1b3c9cc8dc286bf078439b82df006e1ca40e9915b1876157c5e98037058a0d7a61dc0370e52074c8ad926d058a2f4e1c18bd31dfa3bb436a8e8497a730ec36786d31b7a2f4c7414c3b9b623b9c3688e7d17a70b140d1836081b3101c01b82c9105612ac394873722b61a9c06c8eed1cc61a4c73181e10e6e0b7c7078c85059e391406b82bf24a64b6206cc737006e078406c82c524da157c2c482df06be36f420c8da286bf1cc40ed81a306c20d7c138925122e2006c5adc29f062d03663948737006e456c35384ab1dae2d6c5e980d91c3e30ec73c8edd27663a8261dc5410a8a13ac61d83f11ce930ee255873b0e524b5c77e8ec91de630ec71c52d78d263a8615a811513e5387e7288e5f1c3e13ac72d40d981b204542af926c9c3f39a4255873b0e523bcc70f8c3b8c36090c3088bdc97a7074c39483830a822f4c69d8cd51d423944197811518753a860f087370a820ba416f8c7896b7074c3948383006e456c2a08ea125ae2d6c69d8cd5066a4d2c72852d79d42074c3948383006e456c96b8e691ca2090c70f93b780d2024a96bc53f25ae143c66d8d41066a4d2e3498e84a5af078439b8b3b16ce0ba416f8b209daf14fc0e981db0a82370c6cc81b10d26350469d850f16cd3ac61768de7828a1e5c1bc4407859220ac2a085451b1e37bc6f383f1080e377a69ccd3916c93a8629f8541276e2c1a71bc11501210b2641587310e524e2c750938f1d6236a498e82c90e0638da758d38f0e621ca41fd83f91b623a5498e92d71c6d3a866f383fb1bbd392e13a80909c6f04549448090905720ac9c58e371c963a8424a841d1bb53a867258e37083e379a725ce370932127420e841f1d2938de2558def1c6e15dc2ba93bd1d4138de255882b1bde122476b8ef31c6e3ac49dd85410a8a0fbc2d7855d093a3a84016934b071a085c41d862925b2392a9dec4a51df94eee2c88e16a773006c08b4eb1878a4e7c75883c9093a3a8269ccd390a1e34fa9dbcbd90a1e2f4a9dac0d7022d4d1e21183ae9dc70f5c9a3482b9056126477153b39dba1a4c72f53b183fa1d541be91992405499e01f92669dc7377c771882aa75f0f5c6ab53ad8f3620c42a44ee3892a10146ed482b9dc620aa6e3c5911b8d3b8e24e8ee30836102474653a78b22381a933c0bf235503662a1854101b1483606b82a09dc73aec24e84051d293afe2c88e0e9b6f16fc2f0482b9bce10246ef48278b0e0b1c11042c38c62035c16182a08fcb1a5c4348840875f01142c983ae89e3187c9069182895712ac27893a71b6d13c62a0854507e23afc1fd84951dc510b62a091830c9605c4216400b8c421e442be8387056220dc066864b0c9207ac0a9862705120a1c28a84f1065a0474413882b0faa1f943d392f10016499a090c53f0a8614d42a085451a3e344c09092ef013e20843d1521d823e07dc3a3921d0a914eae34684e69d3700fc3b547758eea1fea255ce9b09560fe475f53418ab64d029d4c4dd22fd4e9e25583ff1d7d4e962b2829e895715042a284ab07e236da779c5410a8a01d42e483f6895b18c415044ab89564e2c77944ab883a3a6c24a841f1dc510b63648532885712b4255842d085644e2051c45915a5027e04f80a30ed54e8e2c391c2a743150c2a09392a73f150c2a0854507760ef42b1801507ed4e769cc86fea73719ac381520da41a192a975d2eb27362b8428d8ae4a737143c28a8aeaa4df02949375399806e456a06cc0d909014e5e4288848a72b035c8e55393872a46b29c8c58324d94e3e2c1938d858a49b29c5c5410a8a4e262de83eea70f1d1c37053858ce2047c3a782f306fa1fb43ca882110d2051c9c1c4b107a21a7a9c0c6c502da0c52313c6270d620a229bfc34b23bd4bae52c92eb14b5462e3ac918aa46f072c91b537d8a4a179a72ec04504451f3e72e88190f9d4dee39a861aa6f31ae427f53778b7e179a9bac5bf0bc54dce342856ea6e316f41f9536f8b920fd29b6c591007e088a996c58f07a201041d7531988ea4c8c42352af8d761c02941c591257147b61ec86110b4d19a633487009df31a249764ed986f23b4e6f8869a9d9f48f43bd87e89d3b07bc9414e77859e399a72ec0d10c5211d2421d321108538ae2de85e69c4b0c845bd4df18fe621c23d6c2890fa21eb26f6c1f506f937863a7869b10e21fcc1be4dd38e9e0df2021c3391749002e10a80610086002a6e4c4eb08e936fe3be87fe9b73))) (q (q (ReplayFast.packedGroup 6 0xbf2a0cc33705e62162a0bd41705e60bbc532541794d60bc45bd541586722c02a09c861256d50462949238a81f4cd434d540d80fe2beaa05c28b23094e1e2418506a52707ac3a1851b25264e1aa04c6fd10d51cc63988052a80f0bcc1738c80896319dc25854058a360ce43fa54038a621c0aa00c11f27f14ffe145937ea7fb021428c9222a7f7047416a476f80a61e043b7522383e20ca491153f9874a19c425853f790c2219a9fac11d02894fce2908504987f216461f92b6a7e3034c09a53ef8892330a9f6c67305d61a7a9f5c0ad00ce01ac70293bb086d451e8a38fb91f5e100c7d953e98daa1b4486b53e788f2139a8bbc14722ee1a6a099c13305bd4f9622f89d4a7c70f547b751299ede44641e59128a7c30d343824e5d8b2639729d9c0df27654f7e19c8858a537054c94d92b68cd31cbc3938668a7bb06f40c353db8faa0b529eccc3513e2113c61e53d789ce120c26053d593ee0b944f453d3997a31841738acaa7a34f449e9899705ca26629e9c2eb05e2279a9e8c9fd13e60b8c4d353cfa79e27cc60c82eb15254f3e9e782f105ca2a8a9e7cc8105c62bb29e6cabd05e233729e5cb370016334a9e4d0d91e760f5c863525f83ea497a9cfc067273d4f1e66b8441198945e60b683169a6f19cc8bc8d368f5f16449b687af0b4d4f16517844114814f0e662844f19ad4f060fa93bf86f24ef66f8869ea6431cbc39393209ee319147f24f618c8a44427aacf611ee20f247aa53bb809212f41e053b3860a0a829d7c7950faa21a416a814505621a6a9d5c7430c8a1a6a9d3c673023a44e26ffc00d1bfd4d7e9af8b9505c22eca9cfc19101154c260189308a73b019c0c88092a72f2f041798ba6a6c70ba4533535f85ca0bbc5c4534b828a06f40c1533981ae0a7a997c1a9012146660698116a21b0f441eb910c8feb480c8cc87f4a64b212c02953218a561bfa984c1a3022e006c04552f981ba120297ac6730d3d2e9697a833306362e9297acb99064e2ed2976c069011d4b5e06d829ea52b0c54717816901254a4601483d7007e4db4934cc3b00a5498610081aaa4a718840668288a47b0334324488583ae22126b9c5771ae548b62e083f4a44f15d49b151ed8ae647b28c3c2b9230d48560f892f49a6f07cc69b4e0987aa38226fcc1f11bf1356e2878d5a8b6715dc2d9518b86da462a8f8c57326bd475e1b49320a35b056c930515b825e0b7a6fec6891bf9453e19a922ca2170cb497c4f5d840a489a7a6c1ef247921ce1c388728feb1d543fa4efd815a309a779c75d23ad384e2a0914e801300247094eed86b23b5e1b08161062d3afe01a922085ab19cc16a4e759cea4c22750c1630a053a0e02483bc9cfb07540e681ac9ceb39d473e844b08c6345273ece75145a11245204e798b820fda73ac46108be111c5174e398b2a0efa70fc04703cd386e229845708aa290270bccc3089632ea705ce0b1c2e38241e68f509c2f385c705c3d51c15385e7048f4c9c1b16441114e0b87b20f3c8854e0987a60f1c7ae4e07a4e20a82702c545015a079a700c1f5028937f624392ec9bf3143c2a448cd919a15ba6fac1ef03f207d44c94def83fa07d45744de38b9201d429483f49bbf17f42b74dd58a9e072c0e785050e5e1eda6e5c1f10eaa4a426e4c07309f20fd26e3c7270e5e1bfa6e1c6bb05160d2c18981d505b1364e10183829ab7054c0f881889a8f07bc934477985d20b9c574466d8e9a4442324c621050d16ce1e49218885b4e2c20b8ee682f318c433640c7903a2192005c74d25e500261af81210c92381c1e481790aee0e6c3fc915d0ff621443ff87910016383407980c71c1e125c70d80091c2e10b415c8e050dfa4ce2216c61f0a7e10b2004c00b1c1a04843248e07079205e42bb839b0fee031c70784971c36187c3bc8e0b0eda0e2407985b31076002421188468ef304841c480f31de64e2c6fc82c91c2d192624a8e0f018f0fec705848d1b264e2c20b8e168017002c2428e06801719241e28121071215dc0bc839b0ff621443ff87910fee1f242a18541072a46b46fe821908d2031c6a385350906121c7078e1b05621884005464982421214703857702f20f242428e070a8615041ca91ad1bfa031c29f84871c360ac431091f1242a04dc9d5463b803600440454179805e0d7a0bbc027265d048609085751c3615dc24d8e068243356c1af8177024212147068495071e18ec70d86491ab60d7c01380390b12031c7048e0f07b605e49cf87891c16204c6e4463b893604820bcc0c701ee0a9411041219c0e048424b840d1c1d048670d8d5b06be04840bbc1411c0104867038d5b07ae0d7c06391f1056e3802005c837242a47c4325828702ee05e4005851b0241031e06780cd018e383431d8dfc818f150c2a080c7019e120470646498a86150430f86211c1a46b46fe40f38b2203cc6ad4557802e0a7a079c5911c021de470d86490b2238043bc8e1b1b864e9c1eb80290aa2155c0a08497090e0e6c75f8e0d0fee1ffc06788130f2211d428980f29b8716447008dc30ef31de415b835e9b87126c70d4da3805e0e6c3fb87c9019a0a1c97891f09b1f1e043c547798b2238046c793a11ab61de40138e0d019e368a3bcc64906be16447008e1b0d261ca439b86a71ab614fc2a180e7004e05048f484e71b460f14003877900a9363e2c8858f1c02) (ReplayFast.packedGroup 6 0x46b4a35874f18b11de63bc94cb05e62a8248ec525123950d6a769434a72f4e5c5364b4f83ea07bc52b495186ea1fc43f4879f169e1f6c3a794d51d3a351c0a98c94923b1cf42fe8601233a4fac21b80932776004448e4927924e254223dc65708f5329e3a9837c924f529c17989269893054c0a88c48968f329c5a354f598c2113462e4af786aa1cbc3938af698f731ec1738ae6a9e71c9c39a94dea9e30f2c7ea54ef87aa42229f7d3ef29de117c2268cb4a9df32f42238cc4a7df335c9f78cba88f750c415d847b09cd53b613a85b929d308742f1522397622cdca749223191953ae66b8455197553a628c8b36a9cf337422c8cd8a9cb538c22a84591975538e65e845319ad4b6e42b861496534b6c594831d160153863a98614a9bf197c3534cab981a2f5c6558229049553763a9861510b648aaa6dc335063e2e8296dc335063e2e7a585cb2916aa2c0496d8b0aa88b2ff41148c96a3bf47eca2291de94b71d3c52d82f327b953460e681dd01891cee0a6873b0216024aa35d1ad29a2536ca3591ef141648ac69e54db963e532c5058335263629daa68c37506fa1d4ca6854d9a186535e2088fb4a9ab2d045928b0925b62bea52dc8350f3e152455691ff14b5534e042824ca9a32d8c19a8bdaa99f168c30a54cda99a10341fd90e0a99b43c41fc90e4a35b523c0fa81ef14b52d665ac832106722ca25acccad063e2d820c3c6b102a2061c36e4b1f963e0b9c52f4b4f8fce1e7ca668b4f165a46b45ac54cd994e0622a65c77918f9532628a92b695632ac41738c4ca93b059ca4e54c788b24b7a4a8c95111a9531657882e71909304ea5c8a1a85ff0b540de82fe90eb149437f40e19826038443a841f0836444aa61c44f1969530650d833f13d101160228224a97f04540d948898e862222a5cd4b9136a0cb450054bd8a561c0aa5dc523247152963a794a4a9730c8419c89b2a96f111468a54b583ea07ac4da54b390c21b5aa56c19d04254f56a568ab494334f54a598a1905e2266aa59c2ed05de269a9eac9f313d20bcc4cb52bda57a4f5450c52bda57a0bbc17489e6a57b4af44f95469851651a418953158ce60ba49df49fd93fa4c5417982eb13ed27f650c89a705ce27f24d7d4b306660ce44d754b3938a0cc44fa54b18396153a9a5c1eb01da4d2a70bce17142952be1db804aa95b0bc461052478e5e1c9c92354ab836212640d5547da8fa1104229895494a329541748a50a9532aa41748a96a94f249c17488c2a94b1d0c66d495192a20b9c4995455a94a515456454a588be1124568423f80e208faa51c74f06f152661c89498a9432cd4645832d19b550be076942ea93f16541e1534da69a141aa4ec47f0a0d526e318829ea9330e4ca1f9497815a10daa4ac74d0e9e335aa49c44316954efe3a793bea80f2a8c1748abc94ff501c53f53c18e9e4f02a16c2f12859524665e8d0705e62b2aa47c1fd03e207dc52a423f8b8608faa46c01b05414f369e68c24a917335c0fb8abca91316541dd547f8ab651fa89ec015001a455402542ad855a4262848ccdf166e0cb46464e05a17a40141589090923b05bc70248c795920bcc68148c1918e44f44f982f31181231e48e895105e2231a4a2c945087e251aa43cabb03d62cd26f3c11f1bcd2a3e17982ef151d521608b84a6a9070bbc63154818e9e1d4c68353c7a78e11642218cc2a8ff15743034ca782a60544653547d92d610fc4ad547b8cce371aa1fc567287d51e62e083f2a8ef168c7b59125a24a0f2c88a473b8e7a1ceca3ac06700ca079aa39c07103cd51368a8944d004151c615d8316a8df062c049546d84f6464aa35c28b26fe51a60ea82dca8cf003400a8092a8cb25342208946a8c7405c1fd901aa8c31d0c28b8548a8bf14b4982485985e62162925c6450e9a492aa2ec50f02a621ea9d6c39525fa260a911d2230a91485628d93ad2429516e2e18238a8b3208c3f854578cae371a99ad3350d3d51562268ac2a2e300cc8b8447d8a4e11f29d7c11d0ce64eba493c8c705d6249aa29c66b0e01514645382eb113d513e0a680ff02164beaa26c0ff02994e0e2b285690c0d216608f867103ea1d3c19c885924be1fb4410886927054f760f593dd06f1512e0e6854ea7bb1fb43f887950f3e4f72a24c11d0ce6503aa23c227062d500e17689f295ef19aca01431b86362bcc18f8b7886370cc418d8af6a88b05a411d53db8e8e03b428d942e8f474f6c3d1543da87a0b72a21c2f3258a1914769542d8e8650b2a20c1a70dfd50b60f8942ca87f15ac303543d83aa0c5aa1dc031022d50e62dc85e0a86f05841a4828b062550d63359320a867170c41554318e5e1c9ca148700a85b0cfca16542f83d6152441988310f2a1e6c9eed3dd028950b628d86452497492c2a4542b8e5e1c9c1aa8700a85316e42f14ddf8c02377aa13c29306255096581833917b9508e009801d012550861738b96a83f0cfc57c447d88fa3a826f3c1f51bcd11ee397873508f6196431e49018b461a8247cc3950722240477c88f89bcf03b41988de6a83b0a3c16d541b8e4e1cd432986a6a6872e9c1738b8aa6374d0c98d52f5917a15ba484c9090add2416482856e8e1b064c04946a185d24bd234ec6a10e1a1a72890cf5722420f5c882524b906620c443488610d361c4c8e85223906202143cd9222830f492c0c342fd8d62)) (q (ReplayFast.packedGroup 6 0x121476d83b1264611c2759c58907413626032806b0f6d0eae29e853b075511c629c853b019e11c21d8c53b07b636241d88eb29bf7543c1fc8ec7082210346e08dfb1dd5543e24e8ea48c5318a41434ee38b2200fc3fb8ee322ae4ae2a86c0390b1208823d1c46508a230ca064c0cb019203343d1550ba8b6542699387b6a6df1484435508986de19fc39f508780ea4dba33ec67d0d4d3c96843908907a23c92a06c08128194c663228bc0a06f40fc8158401206d18de31b86330e7d28ee316862b0e7d28160f6834100fa06223cbc6bb062d189619b8c588c1f28ec1908a0484b7029412d44ed8eaa07f41be87ed10d219c434f811f0f2e168c17986710eaa07f429b8363089a183c9d8837d0fda1fa43ca8821107e380498092ef0c4a13b4067804126311e5e1798796a2c71fb44109301089e4d5c8b18846aa0f19ec33c856eaa0b1d8c96a51978ce21a7a3cbd2e90f2e465aa81c2792a0302dc30294ed22d153fe3cb8ca6a9fb1d5c37f54fb85e6465a277c5f306d214e43f687f10fd220848eb883f09de12ba02cc6fd0359015e6cb84111ca5000602c800100ad53e616393a2a9ef0d2471754f387765224a77c5970e7d53b68e98262a9cf011c1de54e183f231629fbd3f70db1536e2f6883ea9ab30c45be8ba706662f0a618d4d518420cdc61854d5865e0cf466048fd91fa0082a65c6b101e94cfe2ad933e9c4b0eec1e080470f6d2de65bc8e2517094ef69de837ca96b07b41a0807d25354b561a78d92837f14c438341b98e5e1c8c30d40fb8cd61c1a07ac31d04521d4c2f680f504b206e40df92d481eb1f143e187dd0fd20c040db922a800703ec00180f4a9430c845b24b5996b25282a53cd311a7e14545ae46698cd243141e390c8a30f15e48c354a58e9a529252dc6bb14b552660f994b4a92b1d2ca4a5395857e4e529f9c6b927e55076341941ca7f70bac9fd447d8d7a11f2a08c6b92821522e3448132a5830d34960442b8a7a10aa8b3c39122cd1eb610c87aca90f340467d850f168950d620b83fd1f652cf659e840f2869514ea29840f28d7105c7d75453a18e10447dc544f8e9a1522a1fc3fd218150d61fe84171f95444e2e083ee967b2cf41ff841122252cf67e883f91fb11f9e22a84530fcd0dd60a3879706e905ce0b98b3d08862d12638c20f235d216e42d8ca69653047408f8c708e772ca439d485b90b65382a19d47f285150c6a2a8aca9e133c241e48f0ca2570f5c1e5912aa70b07d49c2537194a22ec2904d20926e150ae24c8702a7af08341a891dca73700fc93453638b0250a298ad15123f94a661a8939aa44700a444751b18c3e192a6a3c31f1a8d46b62fe919d292d44ee2208ce8a17f42fc79283d31e5142fe1ec94eea0d741ac7a383d31e7d41ae1ec83d521cd2a761748a9c812b10bc04a4d15808200fc8354c49805e223a39dc73b16692ede85f8b31174e0ca46434b47a35a51aa57bd31b14d504a657b94f30251254689d8d010fcf10fc68a447b88862eda0b9c455087e2d32094c26704ea11eca1f817302522d1a39dcc8b06522eba094d43504ce09d423d943f02e6081c13894ed0e5e1c9ca6584dd0a12519c39d8129293e049c3f3807928fe45fc705852512a24f1a5a3c207018a5344a274951a17e46c40f7895124461d4c74e8b4705d23122911cd0705d231828d8cb09168a2beca158b24a17f42fc19a831f173542fe57d831d16491f9e1a5872f28664a5452d810b23d511eea76872f0e4e532c3f384dd08f5351e0a88e9c923b07bc98a447ba9da11ec48e87e69957043c8f54c518436008248ec207015a24748d847e784ea099ca4c817288f71cbc393834b28a505ce23d826704ea02b4a3f87e704ea19ac0b994308fcf11ec0ee80a9015a13543f34bf585d6314258fd31b26c629da585cfb907fe433a52dc34b06291f9ea768e39286a1cbc39387350cd64f5c37f466987a60f3485f44f38cd22c7a23dc47b290e19ac0b9c35506960c6413a826704e253b439787270dfe14240b9852506320d2c1aa946b09e6539c22c922289e733446458b3517ea2ebc0a986b3010a08a494c41738e4e1cbca7686ff0a12099c13a82710a4a1cd4a5387e90fb61fc43f3879f235a32ac8f08b0b14b6351c0b98085179e2e7c1ff86b309e5351e6a3818902a63292a43d4ed29a951aea479486a447335ca459495244532ae39a946b23de1fac8f087bb17ae34f42ea8caa88f7135423d542b8baa4b1a528d4db16060c74595466985e6294223dd42b286a09d4133827129da1cbc393847b0cd21424a654669a9ee1cd433480c5040253e489d8d00a9f3538c3aa91e1240620e43f9946b06fa4e5c179833514ad53de65d8459197919a6334831906960d548f0945b168634045de9445010a17547ce46698c0217f439787270e0219a432b856e88f753b4397872708f6532e33586fe88f750aca1a827504ce09c4a76850908f6031410094d529961cd418c834b23c2529c3f487c308aa302c6548d1517aa53ae114926ea9ab1cbc393945288f750d413a86010bfa087423d856ea85709d4133827129da50d4a6a866b2855538e0fe81f5159150aea3f917f00f21cbc393873528561c0437f946706320d2c2848e391c164f1ca5387f10f3e47845a18d47192d535633580c329da50ac393872f0dfe1c041a5891ca99753ac22f94e2a94f) (ReplayFast.packedGroup 6 0x12dc1d5863288cf14f429c853708cd18ce8ce83f500de18cc2088daa8c6710442be85351b1a351401781e71d4a12f41e38da4896f0ec43198499000a12dc2be8deb005e3a9435bc3d51afd18ce27a80051da112de00284951d3111de15d8220875716f41d583e908ee130c29e85370a4a34642ec8bc488ef001477843ab8b7a001477883e70755119e2618d1287cf14e429b84c3098a115467c43ab876214f429c85350a6e130c6988d13081e105c24a8d4b1b42120c2628e9119f211bc22b8813147a217477e8dc109761adc2994005876214e429a8537000a184420783ab07ce11dc6a583fd082e3a2c6d084831d22119c25b84bb0c6617142e0873f0a9620141d983e919f2202e22b8a3c900b131470c4633897a352c29a919f233a10c427c81e7033e024225bce8b0b9a14ec29b84b7233a149428f8d2b0da24cbc73844b78a7a14ec29b85630b8212dc1f483c31a1e148c6ff44b78a7214ec29b8d1f23023482233c40f0c2202ec29e853708de20544088dd908cd11de24a83e7875600142b883e707b6104c20b917f1b5d0f9e002840f08ed0eae002840f07560f9c23bc4131d250f9e1f383ab000a15c41d88413082e12dc01a8dae87cf0eac00283cd08263aaa1d5c005081e0eac1e683e68757001420783ab07cf125474343ab800a0ec420783ab100a205c2418495230d0016a87800508ee0f9a30ec5bb0b7a13fa2dbc5bd0add11de2b883b108ee00e425bc3a107b612542428eab2a223b2a23bc3b10ae214f429c853b0a6e142401c83a107b6135424284c509b6343c68f8d2925ba105497e8693194611dc237881510060eac72b44778a7614dc6028dab259a38b41148bca87cf0014a87857107ce205440183ab1d5e0f6ca7443e79dee0ec2002d50f07ce00141d8857508ee3a940148d8288ef103476a84831dc900161d885750ae2104420683f90c6616dc75c84b70b7e11dc30e80051ce5187629e85370dfa4cbc2f280bb0c12119a23bc575101e204440987f908de0e6c0178476800b15d4713800509063ad2002cea508de00bc40d8ddd0fa24b640028e40896f35342ba85350bc6179c3ac86c90dd21bf473984b70c3a185c31b92711d6a206472044b78bc6185c2f385e30eb235342ba85350e7e12dc75a8ea5005235ba25bc80b096e14f429d85371a1e3254671480b872a10d42cb856e8b6f16f42f180330b6d18ce29a8da71a8a36bc2de85e30bce1d6436486fd0dd23674406880b0c6618d630b873e8c67187431986351b56365440cc2af08de192c40c8862901b1d646a285350bf21cfc2cb8685101a10ec037852507e9203629e853b0a6e0fbc2908d0e90170e4c2b745b780d611c223bc5bd1d6a12246ee43e7aa1e3a7c5dd83e71b42352c2b885390a6a14ec2db880f0eda204c1d58e8707220ffc20a8e8b1d2616f42f185e70c2e1864374873f0b2e11dc2b745b78ae216dc05f8d688b6f14f429b84670c120ffc2f185bd1d1511de30e92710c6e38fc74880d108ed0f9e6a585710a6a135440685e30bce1d641f385b70bf6202c1c98e031c2618dc92083dc9017504467284348b6f14f429c8537233e504468943e78c1214f429b80910176119c407880b04de4b3471183e71d1600cc91043e78a7a14e403185b707cd20366a5853d0a7214d429b85af0ac616ec2dc85bd0b7e3a2c711806307ce2034401881107563a1c64f809128ce02ec233860907f6179474980c10de61edc39f84bb0785327e6728e8b2822327a672c53d0a7214ec29b8d1f0766344a64fc53d0a6e1794304846707f602ec749932f1ce238bc67283b3178a34641958c9e99cb14ec29b8ca317960cac69544cb89960f0a64ac53d0a7214ec2f185e70a5e024498284cb0a4234347018bfb8bf610e25ddce9f2a1e15c4a898da1263a00cc9b98bbb0bc6179c2978e4a977714f429c85af0ac616ec2dc85bd0b7e3a2c711806307ce203440183ab1d0e5114a5d94f719ca2eec64a916904522feaa22c09128ce10e41df53739a9614f429c85350a7614dc4ad8cf919ce2ef467893730b7616e42de85bf22d21edc7119445015a0194a7b808aa6e7178c2f385fb0eb21ae439f868126e5544e2b885390a6e544ca8a8cf907fe021420a8e8b16863a4c2de85290bcd5456a8a85bd07fe3a2aa8ad5130bce14bc29c8085082a2d042908e92aa2714e429b8bbb177a0ffc20a8e8b1d2616f429085e6aa230eac402881708dd543e1e98571078a0f64a748d68a44f0adc91354e980720e822b8c5890ae14d4e3af861a9def11bc2428ed48ae315c474c83b10ae23bdc2c18e9f082e36842ae83fd1d1637dc748806b08de204c42e8dc1102a20446fd853d0a6e1844233803326a5461e2378e90a303152c30d4efb88263a7a77bc5711d26104c2c18e9e9dd701ac04745718ae2160c2068edb881e3b92763c5390a7614dc67784d51a3d36ee29e853b0a6e338c26a8d0e8ae310441d88dfb0ae236ec7528029081e160c6c14dbb8b0614242ae840f07f236ea752c39b230211ba6ddcee51b763b0c6fb8ed49bf737ec1ea83d31afd37ee74c8dd987b235a26e0c1a5035237648c38e7088df187c29c853b08dd0ec61d88ea50822103c1fc8dc11df63b1c6f9c5bd00d64c7401994e908e309d404743b1876211c42c08efb082612547754471a2fe12546e084151dd50ec677b8dfb1be6)))) (q (q (q (ReplayFast.packedGroup 6 0x10ea0e0c20b000a14e429a853b0a6e347c4ba81c1091e34ac32a86b90cce377c94f83e90ade1af421d83b50b2e18cc678873f07a638546a546bd8a6e14ec1058005091e34ac29c8d1f03821ae40eb84870a05123e105853b0a6e1af469386c9038214e468f800508ba28d4056881b0756123c406481b841614dc29d81c10d7a284c69385d110361b244ba85391a3e001429a83e9085e220c40c8d510b0a28ec2b74a138a6e14ec693845d146a02b42e886c90a72347c002949708760fa4397888310323b94247851d1d422d4a441c57f0bbd206e29b853b0c02115422e8cf1146a0ed41d646bd8382082c29b853b0a72347c002881b16a625d42fd8bfb08fa058c28286c91105141635e856f07d21412441c5630bce223240dc1c1041614dc29d881b110626864d0851d1cf526860b886c904e60d72441c5370a76001410585391a3e1b242fd817111062fec0e0897525fa48bc24783e90ade4d0440c41c1841614dc29d85391a3e14942938d2b16a6070440dc34117950706002820b0a6e14ec29c8d1f0a4a149c40d8b531a56142431f871703821c4436d88810f3e4c1c51a80ad1809220e29d853716a634ac29c8d1f0a6a19643158a3b186e46341b5833f06b6352240dc20b0a7614dc29c8d1f0a4e2d4c2928d2b000a142431f87170e22349c2e8845d0dae28d444187f30a7614dc1388f4d1999082e105860f892e0012105c4c30a9e082c43591db000a18fc38d853903760714388853b0c1e28cc6658ad91d8e135c028881b1a45183e2a7820b0396476c59f860e90370bcc8bb460f90d6001431f871b03760714388853b1426268426a84d7090e287c51c917325fa0bcc307881a967f153c0e591db040a2cfc03f8457000a06ec388853b09361354243881922e64bf42e68cf7249a324a59fc53b1376135422b8b3e994714e429d8ccb05e62b6264fc62d0c5e3a8264ac209070530162fd861b0f6e15fc37b8e2a97f715fc30d4bbb87aa0f3c7434add86fa37c434c4adb83c6077429a873f15b60e441dc8431102e1af256dc4c109f610d2515cc7b19ad206640c8a2a901f14d440c880f0e7e13dc515cedb1d25203e6a5840f1aa120363db880d102e17eca1c880e903745dc1ec93c09033103477d43cd8c020ee421d43c7878e0f4c1e68e868b6f0e4c2bf85b6902f00142bf8585101a203e76183f91d3d20361fe840f1d15059e0b380208a0f075c21885068da30bac69b46b7876a180421d4571886a10dc39a84f583ba1302237c435086e1cbc94b43ab89fe1404397929c826705b492c4005902e0eac29e853b0a6e04cc23780051a1e346423c852526f1001640b80050a7614dc2b884f5101d15c626484c70ae20eac262846f0da211bc40b93e70756001439784ff092a2062237c8170756001429e85390a7614dc68f8d13098a13242638cf915c234cc40687b70bf634c4231846f147a09c46684133902e0eac00285710a7a14e429b86b7098a206c6898cf90992131c5708d33101a10dc25a8132901b14dc29c853d1a2602b451e846300a2203469841338a6e14e429e8d1312fa1c4421b87b709761cbc6ef81330c7a31cc13d93ed22ea4fea40dc8170d6e131429e85371036339c40b88638fce09d489f481b8ae20eac35b881b0da310d41c886d0903715c41d586b70d92001439785fb08f213fc75e84951d3250e42018ef08d6f14ec29b88170d6e203e29d8537102e0eac29e8d0f19e2203c3db80ad08ae28d2407c53b0a6e14f468785fb101d205e26a8816902b1d6c40a48199d7a0fe474c481789860eac40b851f0a7214ec677853b0a7214f4686845508ae34845fd8a32902f130c29c853b102e33bc22a84571a424c1451948178756205c9508dd4902f130c408c53d0a76204467148158a4252c49f946d1886a1edc25a83b903ae141c35ec6bd0d8215ba1d8c5fb0f6d0eae1d580051dc20ec42068e9887630ec400285710da236d4262917e8da30eac00284151dc10ec61d580050ae20ec4770840d082a3a648bf8db4876314dc29d83b10d6f001427ac4dd09b62b6c694853b0a6e13d46668271146a11741398d2689eb1c6c0dd871109e90ec61d580050e3606ec388853b10d613541d88cb709ae136467a84f515890ec60028815075621ac2b883b10e3606ec29d845508ae1b442a791db0416081450989a11376135c51c82f31dc21adc0bf93be8da31c6c29c81bb0a761d843b2875b1a5a34846678d2f07d213642ef8add05e64efc36886d31dc920561d58dbb102314ec29b853d1a1e115422b8d11260a28aa35bc71b03760714388933489eb0bcc9de44b7898a33e21e3cead078e3a62237c71b03761c44179869f1be2329a1d6c0ad08750eae00283b1096e0eac27a8ed10d6e3ab41e2853d0a7635fc020846f26460eb235bc3c507b635fc74c8ed1005215f475243ab896e0f141d58ec6896f0eac25b851f0d6d203e22a8d268d6f001424a8e990a6e14ec35b8cf08c6714d42cb8d4f0e7d12de1d585390a7633bc22a84571a4209d451943ab800a15c41d584b70c660fd400784c507423a62319c4b70756203c319807307e92036406827305e63342407c537096e153429c81cf0a7a344c0e68483100a10ec6728cf907aa12ec00284c9098e2b84699880d05d604cc639480d8e3606ec0e2871122f5201639a842f098118ce24184990762) (ReplayFast.packedGroup 6 0x46aa324c24521010c9e8818245210909f6193827c8c671d8c6c9462f846e01b4a39454b8a963f942078fd28c5b14b4435462983ea4a3a307c41508263f422efc0d10c5116163e8884c8a97104420b911c8a7b104420b91188a6b3f843498fe48a0f16f41fa44f5a7e2079a25bc4b71f5e0fe47d944b788220ffc86041e5881e0792143c28715ed123e2bd85770afa44da246d2e717b617646a144798ad615842ef43e98cfe0b72142c28d05b10a0601c8eb284ff200423c8e3d1d2e359c7298591007e0b3c11287b30f9a09fc1408283050a03343108dd727323a8a140c2811ca611e471e82a505564e8c751427f8502364471088011d2e164423c8e3d1ca60b3c6b3803f044a1ecc3e6827f05f239bca7c8ea305561922140c8011d2e164423c8e3d1ca60b3c6b3803f044a1ed41f4821506de367c9ac9351091a09fc3bb838b11ee3a2411493291c4109fe4008e9708f238f47298d6704fe0a040668dd727323a8c349857507b2001a246cd9f26a24d644008e970b2211e471e8e53059e359c01f82250f6a08541b6872b06de1ce44928777019a375c9cc8ea30d4e1a4c626447988f2394a1f4c8010e660db4395836f06e20dac72983e908f238f41678be316d20c74737848d271e0b149cc835928820d5a246cd671ca6077c0e8836f06e2375c0a6814114f511e6400836d06de2bd41168ba31b363a3c9a88ea31bae0e34067802b056e359c233c215007e050491243e99ca620040ef836d03a20dbc1b8836b17c22fa416782e71c7a29f46cd814c879b0b9c53a42ff8b22169a143c373163d0796208840d1fb903c60fa81f9134501ee23087ed10d220843ca82f308ca1d34980811f232e19b497485750082458a003c591059e16a442291570f920894003828680c735ec03d835f004e0fa417f84ab01e6119c2468ebb1c1e398c1c58215028201543bf878722ae1dac426822300c647b41288e31259a3b9a03dc35f004e0fa417f840708ce07940e98db1018a02fc1e6950d054a014c73191e90efe1e0c0a0889b132a1e3444e807b01e10f361e68e9480f701ec3b5446789560f646bd443381ee363c02a442d854a54321f3c45917890f361f385410a8a0fc41e643e9807e383a1f3cdb1085a0ffc75d43cd87f23aea17fc0cf019a39149d08ecc84fb0b9413e86730d620bfc43293aa85ff1f4c3ed82fe8773146c0f8916c87571b6438a861486b7058c1028523035d082e33086510add07161b886030e7d06ee0f891a2800b14ec29c853d037600142338d0c800b00140e284c309aa06ec40841c58a3e00160dd853d0a6e14ec68784c50009059e0b58166800b14dc29e81bb19ce37ec24d800483830b0418941bb800a07040dd820b0e4e1c8c24d8487092e0eac97e85031d4220641c983e903ae15fc3778883038a0f342b741c58a6e07140e0876716b214ec5a989a11a5507160dd81c1000a1d943ad854b25420fa44418478837707041ad81bb038a1da426184d91945071629b853906b606ec29d8d1f09922b84175948b18e506ee29c853b0a6e0f9c68f84b707ce0d6c0e085390a6e123c0dd8d350eba1d6466883b91a6106ee247835b09ea21c43f988650fa60f9c0e087230a7206ec0e285370a0e334421994a28a0f070429c85370ece34c42e98bce891f0d6c27a886d10ae0f9c0e080050c7e1c7c38b8539037607143888537091e533c698448f8eb21d9c69a848f19a113d6002863f0e361c4434d448f8e46219443388710fa621843f986d908674c3418c8339064230e45aa8ca5228a50dc13d82d518e50f9e1ad81c10e3e14e40dd853b0eca1da42618ccb1a420ee426a8cef0b46216a1dcc0050c7e1c6c0dd87110c222b721adc1c106b614e429d85371a3e1d84691435b8986070400285390a6e1a94699420b8382001431f863106b6082c3b0875b0ed2130c1dc43c7878e0bcc1748a9e878f2ae41758c5287731c9438d853903761c4429d8d251996348c1dc8ed90a7614e46658ca305d2495463743b98a7214ec18c833906422d448a28ca0841714dc1ad853903821c9439380050c5e14ec68f820b0766126c29c85371bf633e21adc0050c5e070439387230756183c97e8ea10abe001432a835b0eca2a1c23c435b800a195432c85690a6e126c40c88830ece0d6c5ac8e71081a39ea1d5c4350a0e1eda105c4f508750706307800503820f1c1dc83e7041614dc29c83ab0e2214d438d842f086616dc23cc49b103110ce32c86550ca2132451d8c391a6a34cc570836b288633421e3c5390a6e082c1d581c1000a18fc38d81bb038a1c446fe8c73078e196432884c5099230e46998cf915c20b9424d8bbb22ed0f1e10581c1075614e429b83c712fa377c21d80ad147a10cc22b8cf8886713140e043c7800a14e429b8585078e12da1f3c20b0a6e14e41d5897d0382001440b83e70ae210d43178dde87cf082c1d584790a7214dc0e080050e3614d438884330cb21954328862b099230e469a8d3315c2510c668836b0e7e17ec1f38d308867082c1d588170a6e14e44be8ddf0a6e0eac105853903820ecc2194479841614dc29c83ab03821cbc8df84338f6e33e4056880a875707042198479075510ce0e0848f03ae10cc9558ada891f0fa40e08005079a123c396872f0c5a0e4c002856f0b6e1614407448f838214d423c850303aa0764402873f0976)) (q (ReplayFast.packedGroup 6 0xe441c98395029e07540eb84c1087a1b5c28d88bb11e2236c47488e703ee0da436dc11f0ce217ca36bc3910e5a0e540ea84c103961c8c354863f07721b5c23c9203067220cc45d88f111d221a4179866c8daf0c641c142778c7e00742b586d704ee09ac23c82c7058208ec2158d4b061e0c440e5872307051b5e3a385470a6e0e441c983950a3630dc45d88f102664aa427f81f711c2053c0ea81d70e5a1aa43978365087a130447388e9023e19c42f988db04d650641798ed28be717cc421442b871e0e4c1ca83b90d521ac435784ff1276260447588cf06864a4c872840321e109de1c9839503fa0cdc901916d106220e435486af10c21fcc27f87cf119d028e068863f092e145c073874707220e4c21586d72406152423c81fb03ee227c13b949701451b5e5b48747106220e443087f30dae07dc3e784791656058469585d31a521b6c1958273127d1f3e19b941919ea260236bcb69119e1abc36d832b066e231423c862782c22caa215cb6901ce1d1c2b68561003a15ac2b3801307224bd448181f70d5e15248b68831063221840d986d70ba2023c4838efd088223fa068c63f092e03445b481150c4e10ac5b487470c7e00742b587cf0a1a260446781f71a9a0bcc135847912260d3c5958161127608a411d8ff09a9b0e441ca9337289225cc77c892e8f9f406c1a791e108f1189e5b487470c7e00742b5862706560cdc135847904762cac0b0893b118a1abc28681f71fe6152412194b31061189e5b4863f08571d1c2b685610ad60e3c2b3839325ea240c0fb86af0a1a15248138d512069034631f8547054a0e5424f842b06320af46a68be920763ff406883b90d5e1f3c31343b9877245b40fb88ba9a9b1d1c1c88393072a4aa427f81d50e5a1aa426082dd077223a446f88bb11e2047c33882eb03ee503a215c7470a8e0e441c983951a9a405c80a8dd12032406c28d8c3711764aa427f81f7029e07540eb872d0d521cbc260843d11d210ac4734d4d8e8e18fc2a3838f072635345f49027206a353c45d88eb03ee1abc2a48d519062218420186d69a9f0e4c81a838f204e1d1c31f81f106821524418886108061b5c35789029a9b0e4c1ca8133255213fc0e587231a9e0c846a64d4f91c20ce46a6c38308f1352e1a0832b11c1352613b88b29a8b22e44a289709a6f1194455839107261134a4b89548e230ce43884d33889a259a698c465115d34be2f584349a571b5c694c6b10d5e24ea692c36306d209ac48a4d2392d62f8448a4d218a5a239a68fc44112dd346622088ca9a2714b44784d0f8a5a2392686c44112cd33de19a890499eb1abc3a486da99e34b3c8854cef80fa3a72673c1db0e7d1f2e33f82da8bbf0b3c2ef87cb0f620112672c161061d333e4c5851112f9325637b85e698a71d1c90a471785160b6c16c872d0e2d3136665895492a71144455459397c22462022c5930089253e353894d8e5a1c024a4c9351df225ea4a3c5090a36143464a48f591fe029447a48a984e211e64548479128b0e441c9949691c714946264479a8ca11e44a991c9115309ac13c88a9199611144a3447991c6253c23c8ce4838f0cac0e348e388f2253447183910726113462948e388ca22a223cc94511c614b44a288e30a46252428882050d920e441c9854f24ca1c9c4a78479086a17448938947084644b24a2cce70d92333c23c8ccb1289339e3648ccf08f233961c8839317765192668d1270792445a4a2c4d51289333e0b8838f07263336a118b3c99970e441c98bba98a7525c4a34be9986e314c479426b97d209ac5f0894704de110c4a74ca58a4e2da2651c8cf02662312650c1cb070532564508b691161324e101835323b92fa61328be898a7314c4c54c6f91be3be44744c538a1e260a626c393072a4de261cc45b088a25aa61bcc370a2a146c4be4c3791da14344754be984d22fa2602c1a3094d2fee08a84a697d322a45f0894708a2253a291c52316d12f8e2758f6897c318141c88393016e10f25e7c1d5039a06ba5ddc5fb08692da60b192a896a70f448844709816e1c225a8c28b07d12cfe256888701be45ca595c203069e06ba58fd03f214e0ac489a4af783ee22243eb93fa95bb15fc2f14adb8de61ba439f4ad9896a129a0ddc1510a320ca404281ba954710742028ec089f713ec2534a9f8b7216ec39f4a8d823a0bac9744a87866a271253ec085102d29ee8488a7b16560ce46584a7b863e528250fc55d266126864d08a1f05ce0b8c61243ed81620fb251cc64f0cb615ba519cc3d08b627c250fca9305c22af2509c75d255d268660c8aa305da315a29ec53d1fc214f42078fce924b527429948f7888a330a44ec5e70b7a12da144c62105110fb61f687b69137113c569486d8bf6527a433c0ad0761001e31082ab000d0ece1d983ac90cb08248b24649a1ba19247dd485b8d860c5a42bd40d13a1206e2e284f707e9206603a85c90475205e28a929a90231d8c64a480f846e02c4a85480d85ce49f202cc36d03a207641b5835700b20d62405c54324e520168af87988fa349c415142fb82a20bea3e6c61f019e2a323d9c4bf078510e6107806b08721cf430093ea8f4f08040d7477794fe2bb238fc367023a1e9a38dc0a315ce110c56840a38882028a38bc1d506251c463a481530a2a3a7235ec6bf284d198635d91b88cb300fc328c57707ae) (ReplayFast.packedGroup 6 0x21bc411940112e2118c08dd4971171034604d80991a45028e1c983951945013e027809d82e215842b5838f0726179c666404f813a1d1c051838f072a013c45d8115094e142429388cf0d5e346446a85370ada15842b5856707220e4c5f088bf06d2046c2628945119a227c33881fb0a920344417411b88a62322027c09d01460e3c1ca804f11e2045425385090a4e260408d8979098a050e2298962823707dc3a38549105e047c08d871d0cee24cc68f81f70a6e2f844a28919116e02643bd815b128204ee1a4815482371d1c2a486af105e14dc1c88393088225bc5f0891906d20346697883e809f07dc04e87470146151c29b838f07220e4c1ca804f0f261e5440e88330a92142425381150f9e30dc09992a909fe11bc47081d50e5a239c98584c1084e4c04474404f813a028c1c88395009e3be4050c547071e0e441ee84e6809f013c175892704e609c4498846528a1013e0fb87470a6e0e141c78391072a028425385090a9220cc4178869009e2094546814711be224c08c81bd0386047c08d8527125a24bc26086af246245bc337883f07c6034434d869f0b1a11cc32185588143039c08a8145023a237a027c1f70e8e14dc1528385071e0e543ea804f01a2028408e867327f64fb497881450d36086406685750b2200fc07380272306129c3c4850922ae1f2441d85491c1a050c41785f1261502863a3804f01a22084152838f072a237c08a84a70a12149c49780a1019e009c07c87890eda204c2399301232e110499640d18c46190434d40a183ee1d1c2a4882f104a0e441c98395028a487408c81bd125a48c426284c107c224a439a892b00a210f405688a6809f1f5441081f7054a0e3c1c8839525de013c0a2811d11be24b408a84c5204a40bc1e58928809f07dc3a38537070a0e3c1ca80e7004e129c2848549105e20e406880cb01f21e243e4813b0142056c0ac8143112624b43b584c5009e24a20a1c67327f60a2434d413b870a0e4c1ca81330a4e238444888df02ae3a6c97840d1904a14240138393072a45bc05081330a4e23843e788df26161a7c9fd871f25e209542c680cd007a088c07c878f0f6902861c78391072a25cc49784c527da25641e883d7220d027605188d7132207dc3a6809d0a121524419882f10721e5441087d510d21fcc06888f30a4e260c05088f3022a0a940ad89430692050c4bd92ef027624d40aac28b059504ee215874d03ee0bac54693ed02760514013857509e1050e0ad81550e9a0e141c7839107260e5477c84c5126a259417593fb151a4fb42d0859d027618843d683d107ae0f8c88240d187260e54068815302a2260c099894281a3235c0fb89910e9a0274284854910721fcc41780a191ae10ac4c881f70a6e028448d94fb04d502861b4877b013202946a2409d91ae10ac4c8874d03ee226405185470a6e0e141c78391072a129c073811511e6034441988310f2a20843cd817504ee06141dc814502860bcc175802504d624d448d8ef906d225ec273945d25de0f1404e8099014211b43b7442b87220e5408f811d12910ee60ba839107260e544c193ad255213fc4a181d503ae1cb4354872f06ca47fc260843d04d625ec4b886db123509de28c88f282eb053c0a992a9130503463a681f70a6e0e441c983951bf2260c9d692a909fe250c237814f03aa1cb4354836512e21304227844d12f622e44c7811f0ce209bc2f9891a814718fc05188d7132207dc3a680d1022a125c5b4898302ea142c2a44175906621a409d82f308f22cac96a81d7229209c44b8844f11710346051899111ae18fc47984970e9a07dc29b8391072a0344135847912360da40ba886f02760bac49a8ef912f6047c13b882f0772517404c827111710ee61b48983255209c40a788b901321dea13bc74d03ee14642a441758e9a07dc1c88393072a20d46fc8983255213fc237814f03aa1cb44b891d70982047c4bd413b8e9a0e441ca813a81a31d340fb8391072a0bcc068813b8d3619b4339894881a321bc43888350fe637e41bc93ad063e250a051c63f0146125c13b80d104d604ec46c8393072a0ce4a02851b07720bcc35486af09fe233a09dc393072a23c419c851b07721aa435784ff1301034606880a3092e09dc3a3863f0a8e0e4c1ca86d709fe2fa409d8479291e480c4198831107221a443087f302ea23c44c0833919e905d60ba88bb0f9e0bcc34d417586724f7c67a82f3119d04ee1ca839309fe09dc3a3863f0a6e10ac18c88430e4a1d9c09d88d5119e22ec45f88d30d5e37e419683690bda20bc41f86710ce621ec461413b8ece0c641ca839309fe1d1c29b856d0ac215ac2b381f70a9220bc45e832d02ea24240fb8549106621a43b38725027619b434e869b0ce621ec4968931098a168c494487b87220e5477c9469127104ee39282eb027621ec4869469121521ee392836910f6025c0529149126e51a449548bd91e2236c47588ef0f9e0da435794da908709dc46c82770c7e10ac18c801d0ad60cb41c1823b11f6072c18a46d78a8e1b5c9548be9117a18fc35483b906321cbc391856d0ac215ac2b388d9067205d423c89090e8e18fc0fb8549106621a4462869b108605046bb48c58ce219cc47c484383ee1524419886907220e4c34d813b070621ec0e7843d11e91f3e1c883950ce219cc63746d78e5e1aa439687470a6e))) (q (q (ReplayFast.packedGroup 6 0xe3c2628e0b12b5004e00984d90142034445984d9037a261423184dd12b5034622980a100261374455844f08ca255466589608143004c26c839107261374a4b947c803f14c425340138026007c009801909aa23248e48457113d00763ad91da8027055400c88e3071e0e5408f80130cd6007447581eb01421e4c41780d1094e039c0a282f302b211e4458827306a246f44bf846512f9034647185090a56513c4be40a18032238c0aa801d11d607ac009811f0a761f4c40e80a101a225a45f0891306d21dec0a7815112764ffc9bf892f04f60bac16a40d1823e238c9fc8959088213544be40a1a6020064471801d012e0e441c98429086e25a200ec0a10026055400c80d10f2a1fb400e815911521d3c6f6401d828e00743a782f306f9007608f853b0039034605080190026047c0aa853b02ea09bc00ec26b08f20d448de8351028e15b42b0801d0ad6159c4768d25116624540a980d10f521f1c8ee8273047624140e5898514b646dc114893c84df051c335856d0ac215ac1c78567072a0d8c1798e0101ce129c284852b11da22cc0a980d10f4a1e6c67b930682eb028400c80130cd6047c0aa86710ada15842b5838f0ace0e4c1ca815911521d3c0fa8e0101ce129c29588ed128a25ac1f0817504de261448294230bc602142ea8fd882eb2454277837c814312a4050415985e64f5c23c4157a436513a08dc5752692211a009c11b02aa2374338811f03d600640ab89230eb614ac009886b23b6135431f84791182229448f874f00a245da0abc3910726116c0ab88a482ab046c00c81550a5e248c0ac845b11490566297892307220e4c0abd497088224820aac531071e0e543358bfa803f234422d8441113e25144654013803e0e3c00983950a5e14aca42411b854a046a0a3c1eb03e6228208dc56100260882051d0e907f243d2027c1f728c100662b080130442013c26c804f0146137408d814700322f8413482671ce9006626e810f02aa09d400c833723c2251c230844f1899006600f8019003a004c47e8461114505561b9801f003200740098279040e47ac8b2815511fa117c48341558e8e0cdc1bd91e10fda14242868869255225644c0897f120224ba0a3c04f09ba028c23c8273028e11842328960828f09c4455845f1169046e02784dd12ca028c1c88393088e118408d89708147013c26e895b013b0e3c1c88e0a809f013c04e80a311da051c652897c828f027402780a311da262c4c3874311a215b42b0856b0ace13a40a3898502aa333c0ab815902ea0c641bc89050fd61764a09417582b20e4c0ba886712d60f844c5856d0ac215ac2b38393120a179c2ec833721e906f66658c3882eb158400e856b071e004c1c985e7011e2cf20acc27308f1055e0fa81f31a9211e20aac2f308f21d9c96a4147809e028c221896b128a117445940a3813a0e441c9814702aa028c261815711de525c22188e682af13542b58385071e0e441c983950a46045429684a71106055c0ac8963112a255c4ac85110ba240dc8999127222e44c4896859b0b3e16cc23583e30f5505662e8838f02b2446488b85a30a2226020acc39102b20e4c28884011302168c8974159a2660f2489341578a460e3c1c8896112fe144448385d919a244ca051c4d5013a0e3c1c880a31c162392051c159098602740a3815502ae0e3c1c883950a46045429684a7014605d40f988b5115622c4288947682eb0e3c1c88e0b119105662618147013a05540ab838f072a344c46a88f1116e04540f980a3094d055e3a287431319028e291815707220e4c1d481d7014617ac21e896d119622b44b3895512de17b42d18051122245f4179826a8147148c051839904ee055c31f8175037a05643f283b9116a168c45543b981320ee45f0826b1196259c9c289548773245c2d1890e837b22dc4b780990b2505d629180a3073209dc0de815912c622dc231898c82b315b42b0856b0ace0e4c33888cd115e25dc4ab817502b10ea6102801d0026023c0d643a786924a9a1ccc36306ca0da413584790c4e243213bc53b0a7225ca051c6a90d621abc694943701462564458897f130224bc111c5a30da106f62918157040a0e441c9883f0fd206f40a781d7227210dc465811f12cd06f659581af08f20c6462c415782ae254c4b04157871e0e441ca815702ea0e940de81c304ee014445a8223116d09de1c78391072a235446982238b4651dc275912283870e441ca8f5b09d63d620dec8b108c625fa0bac56d0ac215ac1c7856707220e544668979115e25dc4b980510b462f8ca3b41578ada15842b585670726055c1d288cd12f222bc4bb815980a2168c7b24157871e0e441c9912082ab0e441c98ccb09aa05540ac88a1115622b4291852d098622c40ab88ae82b31354665945f11ce10fc472415589aa332c2b685610ad6159c1c8839302aa22ec46488cb0986148c29688cd119e055e1d283e10a22447a0aacccb070a0e3c1c88393072a130c0aa8d2111ce259c44b89550a46045402889690a223d8c7b38f5b1e323d3c1f283e308da11ac1d383a9005e0e648a941558726112c4728d0f0a4604544ac83e10a2240d47b181412195051e04e838f07220e4c1ca88d7132223cc29181150a5a260c253863f09aa130c4b2897b028e263c665945f12e222e41d2805107c23d5a0a3c67107220e4c3a585a30d2e) (ReplayFast.packedGroup 6 0x2644c854501b2018c255835f00121a4c24a8483115100261af88990e6e1ca435384ab03a6101c453854501b2018c0f080090282009c55f8a7701e60b4c74282bb05ba393455280cd059e03dc090878b07a21e040bb42d3866a0cdc52f853115e103ce45388990e6e1ca4353853f03a60d7c0048141157e37bc57487550a862b7c01384ab01b207842ba87cd10f2048416f8aa505a619dc259881d105e1522004c009095622646c5857501e60d7c39b87290d4e074c203821d114e15140f0821505be0a1c2cf88a1071a187c91385a510ba20ec2d785cf267a36122cfc621059e48f48b5922683a7101c06c80630e5214fc0e9854107064b541a88532880f229c44c854503c21ca439b88ab04e612ac353840705be0024a8689f3279e224c34985a30b3e362c7538ee3073522ae44c87290e6e1a9c45381e10e6e0b7c54448a99b163a9c76e80cf1ae5229e06c8063093247a2452c6bd0add20ae415855d238522862a185411ac24e4c6ba45459142226473685451ca20ae41af4545914215041528545114a470c6cc84171cd24e2472d950d080a3952452c8a1114a036403186fd1cd215742c48e550a8215141f784031cb522962ae80d900c6160c2c488a5035222842a0854507de451a452c54101b2018c29f853291472664170899a914300241af82b709560a9444c950d1d4e362c44fcee310e5226606c849700c5225e15892129127224c01780291aad224e6ed80271ad522161718c54908727144de850d137d200e0fa888489f7045459544f784ea38620edc5690abe178a06cc1db07f603620edd38b09ed036606c840d1d19036606c84fb094210546d440d989f6076c2df8e29042e16bc25580f31ae20f6c24d849d090a3aa476480d91d6e0e242ba861f004e20f4401915d0f024caa0edc1db09f611c62c085e283b715042a2847107de13ec1fd85450a8211c41f78509082a36a413a81d303b6101c2c1931d0bce02441aa81ae88e30fec44985bf0b7a158c2b485af0a86151420a840d1b523a3401a88431d520f0c00a8470908738a410b8275071212ac07980350a8615049b5808f0902016c75b849b093a3b2406c8d710aea187c01380cf108522560069368912713dc27dc41307f63b1227bc5410a8a0fc420984151b7913a627b84fa87c30f84a3482dd0e4613a21f4c76309d20fa231ac6190c69198e2a394c683830b1c0e046538cc6194c2b747cd856e05043e6489184b21c5461748898782382a442c11f1d61220e0248e1e90f71454a5a48758eba4a62437ce0307ea1714382486783fe47ac0d548438082454a294c2030eba0d4c0b18e130a5249d2411c0b500411b063a485d9066e30fa248d19f07e21b0403580351d7e023c8d485270f4e124475047e580d600d404785810b7a11b223ac0cf08e916b6033946e8b571cd439386a68aa316b42a885aa8b2b1654a7747d3900e39723e7c33d23a1004e0098a388417004c1054505802614120b3c01302cd1ece00992808f5b004c93f47ab8026541a3c9c01324b51e3e00993148e3b004c62846e1802644f236fc01328991b6e0098dde8daf004c98146d180264bea082c01302091ab600991948d57004c60d46a58026482a350c01323f11a7e00991e48d3b004c8d3469780264682336c01322a9190e00991508c4f004c442412d802604b2010c013004115be009856e8c47143c6e545f3819a18843d6437583ea0dd22f8c1d919cd16860f88c5288df1d242374059a63a01622cec6b910e915ae3a7856a8b37165c3d940f183fa03c2142c12b05090fb62fe83ec8b27004c902432d86ce4e9a0c3c32d030d15c617293ae8adb46b41d644f386e613ca2b5c2f31bcd159e17993c08ac30cfc9ed455983d6222229dc0b5295d14de3a786a08a4702b43db44f187f23efa277c4d50a6513ae16d82d90e4a13a60e68382898308248ee44a98f2e0d5a23cc1f9194d11ce0ee826288df0c84a70446d84ea178a215c5ff04c5109e102918e87cb1b8438586de87c708a42f691b50c290f8639687250686328418943b9802648dc044927e8753056c3598301049a0e963df87e087330c4c18785c71055031e8cb80c726010e5635186a50e7d0e4e6828b430a2a33e21c8c67b0b310e3e1c78f3f07a2439a1c7c3cb07923d1a0a3c1f529fe380204ec57d0735004e00984d7028e02741c78012828f02740a3801309b634da1c7c4db12b5051e0a3809d12c2332c4aa8275088a22aa04bc09708790e163af86a686f71d5ca6f43798e5e1c0a16ac3d7211509de1b181531d9d09be33f82de84d71dec3cc818284471d1c2a441c3868a364a0dec75d068e0e0a0bac6ad0d5620f20acc67305d21a6a0aac72d0e05050e3a5822281a307d465340a19e9e3d6c1e48f6a803314ac43540138026034445b801912de02844c38ccb09aa2634231896281430344009801912de22dc2328ccb1319006600980d1116e006422789868033004c06888b70142235400c88e313020e441c9852b098613544bc896300a20e940e18f5681a3004c0a180d1130d050e8e4801881a3004c1c88393292e347a050c01309b2261c26e81428027004c262839100260e4c1ca857101a251f2009c01302aa25dc06880a11a660e441c994971a61055606880a10026332c6864147871e0e441ee40d18026130c26a809d12ad028600989750722)) (q (ReplayFast.packedGroup 6 0x48a2585c1a924412a962e38238953f2a7c5528b2306562cea57acf23048a3c1256fd0c71f5e091483c4adba86a2c2a464c0091192079a48fc24704862b6448f8f0095b3091c1218f9a92ab2554123824120fd255685d824520ed0b564aa82d5048a241255fc2bb13090e3e4aa8905048e0e3a552c31d066e2cba54fc33506820ca46484a8d951a33041958c868e031d643804a8d866e0c7464e4a3b94762b3454d82e915692a1e197833b067a2cea53fc5db0bba1a5c4b54a5b8dd616ec2f3491d9a06317c48e8b4294774d5417382f318c509f613e8aa080034d6c0004a3984361b7a500c4bb086927ee1ae947106c127e61718c7c93cf0bac1788c169273150c49c49bd83a2077c0a649998e9a1d0c69f499783c2129a495c3170d7e24aa2d6c0310b59264669c851b0a1a2d5a405c36d05a60d7c405498b8e5a262a491c9230c5d1a063ac868105a5263e1fc8fd68f67021c3d9498d90322cf2185c5c70615262e2e58682930f2bd425349858d8a45e2499c19d1265260e15d831702d2059438e49818b4a024a494c015125125fe00483c28d0316541e086810d490c2e185823892fb0d54048497b83ee492a4bcc2370472003c2ae822092ef150c8e2497580120f022abc5570442003400893a5077d155e2ad855f0aae0efa4b9c201035925c626283c292df176c3ac896d8bba1bac4b5c68305a525564aa8f0907ae53c24b4c8f303cd258e4b183dc92cf0d744b2c533090604ca4b1c4d1293d258633f837a92b71d5c29f4959a79633724abd367287525567e48fcf07a23c1a4a9cc23110b221455d49498b76202e35f856e8d0b202c342856e928f2a441758c16916f22dc66c494593f60ba450a494393d2265c17389e692832374670493f9876015249ec03325d9245e62a891719b124ee0fb899a927315142534013802616aa495c6c30add15362b1892a834306842a68212926f176496843cb8b2a0efa1e4c3c920523c6c1e59030879324dc1eb83c91e2d24de78a83d120451a0e34386830add0c261b8822f0612190c0f34935847a15a4151492f88b224ba499d36b011e04d42d249318b8a0b4a497c45b278924b63b0854e925715a43454929803604d2493c1e709ea04d406e84a68ac3292c52185611385248e18481e692431bac37a82d2923f0f5c7cc491b9fa23c3c1eb8fe09233313c1728cbe91a33f0c4688fbc922f0bac55d491586822b0207fc1cf03ba03fc0a64913825250e225fc049097d2446a4584e6921f2cdc1948c8c921b07fc0d5490b8d2643aa484c19f040a2b642734637845a18da483c12d1d052416894910d1ea60f247af42d59e4a241416a8f26920b0f241e58f288d6b179c35a856e82ef05dc85d4903a1720f6479949018f561a9a47fc085010226da46ac1490296079a1c7c38f11aa437a47ec1010da123ee500832b1435001e3498575000d23e6381872d0b321a5a47ac6750cc6179a479c4bd07b9229618a86c3114923c642f8b3c91df23ac396837a91db05047a448dd98b60bac56048db91ba236a460c8c11f851c36033870c82ef05dc87f48eb8cbe1d5c38048e98462229610e88a491cf385c2238a1091cb075c471c1cf035d238639687230d4d232e47088cb1661238619b83351691237e0cf819303cd237619b8a8691b726d41a08a1a91b32d1419a8cbc91af15fc64a48d5a1da0f5c7a048d383fe1f62468c3d71e09233e3778542919b00d404748cb86823302464c4bd0779231601f859126b9230e2308c2291831a4c7e348bf97e62a041798c00917b169404748bb818603040f348b993f2289c1748a0e916f0b9462a48b5a6be2ddc5bd88b385d227ca458c9cf13960ba44ec48af82ce140a456c1d903a206b2454c45f11511dde53f94070eed22ae66382e718d522a62238c68914f32ec1748c5e914312cc14f4899a986283a44bc887245e4e4a449c51b0a1a2d02441c16902ca008225fc4bf251521e610e85e690bb1b440624837839e498a40eced70621042e100846a81ff03fc085859287c30a2c1a183e08f171aac3c0c59304c517f60eb91a9229617f421d45b3889a268a0bbd01f21de3d243c087870ffe05dc2d990e88f0301041e8881c82ef3d240bb8837056e126c8814177807216243c5878107420f141ed817721dd20de0138141090a03dc06790f68bd315d42f4481d8282009c02a43e788860f9a3fdc57d24311f46158923c8f9b20dc8e0809c8f231aec1a387028ee702dc613473f80e2079a39bc20302c20d140d547298d5a2efc2e88bc28d5b17542ec8d088013002444145958012165231ac0090c690e5600483948cef00248cc467580122a7a331c00915b513d600484f48c5f0024317463780121f420e2c009038916be0048e068b4b0024a3a4545801218da2a1c0091475150600494f28a7f002484444ed8012462a259c00924e112ae004916688d70024942440780121ab206ec00901b90d7e004919081a7002406942d380121cfa0f3c00903cd0786004863725f1074e8b4928c8243206491740f385e613b202fc05f0ee503662358675095d018e3318d168013002403180f31cbd018e06c848300c503e62be889681e7036403185410a7e151444c80091cda187c24a8e550afa229c07983c50932224c04e87fb10a2192c3648dcf019e1ffc3c880f902e214ca079c7290a7e150c39b86a709cd) (q (ReplayFast.packedGroup 6 0xb2c15182cd08ce348647b91bb05e62acc690446788ce383c247802907361fdc3fc915722ba4ae42d390609c5b09d4715d48b1c5327f422d877888cf438c8098f3f20ba0e3406784669c4709d47114e278206062c004802088ff11fc7504cb38c360f74004886c9017202c3968e2e95eb07b44d1499383f607c44c948ed865232ca185c30b15ea23b2596c34106562cb257ac30b02822bd244fcfbd1f863e2c44f8f049c47514c62880331dd538865598ac106562aa270fd1d90b4d195632a86670add385686390c3083e3eba707cf491c1b103c79f4e07882e42ea628cc51287e431a6ffc6f70bc937f660d89048a9b02ac64e430b9fe23de4122901e86130c241ab426d84121d9c1c1423984da36f43b381c3061608e4a2d854c846708cc1314dfb8c0a1c2405b94ec9bf3495c3c84a6f94e629bc53a4df18d060b7a6f7d48b07763a0c2cb82de9bdb4dd4a1482629bd702049484de785b614e416c4ddf8c0a374225fc2db097e0b626e8c0b704c536864d38dd115d108c61188da095670cdc18e8ab29bbb160c9ba4ddb85a616543454dd98d060b6a6ebc61f24452cbe2e98af092ab25545978fb89b1f2b2c2e98ace8c9b036c151464785760b6a2a9c64d0aa6191a001cd8f000537562e9874510f537462278ad49b9f068c4ab4dcb8db6148a6e0c5151479037e06f83149b7b1d9c6c94dbb81b60a826dacdb10c6602426d8c20d0ec60e0a4f7c45d08b227ba6d7c6db086936aea4a8d3c9b53104487446c78d8e0f02307c4590a2e34220f2c1e50c1d369e22e94b691ef23dc22d8441142123de47b8a148c1f183c88b84171f99369635582629b43164c2154d9f87fe44b2619c459088630ca6cec86d0c35366e87083ff1f791b1e36385949b331814a4f4d95a10e45a26c8c45308aa28aa61ec45318792d6622c8b58913716cc232889a9b1b06740c881e69b170dbc06d92b293171cd44c54d858ab6485a69cc2a1270616ba528c441178d036e06d8d38921f294448793709b072c1c2f24d7f8e721cac3534d7b8afe19d437185e087df17041f74c3981be036c61c829c9aef17041fa49ed8eae1a9a498d3830a8517062e08930888f50c4a2a8ad3088e2b9a3d1d3d90f4627b422689ee986b30f42208c349aeb0bcca014d73950e267e1a08335185116ce4d285b3133d35c620b83fd1fad35866b088189adf14b4a5f4d0f9a1e2e9a6b5c7570e0525ae1b7896a9ad351e440d82d29acf0aec16c4d61a5ba217a6a7c7351a9d355e21d8d518e6a1cbc31e86da8a9b15341694d4f8e5e18f269bcb4d1382113c5ae4b118db610ea583c57f0dde19d42f149998d061e4a188c28b062126462a389908b3f0adc2cf46c18a221b0213bc1ef04ed0c6e4cc831a950f2a1c5834999865e2c42489c27512251f3601787cc82b31d3c0ac46bf8d7e34da445c74b13311e460f8888a852f04ac14b459b8eba1e4202cd38f00b114e6024859a847b0aec181855f0aba523411e4467804e119a13bc53904ed03261b380c899df0cd46774d458b224152628c40f07f2433a58bcd511a890cfe6a7833f06660ce458b498f98a2263a6a8c40d0826431a19fcc23067e2cd26a7cb6119b60cc46204d4d85da2b3261fcd0b159e0bcc660491992320b84a414aeb987e536420a8fae84fb2a445748aad04fa2baa48bc2f305d22a9a3bcc779122d254e4a98aa19a9a2a441708aa09a9b0b9c1768c1695374c4417082ed153531fe57582e718fd352e62f8ac905ce32ea6a4d0bb081e42c26a2d0d5081e430a69cc0df03cd34de14983109a67399c13f841d1b2d2d6e00d816916b5247648e8cba96930a441874a95a70e14ca4c7cb49152a263a698cbc11a5f2e9c1748b8a9a57505c53b9403176515c62b887ec97930bcc5e44d2994e62f5c1798bae8d0b1a141694af3970a2bcc5bd4b79974a2de2690cd2114d52c1e583941f1769347e68f8bae9a4b1cb43424d23810e02240104d139a2629aa085c36102160d62021c31f00852bce19c8af28e0b1cbc3824d2194f20c845344d1fa82a2f6268cc1010222008268bc11f24b9344e53c83391499343e5e1833915f52c1e1998331160d34362d5861a99ff19c45dc4cf78e9e0dda67ac1e521d2339e20784171f79082e2fc820a99a318d433a857f0dc6179a254c4a906c1333e3418598999b2ecc8f08bd691071eb444146538bee17e432985aa999751ec92386a0998f14c40d64ca7832222ea652c59512e9328e5d393b11779328630d888d1cf130c62ba88c496932a547e648fd9e7e42c40a090129127232c5468c3104024984235811111f90e4e1c988931692143c67f4c9d841e03120b3c1670a0101de0ea80770cd92c665438b13066e2c621dcc3b9035d32561948b1298df021c0448c6287330a2c1cc45ad8b5a2352588c31d066a2c42635c5dd0bb618643d589010dc618d2274c4e91c0531a6362934c98c70dbc336802103ce037c16e4c55a46e25ca629c29f1dd925fe91b91a5235e25fa628c41507f610347e545ad8b5a48da626d16b261d30fe20694d698771034730496d86de186430b85db12d930e61b681e6986f1974a7e4c1ba0d6090c85f4be98e561cf430d4be197c20f641ea90c497c71c949bd4be19e6a0f4c79c4b77804a23125b4c8cb02c22a325abc49b07b92d0615e81789107220c1ae4b2f9f2a090c7d641fd83fa) (ReplayFast.packedGroup 6 0x1a9c256830706be082a02bc33f0632015c329805b0ebe09d413982690a7e173430b805918d6160c110800f00224b244508eed0d52238431f84db09da19945508a0b0eaa11843f5894310c20bb417086d9154d1996332867908c2221233cc9f705c6266a332c8c313d102e600b80b901b50cfe02d833f0cfe1d7c353836f0cf2016c19f867f0ebe1f2c35386310b0e1a8430d433f80b614fc19f85f798d619746bf433f8ca614fc2c18221001a09cc9c8931d00ae016c3af833f0cfa1a9c33d84db111213b219fc05b04ea136c24b84ed036641ac4798461067d14fe02d865300ae09cc3af861b111a2fa42d58587044200344b181a109db4c4454d8ab505c6313a02bc65300b61d7c02b87cb04de19fc09586a7095a0d7c27683070417082c29f44ed8cfe1f2c3af86a704de04ac25684ed039a075424b849f035e161c9d186a527462afa276c5f709d9015e329805b0ebe015c332861700b2160c635822104d209cc1b08359001e00440b092c91142216c2f3466580ae194c02d875f04d209cc332805b0ebe34341ac875f0d46209c1af800f002208eca4d81b9103919e63af86a319a119962fb861a8cb71b9c1ca40578ca6016c33c865b18d64c7402b465b8bee1d7c332865b23862afc35186e51a660b4a33cc6531c46160c98e889c8bef17dc2fc80128ccb2384380465380b61d7c332867d0d4e249410e89010b7a09d410e867b0cf2194c5744c3b9fc23f947c880071f5130167d28f8d1fb6001c7ef4b91812224ce047801512652ba626d8e19016b1edc6d780b507812a5653c942117691b4e9f490dd0da64352547ccc1159e0b9c6324a6798fe336a4b8c97114e526be5ec8cdb063a32b24bec33714c125c65d782e7172125b69a18a6c92cf3bfc1238f1c92cb2c044d5844f15f9249602d865326a51996332805a923f07ec111491b898e24e4956486d90da2a3c6a689f291eb299c53b82e514c91f4e3e983ae91e726bca6089b4918f231c65d48d1941e233e51382f31339019e30c861711ea3344253405b80ce016a44cc07d09e713cc58d8a5505d62ce244bc8d1123e246a436d3d5197d202e3938d8880b7016c71186170c32160c40584e700ae2bac25b88f50b7a3492405ce230c2e016c13a8033011e362470c44ef977a116c4e843b5a9f24cbc602406f80de0fd20d0c1b91c1622341e5406780b609d4139891100cd065644c8cba80cf27f43bc84611475016e13a84ef076a019c277805b07ba185c13a8273043621b40ca896d101506569a088790b7a263c4b381a1032a38a41b7948b050a00242a183c290db09d44be808f002a3624436406789de09d403383b584e60ae650c845b0615019e277805b07ba186430b858304e6019c15c85db10160dbc53f868312d60ed447a86b907de263a405c2751c510ae602d83dd09de09cc03385830c32185c13a93410bce16fc2de8897101638a414282b8912f160c2f385bd131e16ec1ee8275124a259415cc5431a42227c2088d9a80cf160c30c861704ea02449b5893d0066023c00a80671b120ae4436d3411c560f0a352c5e70b7616f454a898e80ef0b6c16c868303ba16f403b46478f6e077416c458b83ba01da2a1c3b707da1c7227cc341066a2502277c05b09de160c27c8221001e12dc57585bd26fa141a27cc05b0b0613bc1ee86190c2e12dc57585bd11ae21e437e86e900ae16543528697285612ce2598543059513be02d83dd0c2e09d4277932f01224c74019897d011e4d0400a80651b120f0c47984f91b1913be02d83dd0c32185c13a809126d609a49668583263a00cc04780670b160ae62ed927b09de191c9cc82b90c6d191e38181150e5a2f3c16582df240d18de46786e30b2a1a922c5c2750066023c6c4801507ba4d044b844f9987609fa277c079034a1bdc37482cb12d618da15cc1d1035d016e02d82b903c90c2e436830b0b162aea185c2f105da336215ccae90572225c185805b04ea2fa45f1853d034213e43ac84ef18c60a1c3238d2a98c7069c13a84970a961a4c71482db057628644f98081056e3dec2078f8295d3016ca294abf9c2a2afc20d841d21a92afe7dc84191f69225e185805b06d60e041bf84f997c6079459e888d07de35a427c889695231aec1ab44ef86ba13bc4c1cabf06c125a61ae898306c123ee24c870688cf23ec19b846682d725a4299896502d608da4b4c965154a2a52185c05b04ea2f8c13982b90616514c71482df03aa0b7c218c1cd29550c2e1ee8be904ea084c18583b7111a1d64a29853d03ca2cf424b8533093210c42a583eb270225a43498d2b143247bc040889e92d30b2c06d871c861709d44b4875928a614f40f28509092e14cc24c854b27021a4c6d091ef061633324b4c27504262f8c5f4861b0bee079459e8dc91ad2225e659806f12d10ae6134805b13190abe15782b91ff1016e13a803300b64e7ca7c8273295a2fa40dc8be307ba0024548918915d2068c45e81dd11e6383c63182db00d6129c15d88969c1f4e7c1ee800911e624ca6ced313069220aa574c033273e45c44fd4a9184ea4cba436c9f318460bcc548458b85de2ba2233ca1b063a283202dce23006609cc1e2827503722f8c1ee809126d624f40478e2f00b60054033806b1c5a21b46ce8d890eb20f0c2ad85650b16470c9a681150902119c16082db1c51119e15282750c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8c1788b9480cf0adc02bcf552256443c1e8911a808f011c26f8056808f011c02b810900ce011c02b81ff23d6331c13a8057008e478c09189bd03fe47ac41b87d9020e019c01991c30c86157c035941109020ed40238067020a015a083c057008e041c0338355020b14c48f3406780ae011c084806700ae011c0ff827523d620dc4de91e322ca1f64136810509660e4c0b581ad03420d64019893d238653e4321855f00d62d6c63487230e5e265a0d0c057008e019c8f183c5137a12cc0928767034105ae02b804703fe45941368105103a019c4de91eb106e1f648f1812504ea0ec42938393035216fc1e2823902d60b521c9c057008e07fc8b2881d078a478c13a8867127a0e4c8e1410580ae011c03391e3020a12ce1e293412776382a082c057008e04141368067137a07fc8f1812522ca09d427883b1878a1d940d043938ab64eec6fe426d97c2019a0b5c76703861b1a082c34f04d9019e02380570212015c082804723c6019c9a088b7277609d402b8047106e49946138e18820b011c02b810900ae011c0ff9165020a22dc0b58273077505ae03388b700ae011c8f181ff23d606b40928837147201ac0b541c1914e340a0b5c27524ca13ba082cb1700cf011c02b8109020a4d9402b804703fe45944de91eb106e1f649a0868b00ae26f4241858300cd04160e0827300ae011c0ff8be317d2490c0b58107031e49b408283ba82d705ac02383930eca3d7430d888d22262cf21c9c04702d6015c4338be324860704134827304ea14240ff852709ba125c3af88b9077614f459e854b01024b2c15d8693210e0e4c6008229193507060b59452820b156c26983dd00120f0c08288d482d709cc02b8047034a06a401991e30c8601ac034816b137a07fc41b916504ea06e41d88e2f0382138c3298d31151a05dc19fc40f07fa43820e0c4dd1c3105ae02b8047034a478c019864300d63142071c59311a9011e02384d900ad011e0b584cd01c61bf42ee8a5b00ae176c42b827303820f143ac8e0b0c2e0cfc3428ddb0d0215042a28015008e0ec428392fd22e632ac1ab40e3896609d402b816b099a17742ed885704e607043ac8be101c616fe95e846110b5038e087866b0596129c38180e3240d13c622b8453120112ce266816b0dd2015c2ee81c1078a382c30b84b324da08844de800d0d0112ce26681c10c2e382c0b586e900ae17742ed88570eb2132424c89bd0966376a19fc36d137a0b141ab41c1916e09cc278816b1c96015c13a833f03820c6426685dd0bb61bf437c8857077622e415d8c0509b2116c2068d0322b22472290c5bf185513360b588b71c9607943ac82750c36223459e91130a4238620e0ce4b09e209cc45b8275067e05ac3ac8057038217742ed861710ae0eec45c8269099a1c045db86bb23be0b0438147019f7a10347e044cd87761ba444f8bb706da48448ef82930d0a376c21d8445196a33ac1748c5c838305ac02b81c124861cb4380849724ed07067258275116e0cfc13984f102d6015c1dd81c109991a9640c934c8b7f340c1778cba83831aec380939923d60702278ce4b00ae04dc13a860909e222dc19f44f19f6e3ebc7818f890aee00a401f85911c3d05ae0b584f100ae09cc26c85830bce16ec2df88f320d6114c33244f180ae13640b58e4b00ae160c27891f725b247ac35244f180ae392c0b588970b06179c2de85bb04e616fc479827509ba0cfc1dd88c309e2366a44bc16b1c96160c44e466591fe347a329d1eb106e0ec446443939f263e7c7c380071f3505ae02b839302d6133c3b2866482d70e4c13a86530726392c139826902d60d841ae82bb124a07920b5c897103205ac07044ef876238621c9c05709b209d41c988b709dd0e4e13988d11c96015c13a8269116e0cfc465889f06c20d7415d82c7124a03846028819122a0e4a492c5330906016a48ccd73163124561ae86c511e524064a28a4291ff23fc66d8341166923fe19b833516c123ce45191eb13f5225e85f906b0482225a468ce4b28a5230e5db88cb0e2e34c245bc4dd00ad228e162836090b7216c4f98c2305d2305a442c885056e0aac7fd4885a0420aa484e485b916e0b841778c7c90af1a0c921481d84e622d239fc64323c50eee48c83ba80db01b439f43bb877627ca3afcbc11a5e328a372c0ff04c5194e229845713a90eee60a82e9184104160588104829305242d292508267035c2d7405b930a2064099405780ae135c02d420b841625f452a420b866a245202dc05b0ca6015c13a82730b06082c37285e7077616ec2df923b12d20d843af87cb825e359a372c20b00b6185c2c1805704e6194c3b282750bb61b943af43bb8416016c30b858300ae09cc329827526824d942f385bd0f9602d41dd8e0b272e23444368a3b01021c5c546923b0122227a3e5c20b04e6194c13a948b0ebf27f422b8a3a8dcb25ac34186e928960b7a351c2eb188d1a8618282d88cf712ec6ed46799146250a332c3c5037222345f485411c1513365db889e80b7015c02d87650c3622340f28b3d0a3e444a1dec4cd0779194e5f08e2300ae09d402d84b715d616f46e4820b04e609a42c188190bce14bc37e833f23aa2edc7d6453f951a2e9c5cd8321178512b64658d0e867f23fc42b420b89aa015a02dc05704ea48ec04840578ca60cfc02b805b0ebe1f2c137867f0256) (ReplayFast.packedGroup 6 0x2c4a5aac90f08b21cea5a5c49d07b91d463a88bda964f2c9c57d4b338bc616f46e54b2d88aa30f2593c45f16052c8e034928c96330cd49e34b13977e11645de48cba67e36dc4654af588be243a574c20115d12bce24a83dc95d348dc0d54abb8a5a2f3a265c4cb077d2a6e65e8b4519f61c446844a8788a611545ea4135809204d2537c6111189258e68a91aa824304844c24937821a09d449b48f3a84a2ec218fc31f11e62c9c18e8b3291e70ca419a8c8886370c6c4b18abb11e528e60138c309467043413a8a6e9447043413a8acb08b22b223b7cdc517690e261c480410edd26f6934928292b3160ca144935a64a16a245ac241048e38d20c7c6d1031d1c4e3898698847f075c11f95088be316541e0406380c64b7a1fac43d00e701cc1fa85f08337066c9bc48a1a7c644623c7d0a1223a44648348007218d13f62c185e287eb13f41fa431f97522bf418f8b9c80e301c406d830d12690436519810d01120424043878e840f524c5ae410f968a11645a1410d821e0dbc103812723fa04344c08a32891f123c450911b0af24462450c5730aea44722d6ca8711410eee5118afb06622e9a087c3bb021e28cca33883709b21374264820704ea28e403589588777137c26e85ad153626f424c849f27221c1c13888b507762c5a45acbe120d6246445a49bd89b21374519820704ea00cc110855b137a1e3c03593eb04ce51fc5794a23865e0cec5984959916e1e2a2d6c2710b590b8617082ef19011b7e8f089588b5b28cc06086df021e0d5c1b685ac916722cc60c46df84e2288c519820723fa47ac26c812500661b7c034806b15d22bce26e883704ea1edc3c54ae98e5e04a44fd4a2386c20d5c35d8a33006608843c7855f14450b2616487f6914322845794987930e0b2a568d07b048a435255fc2b726652aee5cc832515f11dd61318ddf2911107e2be87748837106c7e78fe108323f6a20dc41f2232106c899441f883e107488a4ab78096220a519c4dd09b228ca550c72d0e4635ea4b1c96311e529fe0848a7f092a39f254ed0d3201a05f47db4a9b953616249d44a9b840e534453fc49d029929ee6198c3494b72d1428e8d0894a311246334a33840e28be13a91af0f1513c62f2933b09e128b61f38a5117a9288e0348b5a910f03c444349f581e227d40f98a149427077407285be942307ac57a4a0d86460cf45064a0b8b2e0f0a476cb2d11da2d9a4fac0f1110e2aea4bdcce712f5267e2078f0e92f736a47e2493b8a4e0fc20cfc091033e22f2474c5dd0bb6333c47448a1933e2c62374d33b03b650a434589208d8f1ba49e184650d8d221e0fd893a8ceb00844bd808a8473221c450418d8cea08e208bc18d022d05760ae84a693df01f45b3467b8b7619ec33a45458a8a376a0e2c6870389150600680170a8127a66fa8a548a272a7455b41878a3a061a288c51325c62d842888b549327264c51e8511148926e695a8b670a323502464c8c913e5264e28b850b147d25ee3d680e491d30dbc47448ab932622aa3f3c2f112f51e2e3f3878a8a27146428949a7882635c2240c481174918e62a3863888ff149c23f46258e921892119c0af0465170e1a38a1284c3170c13048938632224a484c1ff1211265e1008c6e91d31d6453f43b984020ee2437c8e9114917ce035886e89f30ac42f942959b5e10dc14a85be88e713e4279428f851e1a0c16f86ab08e5264e1798bf48a830edc44642d59a6e0b54232854092fb24bc0c0817f1eed150669b854105a90c46149831092c70cec18d83231645254623982de9293003c9dc4481865e0c8c19e8c908207044c081802081bf0a7c06f829c82bb06bc0ae81630901251662289f508ca3102497d005216e05f47d644ef89de0cec1988bae89df2c041978b348537035c14d443183aa10c214dd33909de0a6a48ec4651355242e48590e6922b021404089be92034dac048927b054523fe6ca8dde8d2f4cec2f285830d2e23fc3ad94bc91ff160c2f185bd0bca50a447f858326ea50a43618dd104f123fe8ee81cf103923d60fb899291e70c6c60e8c9516f50986130920e91c7238c22c845b13ad238e4ea845d17a917a634985e891a304bc29d48cb92920c52442c8851c09232658982f3149d144e28e85129187304ca5c8a0d063e271245bc7b7086e18041e0408d91ca0232453c6c3113f16fc36d87b6913b4ecc0d648079c36201a44bc455087e115c51746438c86116422d8a48911b16fc21d488786da0a6a374c6e9142d0ed600483b490b7065c71345138a2634d2374c6e91429208e21d85fd11c520763db86c28007000c02a45618ac2269a403d14108ba116451147d9910e129a3c5c95108b244ea361c92f0d851d966df92828ebf3d2c880865121d51c0665e8d0906722d12374c44d08ca2842363c451198516ce2d98ad108a22b9a361cda7145a110c9e2468196b229ea329c465132110be21783dc8c87291422e8d3e8c73222c3a387511a8516fe05888228a0f10ec058850686f31c9c1bc41558e4a05522a0c44d1371066e9049388831f066c0c781e689e31a5c38144ef8c7238ba266c17b1fb512ce514845d1a110ed627083bc87635164980439382c61402188c2910f150116403804485ab34dc4df8451169509b661c829e847316542b741a193de28ca0b5c10923c5048e3618310820f17148cf410591ea)) (q (ReplayFast.packedGroup 6 0x377c0d281a30e0e065c0c5855d0da600c42448103002e002405987810dc21cbc2d5829b1d422a2418e83f70801040ea86926d0abe0154023827909ea040a200d0b72162100485944f5808e068c0cb818b0da600c400a801b00ca1e0446a87350e5e38bc90682db09ea1314261880680ab1b4c31d805523951ba624c854e8da7126403c849d045a09fc24f8801081a35e47748e431cc23b7c1ea80068d23103c13f464d97d209d471b93908b2b1b4c85e90b70d9e42ea2a2cd3b05d631e2278cbe926c112068b09282880b043413a8d8f14d90c76240840518522e1418e8c1e880b1b245bc832b066e30721bcc37913aa11044e94379888a116c5e2429b82c20a6c1874261886a098421b411783aa076449140d581aa045a0b7c75d0d210256262813504ce53448d284db0dea1bac01d82750b064e3c0b784710b7a0f742538df10b2a02542a2416fa71e160c90f816f05b21ba20b7c2bb272654342534135a63a04d41bc83550dd600ec43a84d5021a2d1c13a81db0b02101418c80790b9a136c9e3816f0e9e018a1bcc13504ea4cec0ed84c507ba160c98e840506aa519c1e1413580760de406080c30e6604d438186b909e104d63918267259a1d0406191dd00761ccc26a80c102aa4c7410d813505964c7410d858300f21734086827503b6101494a864d22b6265c5a38b5502df28b491493c6826b4c742c1803b0e66055496c811505b647ec91084c50182030c0698b4b021a04d445d85a502de12249bc44f19c06148c13a933b09e216041ee84c507860784006801528ce216c25346d58ef211643bb46b5821a09d438d93c705e6018a202c275166500ee579852b0a621bf4379869104ea02ec1e283db098a160c99d93750bc650a42de85230786003401d9467044248dc4528b551b361d7c2be91ab1e0a10147a14691841a0e0a238c5bd08e118560fa8de080f727cc5c0807b16fd0f8e00285d30e9617b419586b10c2a1a441f141c78bda174c0e3422f87d208bc14587350e5e50f230ac6b10e964c2c42988770c2a1a4c36c45bb8ade1aac11945078df627b2275c57f08060e5220cc5072711100e2dd86b487d3006c007822f0f010c4e0bd80c680ab052c02a41498cfe27b207ec10d01fa18ea02ac10d0291000602a80012a1a428c57d8fab00664c748578419080642a458590a480ab015427586330626031c84c800107d220446d886d500fe36d47d546d59392265417189ca8627015427587630706072c000909d04ca2384189897920ea36d41208faa89d7000484c80550daa09cc27587850eba179485785d50bb2123464182e518891e1602a909900021b5427582710706364c104809127a202047d546d580aa46f4138827311c5015685686d504d242640008f312a1a428c1eb857700521b54128826720a200fc2c8936d0f5e1ed48ab8785108a01548e68137282e1a5c2ea90ae8dab0004a8690a321323cc401490ad20a2011c1eb803f0b2209e405d810d00a61dfc3c39157109a4a0c8e682cd2689000e05f8a6e8003000c8578001082e3eaa000c001109620a2000d05115fe000c165909d04ea02ec857909904e242b479885730b222bf430883d923da428c00088450946455c854870725061b541738cde95ff38dc801884b800642bc84c8f31004e0504856905107b2164401f8055109647b2001c00305962bec7d58e3700060b2c8288f31215a2bf424e90a295fb00fc05d865080073cc44148afb1f56160c84c814115fa428c25087e509ba000c2f281db06aa02446e584d50e35000e57d8fab15fa428c25083c5105242640a08027054a09d40488171000600fc8284afd95f63eac57e90a900662c042f282751dd62bfa580cafb1f562bf4854803306aa488457fc40121492bf699786fd25112bee20a90a9092a104485143cd84ea0f32157d31917850ab615782ad2021186e3ac861a9047208c8cf494d8e4a253257cc6bb27c1227644e81b28e131dd43844add89763292532cda504f129360d8815f020526ae47086fe92cb1cd439e8379160e1c1203dca6500f62e0c23289c901e609c45bd407b84ea2724532807b04e62dea48ec331065e031a399c72b0e661c0a063c0c7149a04344d584dd09b22bec2308b00818f031c5ce444b83ea19c41798de0818f135457d80c709ae2c12063c0c71356118c58184c315fe4e145d240c789862bfc22582751606135c58285a30e96112457e83ad07462594063444b923a2bec2258afd0bf61154581496585e62ea2225c44b08922b7248ec91d17ea04342718964923b293426a8b01123a2c9c581491d95f224725fac5fb1606135458084651356043457c8a4c964f09d42fd896495f309d45818b2704e22be45fa8b0501e6131457f4bf584ea136c5934ba984e22be25d2c27315f12e765ce8b0080f701eca7d4b9d88b2116c56ecb0304ea26aa528cd01276232f20abc5bd15b905160fb815702890dd61768374945733c47a648a9821a09d451543cd9762043413a83cd1725111e0868275088e4fbc1738a51115253d2528c10d04ea111c1738c7b14a2317a2cec66b0b392e662078e668e0b1c9c3824b978562494a25ec4bd02692e565df89d108ca2ef25b3c0270005050e0a18b9696b7418c6f590e896b32ea42268bb08ea31d343a845c78b8e08ea589c49d03c9044610081b1020204440c74a87950e) (ReplayFast.packedGroup 6 0xa401f82431cca387472783d7252209041158053045a365c3bf8e3b0da64d3c3b5424384fe06ac98b804726c202ec0868801007e07643288e7f1c6609041168db30da6090a12ac03f005215dc2c883d71269090e400836d06de39fc12a8e3283b34c5c400836d06de0dac0ec82431cfe38cc73282871afe4e645d182559bd2391c0a082cf05f22a5a121c65910010766400836d06de0dac6b28d631aba0a1c6bf8ba31abe0b3c17c8b86835707440ec836f06d60cb402393610176043412183711aca358c14382551afe01e49cc81ab0626355212ac36b06de0dc46b183cd021a09fc116861104a90dc608680bb1002164413f857706de0dac014803f07ae014c3c3884d0b521a341438b9884ab20042c8857706de0dac6c08e6704aa0f5c143868d0901090e13f8801083e08b41218d8104aa00a401f83d71379090e2bb880106da0dc434a8d531aca4c4c1218d5c883f15dc400841f048e1a546b2441f86da0dc474088b5264e2a8a196c6911ddd09564008e771c9108660eb816303c106062df843682ff05fc80f8f83030240fa07cc4970bb5027e12182471f3d01861ea80f8805f15e43108027083e1fec62486cd0d961fdc01787f8807b00cc9db402f8f9a03e40f587c9172e05443e88621019a08640178387013e0c042da883b007a1c242c6832c807b00f4030876a813f19cc1b3811d019a086401783870fbe1f8c3ee87d510d207244278da327da027c2c6860b0b6209542fa417f8e2605fc0bd8fdc8e273f140be90fa899b13340bf817d1f85133626690f88e1b00ac013802f1e0d1c2638f887127d91bce0f78dd28dd7012c38e441f883e0272352c3d90719067e38688bb033d1a5601483d70baa2312330cf1d1e5e3dcc3e68f528c9b00cc049464b8e161c4a31bc2750076179230bc49508263f6a303ca2d04ea0de22efc937021a09d4970411783ae045a01dc6f70075177605b8708880f1b4c20345c78b8e493a2edc3470cc105960b28b488b7327d42a388868b4f07c450845538a8a4bb2119c5ff0465151613a8ddc816b1b6c05a450596d2224a27ac03110b513a655286a4875f08043d9420b8416344a022c045075d08ee22e844519d101b6036823a840f081c22c8441169912463a587451a15119e0f581ed03de266a21eca3b13fa118c3bb442192fa24bc7da817b2015025604a84e6881750248de440984520ca495d4401892a21aa1f6c77708be1de20e3c745038d0e262dc8606827732ec2328cbc81e307fc53f40cf81e240b409d80f1205a033c2c183f90bc616f481c4385826a1792112c10d09b2201a10bd19b0a0903c678f80f11f0a085c82380cf08e240e424a84092081085e822857301e23e1401283d9017e18444628fec81e3411407882170c2216048234217806a033c3088217208d03c601a9045019e40442c48221054a3fb401f83d9050212141ed84db09ba40f481985df105203c4404876d0efa211494191f1059a411c3bb82710d2d03c69a388472072108424840cf81e240b4067813b881e411a078c13b1f0a03c47fb80cf208e09a440c840b207104ee0788ff704ea00d497640f19fda3c7c13980cf208e1824a86904517c640442b983d905fe0e14422915725060b3416788292042090c69884dd050d033e1128f850b9a09d48228273263a160c80880470942024446680cf09ba135426d85e707da46ec714837911ee1a5409d82f301e22acc91442258b06411478f802500f209d430486170c320f6405f8fed007e164402984110efe1e1c8169157109a5434112855104e60b343469011117227f445882cf23d620a424a83db2042243447c88da86470b3c000421789421f942f281db026a13549b588a682bb033c1408046819f011c24e83230cd613741e2815d09b60f6c24284d5092a0a942ee87590d9209d430482690c2e09cc47488f9069648d415d82170712033c71483f7a01a00ac7db43898aea0fd442488510c96154c8d886210d26424a10bce2921ae10547dd40cf9c5241f480690c91e7243447db821700ba033c05f838887eb15d42a885a726ae1a4c6a2438d817e30c2191c39f0bba08820aec275012214c40ae81d903a2193419181ae82bb185c13a80910a6217743ac815d09ba131402383db093600d447c8275012225bc499415d84ea02440ae832386aa4c720aec3f704ea1d6404885310646128402a852f0bb606bc472914b02ba18dc1c6415d8a6206bc472852f003e05540ae84b507ea38621fbc4a104ea0154048853126d61d640ce83f70cba480448d43f784ea02440ff81cf0bb617743ac84a100aa14bc27386850dc613a4484838d887a3862191c4a100aa24e2164cddf29ce1dd214dc73b15ea2eda13ec991294d069628d8dc080ab015404841a38cca230c227831e80ab045402a410588ce276a07ec54515c9038e09782d880ab24f402a8109091201540d180e304e64e6498e81a50e0e49b42af950d237a18cc6c987250e4638bc90682db01fa040c85a90bd217242c485d90771e66414c1c6861f10e616441644103a7a24f3c082846504fa279c4fc40fd8e0e03f42ca93d1279e040c082c9f308ca251a081c33d020903f64a280fd141a276a07ec0fd17ba11945ec40fd864632b42328cb081c701540c5950d0da600c40238279020603f40714103a732543498e926d0abe0154023827909ea))) (q (q (ReplayFast.packedGroup 6 0x377c37886e7038a1bec31f86670cba195436b85bb08561d7c92881cf106e19bc2a781ab092616de3d18a3105de1b1a249ca311bc21b1a1afc2c30de22f8c3af835f0bf21952161c631057a0a7431d82a0853b18c40188355069a0a849b58031069a0a748e9863106aa0a8400d82c30df62cfc1a9889d039e48b4131849304f10a76318803106aa0d3414e82a102560b7c018834d0c620d54150801b053a04ac2db85a90b96199c4c545cb84ba08da2dbc031069a0b0c31883550df622740e782a1053a04ac00d852f0cce0b7c39a898b046e09a440e44938936011a018c0310eb214c457c849301f64c7a249c53100621d6457c82c3179e49dc16f40318a62124c93b86310b6e49ec976801100622f3c07d82df053d16de93b863105862f3c2db92ed00220b7c15145b78e0a49dc3188c930c6a2402169c6e30dde032416984670afe50a2064c0c90df21bdc249c49f0365032624f85b704e216dc2498e030e6a148c086815d0cde197431f852f01921c3c38d93c705de1852064ce030a4603222dbc15d0afe1be437b88e50dde364c6f68278892718ac39a86f90dee504470985b70b7a165c2498823036516061d6869484d7172c2c04005800a09aa017c005005d1e1e00291388f0b0014985477d800a21023bdc0050f491dd600287a8839300140e44771800a1dea390c0050e411dbe002884e8ed7001441f475f8de21b9c16941ff83fe47ac0d6473d8eae26aa0cfc19f172a11842318bd48e73154c0ed89008e6723846b5473193aa0434539472b848a426a38fc5a906b91c4e5e189db00a229e2236c5bd08da3baa384c6db111915f6163950c813b15f404e8771111d1b6609a84a0875f02b41d792e48da7149c75046cd89b60a02350c1b923111a760b08345035d1a5696e82788847108c33b430f861e0c72348c50910d51a1698080270ced19ee3a2924c8cef4cb402087308c97192c383423992d608e2331c287113227f232dc63704f119465128a47134a28dc9c28a168c972a4437f46378c06098a31ac95104f109ae09e814104d518be19d80ed03190866208840f1f21016602c82188c53016456e43b580b20ed2275c05909d5044602c81108be301642f8418f80b2063a038c05900e1188e02c867a8c3301645c844f580b213d2099c0590265182e02c865a8beb016446f45c180b222f22dac0591b7516c602c8d7681b7016406d43af80b20eba2d7c059154116a602c8d8c8b4b01642e043ef80b20fba2cfc0591261163602c8d828b0b0164490458180b21a122aac059194d144e02c89748a0f016449344f780b225da278c05913010f2e02c83ca89570164469448180b222ea0f0c05903c1002602c800888cf016431a439580b20e5221bc0590ced107e02c866287770164317438d80b216ba1c3c0590b490dc602c84aa81bb016406e436f80b21a72069c05901a50b4e02c82d283cf01640f3419782a6188a0cac19711ce06520cbc19508c2385a0c5c059031634640cb800886db09ec31f80e705950dae162838280030aa4000432d97820bc453640b980b234e400d80b886472efc03e8b448627043413c4043953e010a17cc1f51019010e06380430edd0a9e27b878a850707ac9fa427f878a2222130d2dd10320982129c0351dd506361299013031a407c24a84132035094e0c6840f203d067e5ca93e513ad063678982531ef209fc2c087e5006a1284a31805915e6067c31b809126d614c49b285e52682227c30c84030a72063213fd005202600a480e83d704a63de480e840d07f2406c80b85bd11ae37dc06790190d26187c44782a52639094e129901d2a1a3f9c01f9005004a0f6405f80530efe1e1c8ab884d250617a416780cf05823fea129c4112025090e1dd8b7d18420cd458a409f813e423c1208fe480db0164036422b8c961b620efc2f11ec107660ea86a080bb1a4c067405980ba0a0402c41d18c523802030c0250c221a9202ec1df03a20174369814d00c2136c11581d8845b22ac2898ad484570dbc1b581e38ef238a422c82750eed076602e80591ac607643f28e59092a0fec73041d980ba1b4c6e680271cca0f1440084f11cce02ec2b98a6e819319ac53d405da34a0174030836f06d6365c26d84dd1c5101768d2936103b200948d28801007e018400283c5042a0dbc1b58609017e014c278877f0f0e4c5c8ab884d09b613742dc89fd1cca38741c688c525064db42a8805d04a639ac2aa876b273203246e641d980b20f6c6a981e30e7a10ec1ff8d6d03b2105c6c041d980b238449c441ab88ce52644f4406180b21cac0e892c280b301646be805903560dbc1b580471ac64d8408680611aaa08ac54481d929f235fa115c801058e0aec6c3859f1abd07661b6836f0e720dac1ab8a8906b2141c4564059808e01649b08079234901861b7836b058a4e646bf8a8880b306ac023936104fe08b402c8db31c8e399436994f91bd23bd40a0806080b3043405d8801007e00a41b7836b07ae0954029868d0efe1e1c8ab87ff2506076454480591731076640082c7058a07641918e6a83b31fec3498dcc835706ac13f880106da0dbc1b59317008e4d8405d810d03b208ac6be8d651ac635742bb8591048208b46a98d5f0da60a9c16782f91aaa311c54b80cd07a60bcc14185850b5108ae13f81ab008e4d8405d810d03b24c5c1c38801042a) (ReplayFast.packedGroup 6 0x6cc0d180c907fe43c2075d1bb294a23dc2dc86070b9a14440d98319082a48a203bd50d057601da046c39d011a217c07580fb07564dda07dc85f04ea46ec11386a101f60404288899303660c64303827311ee5294a7087eb0f76269c1264101934e3f7207dc85f082a269c6cf40eba6f213fc9bb81b8811b2eec3b9823e80c30e3407580fb100e1b0c08080350936121424e8495073e0e7426d92bf25ba238c130950d020e150421d81d7039e284c0d682bb011a255413c83830e4622bc030410791c61b0c393872f1aa2371c15d81b312aa09e41c181cb0a0601862888061013e1a4c56c913280c323040bb905f1e8a43e403090fc820311c49b1843481d703ec24a849d006a0e3414084db02020eb41388c55040e043438d80eb0c0e11c435a8235020e02147da410782fa04162098fb881d702ec30386b5046a2a7407580851f663ec40958f02820300d414084db01f60e34080949704e2099ca1986b515b5040624a8485006a0a0491b872f0a061c9c39a849d18aa534426d839d01f6126c1f785b1210e46bc300820d08e21cbc393810d0dfe1444397873505be27ec36a8113216d03ee24a8035071a130c26c84d708021354080810523b647243a08727075a05cc05d80fb020e32f46748d07159633cc52d8701169e0bcc1be844b023e19c492f856727ba1fa40138c310f86153412d8bfe820f110c6768ce3158632d4675851d1e9a0ce408f867105e61fb492f856727ba20843424105871a041496e840104f1041626a840109ae136426188970476287422186508203135420084d709b2125424e8035071a39f42978205084e153c2fe87250bca315456d82df087903ee22a843f1a22346c5698d1d10b23312064c8f7020a0de204ac0870cda16a2046c70707561a5a01ac0c9006a01e41c682810b125434242810709b6137424d84d5098a023418c83fb069e0d5415d81dd1aae0fc4303809504ea4bb430c85b9237623dc0c094a50b9a48a204ac607278e1c6c0fa8063111648a48d9841323c1023614080c909aa126c26e950d09b612542c4849d006a01e41c6808d05962f3c02583b90f5a4bb412985c126d6040459581e901f60eac1c28167012a38a20b3d1bb11ee52940b3860705be262c2e68105a4520cdc082416785464d942ca8166870b38bc93588790371059e08290bb082603c2082c10508b626ba07dc495093a0e345e7804b07720a0426a86c2819300d49db82810b121254a8681070122024c75f84dd09361354262827104ea030c1c283871252060415d828b01f61444064408d818201940464107892a0e340b384851d420e4c3978407020d059e01a94671d7e12140b34407875a094a1fdc555033a17021c6c3db05010e260ae85e2847f421c97e9327047e1402180c02b004e3c1214ac5e51bfe1bf434b40c98d0243ec1fe90f080b3032402c418193160b6a080c03504a60a540c082cb020218ea0b2c1650d7e1c2207bc027059e050406680f70f120ae68ab87c91b724ae20e4c15103921f8c180423585723ddc11a9007071a1f9480483fb07110e3611a9007201e104c1c4c49520150ae611a9007092a1054805423588223ddc019840f07f2403c804858308d905a62ad856310ad04be101869c82570f642114113808616b40b486bd0ade08d493540f19c5242da04ac09502260afc07881b3092a011a078c04700f2044c15f8dbd04ea00c42c4948b247612542dc8bcf11ca09bc16f80f117c60f6c61385cd0c0e23dc8dd94a505e63884914411384ea044c02a80472a1a126c165411388620b62064d4a905e61a8a02ccab1191d00c6018865d00b217dc08940598062136c064801f82560d5410080310cba1d5c33e88e10b5614c461b950d271e4c7400f805912e504ae018865d13da14c40aa41138a621cf2064c52f100d0256a8680468063324c297809500620d5415c4031812a154c6498531006209e44b2811324ee03240aa4113a2b6044a018c15d037e49dc01882da82270b7c4a881cd03ba45342038bce812b044c04a85310aa604bc095855301c6080416d82d9256647cc0ea8d23035a12940f2412f8a62186c93b915a825714c40e291f322b61eb409785550256348a097c201162606b2089c531022502562988095022702240899237026102562a982d30c560d5437a854524f609d40ed933b07121cd404a8017025e0e3416c40958aa609d499d81db05a618ac1c486890a5e1eb404a438984ce0b4c31583550a8a49ec10082750b0a0e2405685b505b518ae298815522b6186e10092791a4629340d9455399262a241aa861b0a6203ec33594bf022a0b2c10d85530e7249ec36c89868c37324c54483550a62057407d461582a208a44484399a5960d241cc45f982ba332c0ae861a87570574350422b8e8a0eac434822b0d3221fc38c92da87571d1442a887d0755172e0868275163a29741738b3681e348ec273917f01e1124e24d84952269069642181a5147e143c522433181da0cc40c6435f8d7648dc18a42bd88b20c2a0e2c6310df61bc437c86e7057a071408691db06be199c24986890ebe1b6c1534493986e139a1afd4f90df61be45ab83db03c9071637c849b038a1bec0f242bd857a1bec37c849b03c90af631882bd25ae4ecc37c848103890b0e52f8a5505de293a0e2c2c3068e18c415e829d0c760a7c1af830304f2)) (q (ReplayFast.packedGroup 6 0xe8204bc99f1e0d013e027809713ae135422b8bbe812f135c26a8bdb033e29d41418bcd177e4e14170404f97aa013c0b8851902ca09c4471404f818e025c5d88403018e013c5ed8097176254145c184d702fa2f5204bc04f17b6031c0cf809700622f7411185170289088e0cf80c7012e00c45ee874914ea07d40278bdb05da2e0c1738b9306da2e841908c590fe220d426b822317a90db61a48716812f013c5ed836d012e2f721b6c04f17b6031c2978bd52762136c0874097812e051626b8bd4812f145c9d8404f818e0a0c5e6819f14ea013c5ea809717624e142094097818e013c3168bd4809f013c5ee809719262ec204bc19f009e2f740188a7505062f34a7d93b10fda142c4108bd1075e4bba027c74d033e29d40fb8283179a047c0278517106620e443487f303be53ec5c18bb1069e025c5c982eb07fe05141b6839c812f067c53a804f10721fcca7d8bb105062f343a6883310d2077c5c1882126020e8c41788250a2e07dc08f83e125aa2e843938365080e2f44220924502b62f1c1ef80970ee1101e1418bcd033e29d43a6804f106621a40ef8b8310721fcca7d8bb125aa1c8c41092ef08d21b4a0bec19f14ea05f420f416597620a0c5e691e102ca4ec20cfc4d9021a13740cf42838506132453a4283898a101c14182e184e22ec2141c4c717b6130c05d8bd529f61fb43ca87d510d210641e282f917260a0c170860685f30bcc08e853702b20be49788a391c0110662618a86880f2efc4eb84c308c22f52201cc9317b90a0e211841917ba031c1418bb11e9a1fc441a8559084d0a0e261841917ba2f540638431098e2f6c2ac882f0fb620cc43487d50f2a0a943a3840717260a0c9fd867305d6039c13d869b0c7e0b2c201827113ad101e203918488632f54063841917ba2e0ca16817d17b6107e26d8bbe8833131c2138bdb08322e0c0638751083d0a0e1758282883f151c21888390fe653ec5d893d7083d10c60f58549098a043a213c4c317a9106620c82710986107a211c4c717b5107e262819e8833130c5ea80c717620bb428c93b0882713545df440784f60a2c8858ba088072e0c6fc834317410ffe95287d7289d05965d8891d1706243c479816507fe4ffc5c982e705d229d42728bda87ff07541ff84dd14e90ffe179840282cb2ec45df83ff03aa059453a938508070b9c5ed8b5117250ffe5d893ff17260b9c1748a7509be2f6a0b2c54702c90ab6156888487e32bb45978a7687df0cfc3498f6f0282410a19fc0cf02823dca03fc1ed00fe0a8a051c33f01450efe073831906b50ee601a83dc875f11a470943ab90d21df21cfc65d0d4107fe08481fe873b44448fa944e856b0ad415590730e563e8a192cae105ce31ca0b3cc7905ce2b92023c06f008d000e82d8f3d21ba000c86d414d864a059a092c125029908ee22b823a86fb1cb41be42ad81d60ab2039c5a500e50ac600782b081071d4c0414393838a2d0214ec2d30539045e0e5811680e3075c0384389858a0b1c06743878b3e15ba1c2c5690c450e0e14582da86fb1c9431441118222498203bc077096501c60e5807086f30a2c16c410f8a8e0df413a837908a61464087437988a60df42848547054e0de41c283ad0e5e11fc05682750706003423e8b110c1e04a4943947a870b0de42a382a706fa058c1008009070a1ae423f8382870b114c1be82750c1d0e0e69192e486fb151c28488070bf2116c28b845314510de6229845b08b2142c510827519f50ce61a191bc85ff51b416542e191a20eba159c2a7075a201a158c01b00d21e02151c5d10cf50a3605a801c84c34f346ba8a9305de2bb212dc1f903e62af2129c25318ae30941728cdc84a70b84459423f98b248ac6d5421794be0bb459c42058ab6158c6ec414393b629e45e18bdd02862f7a0f4c76904221ba20eec7c30fb618520dcc5bd0712179a0d9c40d1e6d06b61df84d10785068e33f879283371de4116844d0eed061e1eb857b22ae21142ea82fe805f0ac4017417d82fa151c1e2827104e6067a0bec461030e0bb422f817c830f117c0be83330a2e1fd20becbb104ea273a0bbc74f0e962ec20b9c7450ba2061a0b3c15125610596086819e813b1a4c04e412b8eca21ca091c7750f8e0962089c2f311b9041e006801728ce217205ac03b0b0614ac13a80b4820b13b422f8952820304040ae852b0b0602d605a82a682031bf437b815d00761a5a05ac1db267650a42f1841f0b7a280405a40fb812624a427840f18bca19fc2c6814881d70ad415980ce816319743994003804a15cc1ec8002811b226c2d940838e9e1d246a1407788ae1154524406f850201860308275092a1274242849b006a0e3426a839f073a136c26e808d00ee309c5dd85fb2106075c0e780b10b7e284c0d6808300de106465085c50d421d9c288950d12d20594146804301e1020e84188af22e6085c9a081b880ef0e34242849500c20e741cf8077010618740cd85e6810706e428188af03aa075c025407780c209d426a807706f2136c13a84d50c12125424d803501d6105c0418415092a41b48998f6d0d4a124a075c0eb0c2e3f82075d1bb019214d434984131fbd03260828fb480ef0e3401a849b090a127424a806109aa131426d84dd011a0e741cf83ab0bce09d49a0840326ca4e242e691bb04e616e4a5284670d1603aca8680770246) (q (ReplayFast.packedGroup 6 0x476c2f88193020d0ebe1e28e0b1bde02b464e843900661e4a1ccc275051a17921c1c10d04ea0fb41904375a7364a0a078c27501e10db60448094864301144364313a45e171c55292a284af01bc12b90ff0b06011c87383f90bc616f48794273802e1282134c26921ce09d42f280b5081a43e2134d0e7081e43fa12bc40f21cd08f608f832f06e908167fa8f81048a410a0c3c23d08ed049e0c3936c81eb011c2f24015802a049a052c6c906e6013c1a080f5144a043456584d70e5207ac0528a7c81eb013c28a815302e21b2405d8a050f32209491883df080217940488b3c814b12440528743197e09cc68340a5998209cc684404b86e607e2022c015008e0c4c00a81c1117e4e5c11785ed04d2012c61f803101ea08140fc82cd156a2cc40f58c8704520544052827b05f61f7c3f088210f8e095c937804529164c0465b40a5845246140718cb7023e029465a81230132283c09483ad0782165c16d412386d2048a052c369014a53ac3e3877481eb012c61f8dc30381012e1178015272e09a43a588bf0bda0da402581c10d920f8c2e981f9156a321ca05828b286e32dc59884ad0ce2047c07a8cb90d5e14543fe876e81eb4e5c134867100b626142348227095e207c3dd94d2809700540e0872d00960e0c07a426983f232fa117c047292103d645f8369272e1aa402381c1045e081407a819f05e617b43a58c8704520f8c61f86b9197249243ee876f0ce2522c65b40f5997e341c60080f5193508be55a8acb01ea2aaa102cbb700622a32025c015008e0c4a00ac1c1283a012c10e821b0d5600544cc41958e3a0afc071404b838208cc2ff8563050a522c10d871d0cda164c02582c31c4905a610e82bf1bb104ee3e5871c802b0704117800f050a1e048e98233015e0054a0e948b027608742dd8599116e37ba09dc21d0d05049e43684d90a4103fe023839901fe21b408681f90a8e04ec50740ff8382151c023826701fe049c1b695031ce9049e2a381c104ce084ca45812705161c5c0ec820505b6144c39a804704d216040ca41278a8e011c1349503032903fe0e082852916049c0b4924306f21cd407f86e523a60c8471286ea864307042a3812706f2011c133948b002a0c846fd8e74873307e45f943218782165c92141f983f209a402382fd821a201a134c1f9118e0bf4179826904ea116468342fd83f2288c0fc88c704d3116c46741f986c6070423884d909260bcc3a78acf073226740fc8aab06421ac423787e90fb60f94540948b04d22b1413d8671075e464c17e878514ae2b1c11385eb1eba1c944a843e58382011c56585ed0ed619c4a458ac483f3136424982f308e20e644ce8acf10da0704a05828b158a19c413488bf03f24e5a134c0e3040a0f0496e8269047507e60fc82f307ca011c56543e584a20cdc2e985ed07c90e661798acf10da070413a820f04ce2b2c45f85ed094a2aaca05828b158a4e5c2028671066e0f945a78161022a0e621f2c74f05e60d8c62c94dd0fd21fac349876b10c20f94357850902422b1a252c2f304ea2b2c13388bf29964e5a249c4d908e2342c2498a2704ea099c68388bf088633ac2528c9b29962f02252c0ad04ea341c2e8886d0382099c56681f528160a2c0719397116e0cdc40c8c43130a33f2249c4d9159a1174023819e88e311c426c91c9119d11c602384d908ba52420e0ca3b09b2070451d810d08b622e2050c0a1224a0f5c5a9446d999231b41738ad686f709c465e418f8b061eac943837b0bc1035e01b810d272a035c0c74467821e4782220d48b0292139a201c757080510fe13a8cd7021a09d469e82f315cd10f63838499059505ce0a08172886b043421a89708877241415d82c70f1e19842478962886b043445485d314cd10ce086828682ef1d4c0bb8bb2863b04344b6431b863606fc18e415999ee1fb4434815888630b146e74415816a4a221e6c105079903260648417082a4352211c2e716410b0e2e4842a842f232416182f1042d0ebe1d78ace83af07540eb8ab682f305e450f8422884f013c2268b59179228ca16ac46516e1023651887a305aa023407682f10469108e6ec8a88883f11543bb4419881e3cd2209c5a90bea1c1a203c0151c71100e32f86bb0696040447543ff8f2a2084434817585a648fc0208174878708a40dd93fd02a20ca43858804874b0cac11492f7074a534a080c1010e0505d63a48363232e4c0422586710aea4d5c2c78641108a45743b6883b02ea211c2f7872087630f5493343af956a28ac555439f8212219a1cac757129d057629788070a6205741cf42f58c1a1b2c390409f85ea027c7e3432793060d7217ac09f064d0ae616782b905e90d7e4ab818c85c3143448f42d383ea0ec46e9408381063a7209ac2bd04c101864fe877708a208b201dc1510d621e1a00bc03b04ea01841ee857f0a8a16bc2f2933b03b616340ab85e328520e5437782d30df2372c29c84bb070a0b641e1866b002e519c1af82a080c3126c01dc2750bca04d401d85830bc616f4030898e85074c7462a42238c0e2c64103419f9a0e0bcc65e415582aa02d44a6417d821a09c45444165821a09d436a41458b1200e41108145093a3e020a2cf0d028a3e9c7db82a502820a041e283db02ca01047ea4165804e03342194145892a162415d8f0d1f1e00fc7db8141054a00e42668b67078a) (ReplayFast.packedGroup 6 0xba43f58af10f762384a238248800f00bc02f81d5054a030403c800304e2043413a8319000e2a54089826703d6032c1138b23049211b43dc87bf0f861fbc937816717f1032e13880030226043421894f900f202d418c832713f603a4470818902a603f202fc1d5006609c49db89fb0e5a0b6a003c271000e00f41934007800609c413a805f000e172c0a98cd305ce31d2003c05f036e0a94a7c8079000609c405a810d04ea0c643a280070282032c06380cd027d032e065814102a60f1c0a78144800f017c138810d0862000c05a838901c6054c003814f8ba62eb41738b8e81c708b4063405f84e20a940868431018653e403c8003016a0c6402f8183071100be138835d054a043421880c3006653e403c8003016a0c64240814f02da220c01780e300be0e240c481838306031c2e5822d8ba6001e8218f1d20020f640038fea830709d40f581830f3a1e6c3df87eb1e9a08b45c48c570ba6093a116c1eb03061e743df8799104a1e843cd810d04ea0d9c08e877b045a1ddc66985ab24660f7c2128523198908b63a2822d049e205c5d6422d8e8a0d9c17a861105a23ffa0c4c10d04ea2a5408981eb03061e743cd87bf0fd6093c0b38cdf18b618447ff82cf1fd1059e173922b1905017e02f80e90227108c59d40e9821a044c54a814101d205140c482e702ce32140cb84d70869062613a8cdf19c2335430984d725e610d202fc14104ea017c09f80e90b4206241f781448313043413a84350312174c26b87768313135c98d41459e5e3dbc7b982890aea313209fc0c7166e2c6c2e98f2f059e3c8202fc13f05ce0bcc3a4805f018e172c066c5d32451017e3a48c590fe21e7c0868711031216842848325125a31da017c10d04ea00bc55e8aef14ba1c44571402f821a00ac13a802f158229843a98e9d229e07bc28492eb0fda48a4496854f10d218441f887250a6e0b74553402f821a1d142e9824f0f7e21fc3f7802f14aa532455c402f8ba61d140868c59229e2d1c52c92b70a1224b407184f28057031c5388a6b0e2229e2001c003006a00ba001c02f0072162413880b529a215f4a86938d08ee099c1528235045a2064121835d05ee000c015805f04aa0e8202fc235028a3ce484a83f720ae017c866402b9f72416479d9097219e00ac02fc215007e0334144838b00bd09561e280bb0ae618441ed83f5108a1f245cb8f2d1f422ddc825400380063eea121c20106920eea116c02f0072162423b938d246e5344138822d06ba080462a885d09160392116c02f0072162423b923712560c5c396872f0b320f6c1d0402f816a00bca294083a8d6431a017c27100660304017805b857611dc1b0810b0abe025496b402f816a02ec01790c721b2416432c8f3a805f0434218823504ea0304a7c8be104e20c64017861101060754394810d0862099c06180c1006653e4138827507ba136c26a84c5074608b402d80870352090202dc03300f20c641ae8243064e016c0348370848709f436f422d821a09d4116408380f209d418c84810aaa1c7c0a7816d1536136c26a827d0dbe335c0418b5c84830dc4253422d9a4e2b9c66b82d31a7900be79c909521b600bc86241b59a022d142d08d08816b09d42f2938f016a06d41aa8282836b02d400e82710df24e3c2a28017021a08b4120950d263a0d5c91b8797094e11040da42418b06244c0dc8522845b02d400e8017054d0556086827502aa1ddc11684590ef108b60aa84d50383043413a877703820e0c2248c71045905560868155048224420aac1550483327405480a704330a1438e4155a9a208746f882df050a1cd435a85430759035e91b94d1021a09d41cb827101ae00a4120821d0436044410c843305be0b641bc82851be20b043688155193a0f8c6949397084e150c1ee4219a46e534408880c704ea013c1cb810d04de090c4b68e0908be08644b84243821a005c1ee84e109a223bc1d18971152a1e44419883910421fcc7a68a6b17562e245c684b0848309c406b802929a20434695826f0482136c18e4241a9a209c406b8029021a34ac1379237078a38241e68219841e31c41da40d784e2035c1ea83d308223c320cdc39304de526a0c7c4bb1415035e1cb94d1021a09d406b826f05b20c8415d826106fa0af206bc0d709aa03c608684d70641035e086827501ae352c22c93d281af136c0b2403189b6066a014c3970062005c06b802928a5035e1cb853c8053099c01883c5002e035c0148397081e3c3c120898d1e5500a62bb80bb00520864207825506ea499c34682cd059e14d40be82c11f51035e1cb897a80630e5c018906b04d215dc06b897b021a0e5c835832104ea160c07884ed0436063c2b485bd1b960e6422340d79e663eb49339052806348dca68803107ca035c93081112721035e13a8a9f051a0a6a018d4d1021a0fb44aa803101ae090c282832108062eda06bc39707aa0f4c60d8f6e806348dca68810d0402498408881b10062035c18743ed84ce0e5c4c643e584ea15142c191d5119507160e282d887c70d74021906a87830cd40429228875f043401885de8573033415c437d841e031405491af29a20f74265855b0ac637c2083c107078a382c33f915b1bde02b4a45826f116e534403589970c99041e5f0810704e211540c9c453087d041e1e28e0b1bde02b41078c9d075e1c94396868906fa))))) (q (q (q (ReplayFast.packedGroup 6 0x342402786ad0656179487d402f803e0d4c6848bbf04e200646808acb03ee00ac67d850d0d5e007c101801d144a00bc6168115069e0e9c64c82e1065620bc8b687db0c7e0bfa017cacb003234040158cfb0a1a007c19e87e71a0e1d8c01781c3193100be00f80191a0200ac67d833d144a1abc0ad802f185e017a017c7e3106a0b8200fc0191a0200ac67d850b00322944018801f005e05740258cbc809b4b041a6829d0e0d00c600c8d01005633ec684850d197a2efc19b91e0805f007c51280191a0232f43aa802b19f62d14a43815319de013a00fccbd00323404015801f290e2efc46c91e0803f0064680802b19f60a9c5df801f02c2326447f92d317fd007e00c8201145e021c01582a70ada13d400e87a7063200ba00ec019003a342400f8cbd005e0cdc5df401f84e20064403401d803a28942988b45003234040158cfb177e02140cb837a803b016400cc01f1a1214ac00f8d090eb6476c51284d71a0e00745a28019197a007c26c822f0de61fb443488210f2a1fa456581ef005633ec0a9948106c6130c679811f089615ac169923f01b2465c3b8804d0136046a00fc019197a007400f84d91595007626b8d07003232f426c8acb045e14bc684895d12be00740fa806d1ba50066316802b19f62d1405280191a1100ae02d84d7012a00c402d802b1a1214bc112851f017608bc048806f15d5025602d802b26de3422015c2251596016c2618cf300621b2401584d71a0e1d0c04a8cbd237a0d141a78319193230b439486b10c8a4fdc0ef40959596341c3a1811f06e60bcc04a83bf03a100ae1128acb0056007c65e402b8056016a04acd070e862b2c0f9895d12be32f411794e100db1fb43f983fe80bf09945ff405b8062016622d8d00806328941388cbd00b234248e4803080b328940868acb03ea007c10081630a4e0164616811518aa06bc0988bbf0632189c312802f06da1fb426b8c610f2a1f5443482f91a0d01660868acb0e920ccc96287ed10d200bc26184d719e6077c68340319a02149435c8271197a00c418c882d03f2043c528403184e232f4017c4671a0100ae5a280a519f6147c435401f83ea1d2436483730e0231643f88835168a00ac1b986c903ea1d243808c590fda21a441087950fe6007a015c7911a01007e4ae895f098633cc26b8d07033e05d200ec4c319e5001e09483ad074602ec5de8731175e23bc1d98bd705a62f2a001c007000602d400f94f900660304061827104ce00748e1882b0abe09b4015802f273a12a2017c413010e04b2015c01f003a54340868431018602d4060803329f2001c001802b082614bc0d4873d09ce129c1ee80dd097900ae061802e803b02d40018007003e0d2c1aa8033018604a410e8267262600ac086801d0eb64884376826b01f500ae01980c300561314017c10d01f500ae094803301263624153401f803e083c1068007016a043413a802b2a1a514c0be89a109b60412015c00306960aec16382c5054a007c1068007016a0c64133802b02aa035c346873d0a12125401780311ea60f643c74031841e083410082750c22013c2e588a923c232341e18bf6805f3d44814909f20ce050415c402b816a01bca29401fa46e534400180b5018a02a40538271003e0b1416382bb0e3a03940158155090a514a015c4830e79007e0628271015246bc0038003016a0434a869453003e05f41ab87570d76136c08683cb1c1613b2003c271000e02d40608033012a00ac15d93b7012601ac10e81808057000c00394f9029202d40608033012a043413a8a8b06ae0764240866d00d63144130845923920c2a003c0b529a200ac00381cf0152029c10c950d00b2514a015c1c50005001e64e8003016a043413a80072a1a052409a9452800f53446b34003800e534401582bb05b2001c01780c5040200ac1639237000609c4018826702aa16ac4708523103227ea018c007005e32740018271021a09d40188446805f00ac15d82c7058a001c91b94d1000609c40e780a9014e02ac056871d043203940aa88e1005e25a40368563035a120c496848507ba111a017c0070056534416282bb246e029c054871d01ca120c62a402b800e48dca68800304e202d40868275021654341b08359039e02a4056802b0022087c02c803702622a2401788f11dda125c470402f860e066c0174059a9a20434a4582df04de1a1c4bf827f07ba21b2017ca89053e16ac2b28569047206b43b083dd056500ae05680a72a1a08842ae83f31679001e13880330182016c060803329f2000c138810d000e0d8413380951b3a2a244708eec800f00cc0608271000e0bdc1ae80950352030c001810d04ea00ac027843308b224b44b8402b84e2000ca7c80330182030c0868431000e0bdc1ae81a90322025401a802b010e17641208035016a05c40868431017610ea015c087021a2fec1b88e0b07722a3a003c0c3018200cc0018271021a09d418c800703520d2404a8059125a00ac6588459195900ae02f807904ea00ac173802f170d017e13a8c8b08b23232017c1f505ce1d2491485d3189500ae03c810d04ea0ebc5578aa9155a29a43a281fc800f53e403c800304e2043413a831906ba00bc0ea805f000e032c01e832713f600ac35488e109e61ddc3a285d3049e1efc43f87ef0dba3d3428a8ab88197043413a8ac1152a2bbc5308aa7229e) (ReplayFast.packedGroup 6 0x1c4a0b7c0030cc502e600180b882db000c0d54055800601520b3c00314c9059600185b882c7000c2d3415d800619d20adc0030c31055600188e2829f000c34b414d800615820a2c003100d04fe001864280ef000c03b413580060682098c00311e904be0018894825b000c3614129800623da08dc00312850456001893c8227000c976411180064daa087c0032a0504360018a188217000c997410780064afa047c003011d022e001808a8123000c0484105800609e207dc003042503c600189a481d3000c4ee40e5800627aa071c00313b103760018a0881b7000c50340d98006273206bc0031405034e00189ac819b000c4e340cb80062792064c00313bd031600189a88187000c52140c18006283a05ec003133902ee00189d0816b000c50e40b1800628d2056c003146d02ae0018a408153000c50b40a7800627c2052c003144d028e00189e28137000c4d14095800627fa049c0031495022600189f6810f000c4da40838006270203dc003136501e600189b080db000c4e1405f800626fa02dc003136d01660018a46807b000c4f0403180062852017c003137500ae00189c48053000c522401b8006286a00bc0031479001e2d680188007043413a802904e2001c1538a8729ca02b4001820125ca0224043826700f24a3400b845908aa17545fe94e3258e325c235927b0cda03d46828d4b0d820cdc67c90bb0d8a11f423f834918a5005e0148007054e000c9728271003a005c0c9801a802f001c00e8029054e000c9728087011209d4138810d0346364400d4003800604341388029168e09d400394e5150e116422a85d50ea60f045a1400384ea00a41388007150e043400e845316ba021400180170036364401a8106803700d45f04017800e0074a6880171e060f541e78faf071a3ec200bc275021a00a4003801d08a62b9c13894e5087e36441768b511659000e13a8029000e2a1c00e845316ba021413894e5066a0a9c0868ca9000653441338c0b101e08a47ca8f97087e364401883568007001c00e802904ea09c4086800304e62f840838d90800709d40148271000e5394543801d08a62d7419a800304e200a40868275006a041c6c88d48800f09c413a8017000e000c019802b003600f4049806b1b121cbc94a8059121e00ba02cc0070066006c01e80030056024c6c4872f252a01ac00b82710052116439d802f806a028a00dc01b00560edc056800709b608046918d8b005e09c40148164805f00ac05680070402099c591800300360edc69180db19ca034c01987ad035e005c1388035092e3524165831a8057136c003801704e200a435a802b006a314449d8b16805709d4138802909b6018ca4a810d0e364f1c0fa86b50c0e001c01980030126081c111806b07820ff4859401b8772001e001802f001e006c42e820104ce005c1e282710052043413a80bb09b600aca298adb019220642518955009e0f9c063845907d62ebc39885330662001c262807a805f005c138802904ea000c02d8607005e081c11180851f5a017c35a402f805248dca68827102222ba4017805880bf00a4138827504461b344bd405b8006005c26d8267015a4a34972923704e200a413a802b12aa2b6c064804f02ee031c40d850908b20c545d78b9f0e76381c6a3402b84e200a40aa802a80b3514c25180c8806309c45a8896106b900be086827514f61c6c17693c68057043413a81348053135414084d5000646f40178c71193a02a40148be11c1637bc1de81c0805300bc00191bd18e2135413a800500560e6423d8029010500be26a800304ea00bc5f080050182016c0189143082a37cca6640318066135400191bd041e00c4297808729aa14fc0c5846b00b20d6c0968e83210e074a02dc02f17c2030426a8275000a000c8de8399228600c429794d50a7e01646b08c5080b3000c1078ce508d60afc55d4031806612b45db86bb007a4a52017c4d70056000c8de810d04ea107c083802b89aa000c8de80f0803f16a41ab86bb06c100760238004803300640378f3f008e0fe427e85bd1e8500667a4806f1c19002e78682471edd00165df8005005e2d1400f801d003234040158cfb00b205bc512832300b600c464c80b10652002c683405b805e001400f805902de289419184c115962efc0158019290e2d1400e8c2d067603b41af8fc080b32efc0178b451a120d0400c8d010e8e00ac00f8cfb25e60c8c1388a24806319ac2cd4005805e00c45128323009e016461680191a0200c4512802b19f600bc5a283191ab6113c6748799104a1f6c00f80050412521c02d8d09037a326435992bb081205348c99245044e2ffc630827b07be46142ee405b80b230b40158cfb005e2d1418c80191a02356c3cf8881000a521c35787cf09be341a02cc01f063200ac67d802f168a054c00c805a800b0c640158cfb005e2d140a9801f0032016403c800500b70d440da400580b200c40158cfb005e2d1418c80191a0201e45658a2502a607c4a43801d185a4c240768de51e32001411a4059959600c45128319005633ec0178b4502a6006468081f1290e00741918fb51b5a3c2c002c0bd0009012e7bf8fb502823c2a018c271003d00be00c82fd003e080c00e8acb005e00c464c8161037a04bc27d8d090c6630b468385e505e2127c2ca4031803e324c00e802f005633ec00c8d010a16)) (q (ReplayFast.packedGroup 6 0x35bc0e18043051611ca024c14504ca006c0d880b717c2127401a849b092a35bc11a84210092082a00dc0a5008e5434111824d04ae0cf4197801b08c606fa126c0470d1a168c13080bd016e01441eb80a9065e42c2111c0a50d1a06c419094d5047642ea0f3c1451ade12b2052c1e10149000615b800080cf019c3344049828201442ca802a801706c40054021820a0c44186829107d221bc12e81e7004201241c841c3855a070a0c5c1050362377c215826303161cd4397924304460934a8683571c1612ac164424d8e5e1cd416382bb043a371c2b78225890618f2111c34b062e54342ab8e0a830f00cca4582c900d2061c0da420d9bde0182100c1990e6d0296052820108ae0162100c4550149079619c80468147028c5878dd51811071e34881c6814b046c26b80a508ba00720f0c4d70235076e08282510b222f4a0e8c2bb008d055e114824d02ae1ee2084c1091fc5073e31780bc8393137405e41c38596011a0e0c4dd0235065e0cb841b0d2623b20d8c00d01eb051407a419f817a0bc413440df89ae06b2032c0df070200cca7c8199035200d402a87d900ca129c0d8815a80cf019c1e4415b82b612e40cf41b189ba01ae26c811a80cb080c01a8055230a06d416d806500d61cb439a923903c2129a06fc203008e01540cc8d930e4a1c8c0198221274609942af82ad105616d406f80650f2506be86c90590256431a0cdd02b056e44720ccc199068a02420ccc09102c2070c3918115062904d65b08465039103c65af80e588ca071205ec09b017a039422d820c81cb026c05e804f0102051407a81c10bb2135c111874301ca0804048851d10f63f7428f81da81cb18b405e804f028a07042ec809b0102041412d81d10c4a0cdc3f587bb088a093411282271bbd02f622e809b81e2026c078845509aa02f204dc4590135011e09a80e509aa011c00e404d8a62013201dc1ed0075039622e8135008e1354072403fa6da00fc49f4197812233d20a2c1450a5e14ac0cb809103c9065e295886b028a065c3ad852f035d05160cc8144832f06c40cd8199020a065c47f41b189aa00120cdc52b098621ac0cd84d50cd64c8408282c904ce00120cdc4d5032e421c3ad854f039e19ac99087b70009065e3ad859d102a16f40cd418f9282245ca624189838a01f402c410ba37a042c4354073831e0d4c0cb818f092e06241a992770e0a14a43ae82030be601cc0d8418f84e6063c297812c84e7378c02691d2831f377c0824145828a04140c78dde8253020c2e9802a818b031403e8a610ba60802062c0c50ba603c2031c063025109c6128810484df119400e426d809e029e16a80cc808f011c053414b808e052a031c04700c501d602380748317011c0c5408d808e0232081c04702050186023806084d7011c1c3404f808e013a0c0c047030108fe023823e84b7011c12d4261808e0982129c04704a5050e023814284d3011c246413f808e04fa133c0470b0102e602380b8800b011c0024167808e059a0aac04702a901de0238076826b011c09a4255808e18e2096c0470259090e023890e8483011c3bb423b808e1ab2087c047021d08e602391b2820f011c0834105808e0412078c04701e1037602380dc845f011c657422d808e2a12112c04715a5088e0238aec8427011c693420f808e2d72106c04715cd08260238c06815b011c05640ab808e02aa054c0470151020e0238082840f011c59b4201808e29720fec047181d01660238058807b011c01e41f9808e2fba0fbc0471a5907d60238ca883df011c60541df808e2c320eec0471639076e0238ae283b3011c5f341d3808e34f20e8c047157907260238b64838b011c5b141c1808e2bba0dfc04719bd06f60238d3e8373011c60841b7808e350a049cbdf13de024a0dac66d05b106ce00d8bb500fa2cea0d7c49b0c9504268468245226d022e084808a82fb136c0f1400786c2001a05bc0b700de3cd205bc0b71e7605f40d940b7872e106203ac8d10c0a02dc13191690d6e043c1618075052e008410f856f053237620d6c4db023506ae0238a86820319743ab839511c204020d2c74d0739068e17982d2834317641d2419f87f602420cdc04709f905f6023817c8333102c0064197831206fa0c7c0471bb9013602681898a5e00320c1c365039105de1478dd882af0ca40ee414f87a219da084c1090e7d052e3298176818311740604145808e003426a800583060012059c14b06fe066407d401180ba3e02006c0110936046c07a80110df205140238189001a073c8ee80b2801b046c07a8011008e15fc2f18145267613ac0ab81890e4a0f743db8385031e379c00691ce8023046c26d8010816702cc0824011808e046c0be814f00de03d40a2818903b6160c27e81b9032e04142cd8351250e003400882a10e4a0f741c28647031d065e13280b3808e37742c181db02ce02cc05b818f07b90626023858d0b0a053a0a2c04712b1046e023814480c7018c179871a8113046c0c482ed05c602220c9c819062506463a186710756077a02ec05d046902d605a8097812e105c7a940b58822025a002c0050476110c05a40a788ae1154053400380062452026c0030099062e001865a8313000c33c408d80060232081c0030205060e001889680c3000c0304181800616da0a1c003028505f6001829482ef000c0d241758006) (ReplayFast.packedGroup 6 0x414a80812c808b116c0184041826e01140824031820a001401880ab0152136c02c94fb0fda20842628059015a4c0403792fe8063041400284db08b2030c22c803105e603443f6886910421d4c08280050082131419780b1100608f4980919701de110c0a74041826e05941e280310ea6136c26280c301620bcc08f8d170346112c068814700821fb40138053104221a43bf878325de465c40988510f1a187c2ba814f08ea46c48c1842904ed01260828ddf044e0922017c02f007304140e48004805f02140828005007202dc02484db098a02fc041808700da03cc0174049820a001401c80b709aa02fc02f4039826e04140098007002a0124023835700720b8c17686bb00fa2c6c4ad8216809304140038145043a06b415d801b02dd00e608680890c160522012c0bf0135008e12e8037058a02cc1848436802b007c00283c504a206c412b8019002a009401c9063009200fc011950c8073006400f8257002a009400283c504a215cc01c80611bd6076c01f890b273223f2030c039003e095c00c8015083a417201cc257003e006400a8025000e040400283c504a25434011803f007218440c4403984ae1a4c24d90648047007c12b8019002a001c0808137028200e40b74015800a0f1412881b11f8a3e2c2b986110f5d001e00f825103620054a86800706c2246412b80231f8a3e2c0938fbc8047008c00a83611232095c003950d008e001412880490ba606cc17682ef018a1394049404983622d6a011c01506c2246412b8007008e007c0028023009202a4030807d040d018600283c504a206c47e28f8b0bae1eba024c257003e00141e2825105da0bbc05e855109ca21140c4915726da3e2a011c1bf05da0bbc05e84e5036d005600284dd0046005400284db049900560118015000a095c26e84db00ce078c01cc0690319008e10e82bb0036005400284dd02f90056011806100920054030804900d200142708039049a095c033818c80d30a140b482330329019e00c801f000a0f1412881b10602050401f806720c5012600284e1004600e41e28251008e0d8493681790091018601c800500c2138454440618072007c00283c50362018416382bb09c205bc120818f0ba630ea030c039003e0014270806080cf03147c54061836205bc120818f049a174c7e2403989c60012011c005078a09442c3821f043a138402383610092008c2718a888047138c9ca89490369004e00f8005078a09440d8825f0072004c03384e100d2008c2c3821f043a027c02382b50092138c9da4023800a019c270803904be17fc302802302ee136403040678072097c2ff8605000a019c355802302ee506c03a40238d56004c01c8005078a09440238221000e0d8448c926d0046095c0c6804902820aa4318803f2099019e01c86050e4e1cd42c3821d0d4e0602009c1450c0617fc0098039000a137402240398c0a00e4031c145025900e612f801f0362255401c872f0e6a27ec1ae836100ae0c1410e82250d5500e612f872f003e00140d880630b1200e4a8686ab28ae019c4aa89fb07b6075a033c0630b121aaca86941b04be17fc0bb860500ea0012031c25f0c0a1cbc3938735003e00140d880630d4e371c0338069013e022c18a81968117075416f807589ba0182034c25f0c0a1cbc39a89fb114625a48f5915b00c1019e0d880631b8e097c302872f0e4e007c4aa89fb0396153c096406384be181400f81b12732161c355863100c6051432787050cae12a48f5808c80c706c402b91c7008633d202bc2c706c101260758257003206340138141056e00fc8324045800a018c03a81e2806b136c002401f806a00cc00284c507ba0444089812f1b321e0200ac2bb0035001600a804900aa00d40028067033a007c0928837008a132431b827e803f012403381a9033a007c1aa82650576087400d8033273a0b1c02a8035014a1a34002806900ae0024045825d06de141a045c0491bbe0b2448384b502b9015e0d889050142015c33486cf031d01a601980af00d20ac40b3815b1a9d019e0488048803f012401a8265014a1a340028047002a0154a7c8067030e007c54c8be0803f53e401a8055008e019c8e1855b277600cc9ce8837008a05ac00f818b13f50126024800507b2001402483d300de06c404b404980de06c429e401b850a04ec1198dd8802b099400280a50d1a06c400d8ddf002a01244aa8863071e083426782c88093001400d80151836001400d8015014a01242d18ddf04ca0014052868d03624f2448280331bde090412986e5080e022a024c0150036001460d8015000a06c445040158036377c1328005014a06c401a886312aa543424d84d9013e088c3498256800b09940028ddf003a043c06080a50d1a005400e874b00360c641bb87eb0f76012407fc5470235012600d8319044e01241a5823b04950126052868d04ca005400d8251008e029400e874b06321a3405b950d00d601240a284e702ca32ec564948b06ee15c462f4049814a06c411d807721b2416486386451bd64374a7c8fb8802b094407f8014808b00cc034808a8037046c26c811b014a1a340d8814504ca006c0248045047642ec08a81e680930994052804904ae00642d180bd00a202a4179890280930514132801b014a1a34024824d022a35ba126c0430e2e11ca111c0a50d1a051424e80350936))) (q (q (ReplayFast.packedGroup 6 0xbc00f825103620f143bc80b71f6e3e247dc8fa1001e3eec2ba821526da1ebc2c885cf0c421ec4020894b10790056011800b005e1374013816d020a006400f83c5008e005411382490f7a1f043df87950f3e1fbc018830b047e003c9a58b348063011405e4015820a377c0464009828a03ec0828013036200440e1894d002a0024023832f067613bc0228a5480131aec10d821d1b860a4c14883110d3e08c403880090b3215ba013c4dd0016009c0a2865d020a007c3358497093600e4022830b15d5009e01184dd0016015c013801080330064011c00b020a007c018401980164e6426e93950032004401180278416135402286648047002c01181b10879008e0d888fb123100669ca8037020a228c16280d5028a0d5c0118796802b0414a80831f0e7611341214011805e041400f80151f59003e0d880b71f763edc7c4800f0af23ee2007c10504a2076c01f802700b9002e26e80330332000c00081b109b6003c016800b093e125c24385db25fa00440bf81cf0092011c1f080fd0a1e02f400c82470095002e016800f0006151c26d8033033200040d885c30016126424492fd002201240a581b10b86039c00880bd04aa04c42a488310f36013407e8153030a01f404982eb012901361f08297239501261a0851b010a3f02008c0bd00220bac178804707c20132005c4db000600cc0d885c304aa00b4007800102620f140e1827b0092142424a84830a9220cc3ea800b00b20f8402380eb0031016605e801127f601360ee846500f10046072806c801706c42e182550262152441987d50332070c13d801906760d0402383e1017a002c067804d00b23df40088dd71ef5016603e809327f60252026c1b112cd002e19d870d02f605040058f11013a3c1a00cc019031a050405e40498066003c0e184c500de129c9c9938104ca064a016c06f0066003c0cc802d0332099440c84b6805b06c44aa400f8006136c019819900020f1418c8343068e003c026830300b25434024806704aa04c4284854910621eec023950d033e06c4247819b049e00b41cd805f056e08147f58ee31e39017e0d8810920e23b8c7b94049808e54340d8804900be067c899903f157e44d202fc1b115a23ed2024caeb0a8e06c402480cf040a1a4c4dc4049808e151c0d882b7017a0bc4076833f0092174c0e24059809a00049ca404d801e00cc1a18047068e0c6400184db033200041e2804d093a126424492fd25c602f40328058809b00cc1a1800f09b6000c1a385470002066413289250099016612a8547285e01243f380f10299013609092e3008e54340d88b1f008e067c575400f80660d0c1a3838109b606640d8849b092e121c97e84f7104e003c0264033800611640018547025a136c01980bd0006017c0f89501098a018c03081f700b208bc08f809906520544114806880c3018422d80dc80d3060c38a812280c707f40fc80618e9a06ea02fc0010106116c0014049826a00aa001c4d5000500a61a381008007000c1328017819211740f74003898a0994014804909ba058c1948003000206c411480bd00be02640558091010a17547ce8fc50752045c274801680bf08a4194805f0e2a17b40c1811f0425017e11481510652096409187c502322ca43ee82d904f60bea014c00303ea117406d4003800606c402f802908ba06f202fc0f90b85012600080488007000c00084d50093017c22e820e80071354001403583da07ac04d40038d9208e40014033826e0722001c003015609940f7809900fa136c0e983410362055c0fa81991f8a0d0c7dc804705e20722001c2650ba600cc22e80c9068200040d88003034214740488fc501b63f741a184971ee2011a019c4db08ba030a018c001020a001426a8035000200cc0ff80bd020a01240d88031008a08e40408fb91e1e1de4185814100d23e0a01ac001006a0412019c001020a001426a852711fe04b2000c001237a046c0298001237a086c01981d50f5a14ec0964033800200cc10194aa80a700040198265073e00040198203009218cc6c991bd0e4a52ac0d881d502be058416f823702062552000c34f068a0004132897880030994029834f008e00cc0248001014a0184178806b0179018605281b10c92191403b400180a606c41a7950d091e011c0198171078a01840d380630002412405b864915be08d41d887cd1f4100060d88001019e0aac7ba8fef048a4002033c1b128a50196171806480c701840d3834f068a356443280bd0066014c1a7950d068a3564166806309b6011c178806680c706c4247806280cf18b40834061869e54340298345070200cc101806100ce02e40398735085e0b7c2c580371cf901cea8681330fb1019e03082cd006607fc26d83c500a606c41a7950d091e011c024806300cb067c0d8848f0f1e0194016839b0ff24574033913720e204ac7b9406783620aac82785e9215501967d482ab1fc9018e0d89049016e2b7c09583b11f6d018601981ff09b60d3c0298047068a01240d884d50206192409f8645020d014e1a78381006601241328827001e014c26d85872a1a06c424b8a1f1b0a13dc135842f01c1014ea868049036202943468497238a13dc64f804da45a0382019c03300ca042c04792d5101604b2024c04919260412024c07322d2018a020c053009a00bc02080d10fd61eec024812c80a7) (ReplayFast.packedGroup 5 0x507402340318516011a016c21d008d00a61638046804f086c0234023854a5352009c0050025004615280108037005400d402188c629b2003c0070009006e26c800e8033001c08d400d84ca000e00184d50019000e006810500060ce40d88047033221ac200851f0a5a125c00c801b0c8a152a00dc00d09ae2dcc05181fc8033003400bc14500ed003600b800d01be006a006c019020a005c006802100521194065400d802e00340118c0c80330414001c0190006009c04d822d08ca2a0a013c1c10033000c26c80bc800700b400c802716ea032c0dc800308c6300a016c027028a2dc4013814503de03240198027000500863468021009d009e01185470359006601880270032032422e802c8067118c5fe40318032029c016c1ef009e009e00d868d0043001c05240198042135c00c803d03fa07cc3a1804f01021764926800103bd006626b801916e6151c00180a480331d140108769026e13542618019004e118c03f8b08804f034c0668035010a0a8a00cc001019a00645b68b6f0b4601448be92d505e2011a010c10500622fac01680270042000c5b5403183f2118c0744027805a2fc40a2802717d900b607481f909ae11945f64023804611940fe8027801a0412010c02300360082012c04701da0bc4017400d8046006c006802188ca06e200fc34f008d003601080471de602f4010804700460094175801f06a247740e68547001a19ac4a682df08c2001c5f240258042011c779802308c2007c016826e8043008c01282f1004e008415280ed005f004411a4027854a151c029826c804b00942a381c0804b008c232822c8037006c011c4590079006e082801b08ca0004027401b8036008623281de8037041400d846508c2137400e401b8036011c01084651bf207e2010c34307c20664010846503f9008600f846500fa0d047c5822d03b23eb41678af6803f151c136401b88ca146c0fd81fd285a1914116801b08c2007200dc2a509a608240d282e503b200444324019819a07ec0f98b7109b2298a008c01900d6004200cc4dd0023004400ac00709aa0552009c4d7035500460f0849d00260014008401383d2046a008cd2b00aa1264575400f83560016002810480130554003c4d50032002c08280230012001c11a80b7004e007c26e825103620f1407d8013001e0114332802f002200547db8f891f723eec1ae82bb0aea1ebc2c885cf0ba60bdc7d0898909f1003e05b8025001d004e08280070026007c346801b005e0c6448c80430386086c10e802080373edc7c48fbb0aea076a004c4db028a137400580310016041426e80190046009c00481450632005410e82bb0036)) (q (ReplayFast.packedGroup 4 0x1440414015838e000a009c01d017a01440d080dc801f01ec5298051164900260018007001602940d88005237a1da41088043005202dc05e85d907dd001e00284d9000a13540d88003000a003400b91bd003e031c01a804f03ca135c003800f0012026c0b980d8801f000c00281e5237a007c10887690086001c0068017009e135c11a800f01c602ec2d18026801f013c00b85ed06d20264010804f0e8a031c26b805102722f045cd803b098633fa004c04f0bda0da404c80210006013c3a2801f018e014409e814117822e6c022868f0075001e14080910169001600c81548007006c00184d5000e0552001c005000610b400381ab001200f40d58145001e2f045d38b8b00460abc0ac400f807a2f82004c007000600f405b814502ea06c4216804f059a17440d74005802a004a001c00309aa0024001c0050026003c0018287005a29b45c58bc1000a013c5d380bb08f21fb408e87d505ae208413884c317724c0422887d2805b001414380b707b205140a180f5004f43642e8804e800709c40018def097e00c40874003804e00dc01c802d0066000c3708047007e333c0204025854a0092017c2a5005d011e10c8046808b0e2402340038d56000a021c36b008d01062dd8002807f08cc001403d854a34aa01cc593000500de14280468067) (q (ReplayFast.packedGroup 3 0x29400280070002046c0a291bd0632136404d82f1004a00ac094805b0c8a168c115400580060024005800509b2001c052845d003a02f41788051016d00260aa84d50012013c22a80ba8013055426a8003001a055426c8017009e0084001804f0bda0da4003801102aa002401780ed018e080400784631736130c35881911771003e0aa84d7009e118c5e04009809e055426b800708c60cb2003c00509b2000c0028145000e002c03b8003000e002c0068005237a007c3b4821103ca002402181d1001e004c00180a503ca174c00a85a30031005600a845d01ad00660d890d920de410c07b90aa801f003c00a801d017a) (ReplayFast.packedGroup 1 0x180090016000c0028009000e029400680ff0156000426c8083004a026a006c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30116 : (runProg 6 (evenMask 217) (s30116,get4 s30116 0) p30116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h82 h84 h86 h88 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7105,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4838,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1929 38),Z5471,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2849 127),(R (R Z6248 u83 83) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3878,(R Z7433 u92 92),(R u38 Z263 38)⟩,⟨Z1254,Z4956,Z1254,Z1254⟩,⟨Z2135,Z5650,Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6526,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z491,(R Z4292 u86 86),(R Z7731 u116 116),Z491⟩,⟨Z1471,(R Z5084 u86 86),Z1471,Z1471⟩,⟨Z2343,Z5783,Z2343,Z2343⟩,⟨Z3225,(R Z6716 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨(R u88 Z1647 88),(R Z5336 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2573 113),(R Z6022 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z6898 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3719,Z7127,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4863,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1977,Z5532,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6310,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3980,Z7595,(R u15 Z317 15)⟩,⟨(R Z1286 u81 81),Z4987,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u106 Z2179 106),Z5693,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3097 u44 44),Z6564,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4392,(R Z7773 u116 116),(R u15 Z531 15)⟩,⟨Z1504,Z5126,Z1504,Z1504⟩,⟨Z2377,Z5854,Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R (R Z6777 u68 68) u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z713,Z4745,Z713,Z713⟩,⟨(R Z1761 u102 102),(R Z5360 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2661,Z6063,Z2661,Z2661⟩,⟨Z3458,(R Z6959 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7169,(R u1 Z92 1)⟩,⟨Z1084,Z4898,Z1084,Z1084⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5583,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2966,Z6419,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z382 88),Z4068,(R Z7644 u92 92),(R u88 Z382 88)⟩,⟨(R u82 Z1323 82),Z5011,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2241,Z5716,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6622,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,Z4508,Z579,Z579⟩,⟨Z1520,Z5152,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5871,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z6830 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),Z4765,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1815,(R Z5380 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z6099,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3533,Z6988,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3847,(R (R Z7350 u83 83) u116 116),(R u1 Z206 1)⟩,⟨Z1171,Z4920,Z1171,Z1171⟩,⟨(R u40 Z2048 40),Z5614,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3005 106),(R Z6478 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4144,Z7689,(R u65 Z450 65)⟩,⟨Z1395,Z5047,Z1395,Z1395⟩,⟨(R u108 Z2285 108),Z5752,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3203,(R Z6691 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),Z4580,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1552 u86 86),Z5189,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2528 113),(R Z5980 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R Z6855 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4810,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1873 38),Z5431,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2801 u86 86),Z6146,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3594,(R Z7034 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R Z7110 u92 92),(R u1 Z10 1)⟩,⟨(R u79 Z790 79),Z4846,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1933 38),Z5501,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2859,(R Z6260 u83 83),Z2859,Z2859⟩⟩,⟨⟨Z284,Z3882,(R Z7450 u116 116),Z284⟩,⟨Z1260,Z4966,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5655,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3063 127),Z6538,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4308 u86 86),Z7737,(R u106 Z498 106)⟩,⟨Z1481,Z5092,Z1481,Z1481⟩,⟨Z2348,Z5787,Z2348,Z2348⟩,⟨Z3229,(R Z6722 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z695,Z4719,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6027 u68 68),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3412,(R (R Z6920 u83 83) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7134 u116 116),(R u1 Z39 1)⟩,⟨Z1025,Z4867,Z1025,Z1025⟩,⟨(R u40 Z1984 40),Z5541,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u49 Z2932 49),Z6320,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4008,Z7629,(R u79 Z331 79)⟩,⟨Z1291,Z4991,Z1291,Z1291⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z545 79),Z4432,(R Z7794 u116 116),(R u79 Z545 79)⟩,⟨Z1508,Z5134,Z1508,Z1508⟩,⟨Z2384,Z5858,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z717,Z4750,Z717,Z717⟩,⟨Z1774,(R Z5365 u86 86),Z1774,Z1774⟩,⟨(R Z2671 u20 20),Z6072,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,Z6969,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R (R Z7295 u83 83) u92 92),(R u65 Z129 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4902,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z2036 40),Z5593,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2989 u42 42),Z6442,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z4084,(R (R Z7657 u92 92) u116 116),(R u1 Z408 1)⟩,⟨(R u82 Z1334 82),Z5017,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5731,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3177,Z6628,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z595 108),Z4536,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1532,Z5156,Z1532,Z1532⟩,⟨(R Z2477 u44 44),Z5911,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),(R Z6837 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4785 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,(R Z5395 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z6110,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,Z6992,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3860,(R Z7360 u83 83),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4940 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,Z5629,Z2083,Z2083⟩,⟨Z3009,(R Z6488 u92 92),Z3009,Z3009⟩⟩,⟨⟨Z460,Z4168,Z7695,Z460⟩,⟨Z1401,Z5052,Z1401,Z1401⟩,⟨Z2295,Z5765,Z2295,Z2295⟩,⟨Z3211,Z6698,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5314 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5991 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,Z4815,Z758,Z758⟩,⟨Z1911,Z5443,Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6158 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3614,(R (R Z7065 u83 83) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7117 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4851,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5507,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u40 Z2871 40),(R (R Z6282 u83 83) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3902,(R Z7567 u92 92),(R (R Z297 u86 86) u102 102)⟩,⟨Z1267,Z4975,Z1267,Z1267⟩,⟨(R u106 Z2171 106),Z5662,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3080,Z6547,Z3080,Z3080⟩⟩,⟨⟨Z502,Z4340,Z7744,Z502⟩,⟨Z1495,Z5103,Z1495,Z1495⟩,⟨(R u38 Z2356 38),Z5825,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),(R Z6730 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z705,Z4732,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5348 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6038 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z6930 u83 83),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7142 u116 116),(R u65 Z66 65)⟩,⟨Z1064,Z4881,Z1064,Z1064⟩,⟨Z2016,Z5550,Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6336,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4032,(R Z7633 u92 92),(R u79 Z341 79)⟩,⟨Z1298,Z5000,Z1298,Z1298⟩,⟨(R Z2214 u44 44),Z5706,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z6596,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4460,Z7838,(R u79 Z556 79)⟩,⟨Z1512,Z5138,Z1512,Z1512⟩,⟨(R u106 Z2393 106),Z5863,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3255 127),(R Z6817 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z721,Z4755,Z721,Z721⟩,⟨Z1789,(R Z5370 u86 86),Z1789,Z1789⟩,⟨(R u49 Z2701 49),Z6088,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R Z6973 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3823,(R Z7331 u83 83),Z159⟩,⟨Z1129,Z4908,Z1129,Z1129⟩,⟨(R u40 Z2040 40),Z5600,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z2994 106),(R Z6452 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4108,(R (R Z7675 u92 92) u116 116),(R u1 Z426 1)⟩,⟨Z1345,Z5032,Z1345,Z1345⟩,⟨(R u108 Z2276 108),Z5743,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3195,(R Z6663 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4548,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1539,Z5178,Z1539,Z1539⟩,⟨(R u49 Z2509 49),Z5947,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4789 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,(R Z5409 u86 86),Z1828,Z1828⟩,⟨(R u38 Z2767 38),Z6125,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3561,Z6999,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3864,(R Z7397 u83 83),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4947 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2105 u42 42),Z5639,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),Z6495,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z480,Z4184,Z7708,Z480⟩,⟨Z1410,Z5056,Z1410,Z1410⟩,⟨Z2318,Z5775,Z2318,Z2318⟩,⟨Z3216,(R Z6703 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5323 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R Z6000 u68 68),Z2541,Z2541⟩,⟨Z3320,(R (R Z6882 u68 68) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z4823,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z5452,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2821 63),Z6166,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3618,Z7071,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,Z7122,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4857,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1941 38),Z5518,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u88 Z2900 88),(R Z6290 u83 83),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3970,(R Z7577 u92 92),(R u15 Z308 15)⟩,⟨Z1274,Z4980,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5669,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3093,(R Z6559 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z512,Z4364,(R Z7766 u116 116),Z512⟩,⟨Z1500,Z5114,Z1500,Z1500⟩,⟨(R u38 Z2363 38),Z5834,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3241 63),(R Z6744 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,Z4738,Z709,Z709⟩,⟨(R u38 Z1724 38),(R Z5352 u86 86),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6056 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3451,Z6936,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3764,Z7151,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4892,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2027 u104 104),Z5577,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z6348,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4048,(R (R Z7640 u92 92) u116 116),Z349⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R u108 Z2219 108),Z5712,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3153 127),Z6615,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,Z4492,Z567,Z567⟩,⟨Z1516,Z5146,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5867,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4760,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R Z5376 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z6094,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3527,(R Z6980 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3830,(R (R Z7341 u83 83) u92 92),(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),Z4916,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5606,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u106 Z3001 106),(R Z6462 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4128 u86 86),(R (R Z7685 u92 92) u116 116),(R u65 Z441 65)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5042,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5748,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3199,Z6670,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z633 15),Z4572,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1548 u86 86),Z5185,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2524 49),(R (R Z5966 u68 68) u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z6850 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4797 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1837 40),(R Z5414 u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u38 Z2773 38),Z6131,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3581,Z7014,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z247,Z3874,(R Z7424 u92 92),Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4951 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2110 106),Z5646,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),Z6512,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4264 u86 86),(R Z7727 u116 116),(R Z484 u42 42)⟩,⟨Z1452,(R Z5077 u86 86),Z1452,Z1452⟩,⟨Z2330,Z5779,Z2330,Z2330⟩,⟨Z3221,Z6710,Z3221,Z3221⟩⟩,⟨⟨Z684,Z4688,Z684,Z684⟩,⟨Z1629,(R Z5328 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z6014 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z6890,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4828,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5463,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2837 127),(R Z6236 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,(R Z7095 u92 92),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7106,(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4839,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1930 38),Z5472,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2850 127),(R Z6250 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z266 38),Z3879,Z7440,(R u38 Z266 38)⟩,⟨Z1256,Z4962,Z1256,Z1256⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5651,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3057 127),Z6528,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4296 u86 86),Z7732,(R u106 Z492 106)⟩,⟨Z1478,(R Z5085 u86 86),Z1478,Z1478⟩,⟨Z2344,Z5784,Z2344,Z2344⟩,⟨Z3226,(R (R Z6719 u68 68) u92 92),Z3226,Z3226⟩⟩,⟨⟨Z692,Z4708,Z692,Z692⟩,⟨(R Z1655 u92 92),(R Z5337 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6023 u68 68),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3355,Z6899,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7128,Z35⟩,⟨(R Z940 u20 20),Z4864,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1978 40),Z5538,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2926 49),Z6311,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3988 u86 86),Z7596,(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),Z4988,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2180 106),Z5694,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u108 Z3100 108),Z6566,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4408,(R Z7784 u116 116),(R u79 Z539 79)⟩,⟨Z1505,Z5127,Z1505,Z1505⟩,⟨Z2378,Z5855,Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z6782 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,Z4747,Z714,Z714⟩,⟨Z1765,(R Z5361 u86 86),Z1765,Z1765⟩,⟨Z2664,Z6064,Z2664,Z2664⟩,⟨Z3460,Z6960,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7170 u116 116),(R u1 Z100 1)⟩,⟨Z1085,Z4899,Z1085,Z1085⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5584,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2976,Z6434,Z2976,Z2976⟩⟩,⟨⟨(R u88 Z393 88),Z4072,(R Z7648 u92 92),(R u88 Z393 88)⟩,⟨Z1324,Z5013,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5728,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3165 127),Z6623,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4512,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1527,Z5153,Z1527,Z1527⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5872,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6831 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4766,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1817,(R Z5381 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6100,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R Z6989 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,(R Z7351 u83 83),(R u1 Z213 1)⟩,⟨(R Z1181 u83 83),(R Z4937 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u40 Z2049 40),Z5615,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3006,(R Z6480 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),Z4148,Z7691,(R u65 Z452 65)⟩,⟨Z1397,Z5048,Z1397,Z1397⟩,⟨(R u108 Z2286 108),Z5762,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3208,(R Z6692 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),Z4584,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5190,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z5982 u68 68) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z6859 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4811,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1879 38),Z5432,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6148,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3595,(R Z7035 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z7114 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),Z4847,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1934 38),Z5503,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2860,(R Z6264 u83 83),Z2860,Z2860⟩⟩,⟨⟨(R Z294 u86 86),Z3883,(R Z7458 u116 116),(R Z294 u86 86)⟩,⟨Z1262,Z4967,Z1262,Z1262⟩,⟨(R u106 Z2167 106),Z5659,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3068,Z6539,Z3068,Z3068⟩⟩,⟨⟨Z499,Z4320,(R Z7738 u116 116),Z499⟩,⟨Z1482,Z5098,Z1482,Z1482⟩,⟨(R u38 Z2350 38),Z5788,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3232 63),(R Z6727 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,Z4720,Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5342 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6028 u68 68),Z2594,Z2594⟩,⟨Z3413,(R Z6921 u83 83),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7135,(R u1 Z40 1)⟩,⟨Z1026,Z4877,Z1026,Z1026⟩,⟨Z1989,Z5547,Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z6326,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4012,(R Z7630 u116 116),(R u79 Z334 79)⟩,⟨Z1292,Z4992,Z1292,Z1292⟩,⟨Z2203,Z5703,Z2203,Z2203⟩,⟨(R u63 Z3125 63),Z6587,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4440,(R Z7795 u116 116),(R u79 Z550 79)⟩,⟨Z1509,Z5135,Z1509,Z1509⟩,⟨(R u106 Z2386 106),Z5859,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3252 127),(R Z6791 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,(R Z4752 u86 86),Z718,Z718⟩,⟨Z1786,(R Z5367 u86 86),Z1786,Z1786⟩,⟨(R Z2672 u20 20),Z6079,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,Z6970,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3799,(R (R Z7320 u83 83) u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4903,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u40 Z2037 40),Z5595,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2990 u42 42),Z6444,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z4092,(R Z7663 u92 92),(R u1 Z411 1)⟩,⟨(R Z1337 u92 92),Z5018,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2273 108),Z5738,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3182,Z6659,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z604 108),Z4539,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1533,Z5168,Z1533,Z1533⟩,⟨(R u108 Z2492 108),Z5915,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3269 63),(R Z6838 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4786 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,(R Z5404 u86 86),Z1822,Z1822⟩,⟨Z2750,Z6120,Z2750,Z2750⟩,⟨Z3555,Z6993,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R Z7368 u83 83),(R u65 Z227 65)⟩,⟨(R u88 Z1216 88),(R Z4941 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2095,Z5630,Z2095,Z2095⟩,⟨(R u106 Z3010 106),(R Z6490 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z470,Z4172,Z7696,Z470⟩,⟨Z1404,Z5053,Z1404,Z1404⟩,⟨Z2300,Z5766,Z2300,Z2300⟩,⟨Z3212,Z6699,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5315 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z5992 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z6878 u68 68) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),Z4816,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,Z5444,Z1912,Z1912⟩,⟨Z2806,(R Z6159 u116 116),Z2806,Z2806⟩,⟨Z3615,(R Z7066 u83 83),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,Z7118,(R u65 Z23 65)⟩,⟨Z810,Z4853,Z810,Z810⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5510,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u40 Z2873 40),(R (R Z6284 u83 83) u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3922,(R Z7572 u92 92),(R (R Z298 u86 86) u102 102)⟩,⟨Z1268,Z4976,Z1268,Z1268⟩,⟨(R u106 Z2172 106),Z5666,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,Z6555,Z3086,Z3086⟩⟩,⟨⟨(R u106 Z503 106),Z4352,Z7746,(R u106 Z503 106)⟩,⟨Z1496,Z5104,Z1496,Z1496⟩,⟨(R u38 Z2357 38),Z5828,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),(R Z6737 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,Z4733,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5349 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6040 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,Z6933,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3760,Z7144,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1065,Z4889,Z1065,Z1065⟩,⟨Z2019,Z5562,Z2019,Z2019⟩,⟨(R u113 Z2952 113),(R Z6338 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4036,(R Z7635 u92 92),(R u79 Z343 79)⟩,⟨Z1300,Z5001,Z1300,Z1300⟩,⟨Z2215,Z5707,Z2215,Z2215⟩,⟨(R u63 Z3140 63),Z6599,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4464,(R Z7849 u116 116),(R u79 Z557 79)⟩,⟨Z1513,Z5140,Z1513,Z1513⟩,⟨(R Z2398 u102 102),Z5864,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z722,Z4756,Z722,Z722⟩,⟨Z1796,(R Z5371 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R Z6090 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3503,(R Z6974 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3826,(R (R Z7332 u83 83) u92 92),(R Z164 u20 20)⟩,⟨Z1141,Z4909,Z1141,Z1141⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5603,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2995,(R Z6454 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),Z4112,(R (R Z7682 u92 92) u116 116),(R u65 Z434 65)⟩,⟨Z1349,Z5033,Z1349,Z1349⟩,⟨(R u108 Z2277 108),Z5744,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3196,Z6666,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4552,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,Z5179,Z1542,Z1542⟩,⟨(R u49 Z2511 49),(R Z5954 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z6846 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4791 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1830 40),(R Z5411 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2768,Z6126,Z2768,Z2768⟩,⟨Z3572,Z7000,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,Z7412,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4948 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2107 u42 42),Z5643,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),Z6503,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4188,(R Z7709 u116 116),(R Z481 u42 42)⟩,⟨Z1413,(R Z5074 u86 86),Z1413,Z1413⟩,⟨Z2319,Z5776,Z2319,Z2319⟩,⟨Z3217,(R Z6704 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z676,Z4676,Z676,Z676⟩,⟨Z1606,(R Z5325 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2542 49),(R Z6006 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z6883 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z763 15),Z4824,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),Z5454,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z6167,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,Z7078,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,Z7124,(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4858,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u38 Z1942 38),Z5519,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6292 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3973,Z7586,(R u15 Z309 15)⟩,⟨(R Z1282 u81 81),Z4981,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5670,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6560 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4368,(R Z7767 u116 116),(R u15 Z513 15)⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨Z2364,Z5835,Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,Z4740,Z710,Z710⟩,⟨(R Z1736 u42 42),(R Z5353 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2652,Z6058,Z2652,Z2652⟩,⟨Z3452,(R Z6943 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7159,Z88⟩,⟨(R (R Z1072 u81 81) u86 86),Z4893,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2028 u104 104),Z5580,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6402 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4052,(R Z7641 u92 92),Z353⟩,⟨(R u82 Z1319 82),Z5008,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u108 Z2223 108),Z5713,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),Z6616,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z568,Z4496,Z568,Z568⟩,⟨Z1517,Z5147,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5868,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4762,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1812,(R Z5377 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z6095,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,(R Z6981 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z194,Z3832,(R (R Z7342 u83 83) u92 92),Z194⟩,⟨(R Z1154 u24 24),Z4917,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5607,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3002,(R Z6464 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R (R Z7686 u92 92) u116 116),(R u65 Z446 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5043,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5749,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3200,Z6671,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z4576,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1549,Z5186,Z1549,Z1549⟩,⟨(R u113 Z2525 113),(R (R Z5968 u68 68) u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z6852 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4798 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 Z1846 108),(R Z5415 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2781,Z6132,Z2781,Z2781⟩,⟨Z3589,(R Z7031 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z255,Z3875,(R Z7430 u92 92),Z255⟩,⟨Z1235,Z4953,Z1235,Z1235⟩,⟨(R u106 Z2112 106),Z5647,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),Z6519,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4268 u86 86),Z7728,(R Z485 u42 42)⟩,⟨Z1468,(R Z5078 u86 86),Z1468,Z1468⟩,⟨Z2338,Z5780,Z2338,Z2338⟩,⟨Z3222,Z6711,Z3222,Z3222⟩⟩,⟨⟨Z688,Z4692,Z688,Z688⟩,⟨(R Z1630 u24 24),(R Z5329 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6016 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z6891,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z767 15),Z4834,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5468,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2840 127),(R Z6242 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,Z7096,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R Z7107 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),Z4843,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1931 38),Z5495,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2852 127),(R Z6252 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z267 38),Z3880,Z7443,(R u38 Z267 38)⟩,⟨Z1257,Z4963,Z1257,Z1257⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5652,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3061 127),Z6532,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z496,(R Z4300 u86 86),Z7733,Z496⟩,⟨Z1479,(R Z5086 u86 86),Z1479,Z1479⟩,⟨Z2345,Z5785,Z2345,Z2345⟩,⟨Z3227,(R Z6720 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z693,Z4712,Z693,Z693⟩,⟨Z1659,(R Z5339 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z6024 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z6900,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7131,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4865,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1981 40),Z5539,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u49 Z2929 49),Z6318,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3996,Z7611,(R u15 Z320 15)⟩,⟨Z1288,Z4989,Z1288,Z1288⟩,⟨(R u106 Z2182 106),Z5698,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3109 108),Z6567,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4423,(R Z7791 u116 116),(R u79 Z543 79)⟩,⟨Z1506,Z5128,Z1506,Z1506⟩,⟨(R u106 Z2380 106),Z5856,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3249 127),(R Z6783 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4748,Z715,Z715⟩,⟨Z1770,(R Z5362 u86 86),Z1770,Z1770⟩,⟨(R Z2669 u20 20),Z6067,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,Z6967,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7171 u116 116),(R u1 Z104 1)⟩,⟨Z1086,Z4900,Z1086,Z1086⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5585,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2978,Z6436,Z2978,Z2978⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4076,(R (R Z7649 u92 92) u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨(R u82 Z1331 82),Z5015,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5729,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3166 127),Z6624,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4516,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1529,Z5154,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5879,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6835 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4767,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1818,(R Z5393 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6106 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,Z6990,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3858,(R Z7352 u83 83),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4938 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2050 40),Z5616,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3007 106),(R (R Z6482 u92 92) u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z455,Z4152,Z7693,Z455⟩,⟨Z1398,Z5050,Z1398,Z1398⟩,⟨(R u108 Z2288 108),Z5763,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3209,Z6695,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),Z4588,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5191,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5986 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4812,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1880 38),Z5433,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6153,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3596,Z7036,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R (R Z7115 u92 92) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4848,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5504,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u40 Z2862 40),(R Z6272 u83 83),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z7487 u116 116),(R Z295 u102 102)⟩,⟨Z1264,Z4968,Z1264,Z1264⟩,⟨(R u106 Z2168 106),Z5660,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3071,Z6540,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z500 106),Z4324,Z7739,(R u106 Z500 106)⟩,⟨Z1490,Z5099,Z1490,Z1490⟩,⟨Z2351,Z5823,Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z703,Z4724,Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z6031,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R Z6928 u83 83),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7136,(R u1 Z42 1)⟩,⟨Z1039,Z4879,Z1039,Z1039⟩,⟨Z1990,Z5548,Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z6327,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R Z7631 u116 116),(R u79 Z335 79)⟩,⟨Z1294,Z4998,Z1294,Z1294⟩,⟨Z2204,Z5704,Z2204,Z2204⟩,⟨(R u63 Z3126 63),(R Z6591 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4448,Z7813,(R u79 Z551 79)⟩,⟨Z1510,Z5136,Z1510,Z1510⟩,⟨(R u106 Z2387 106),Z5860,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3253 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4753,Z719,Z719⟩,⟨Z1787,(R Z5368 u86 86),Z1787,Z1787⟩,⟨(R Z2673 u20 20),Z6085,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,(R Z6971 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3800,(R Z7321 u83 83),Z146⟩,⟨(R Z1100 u24 24),(R Z4905 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2038 40),Z5596,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2991 u42 42),Z6448,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4100,(R (R Z7664 u92 92) u116 116),(R u1 Z414 1)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨(R u108 Z2274 108),Z5739,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3188,Z6660,Z3188,Z3188⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4540,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1536,Z5169,Z1536,Z1536⟩,⟨(R u108 Z2493 108),Z5923,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3270 63),(R Z6839 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4787 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1824 40),(R Z5405 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2753,(R Z6122 u92 92),Z2753,Z2753⟩,⟨Z3559,Z6997,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3862,(R Z7393 u83 83),(R u65 Z232 65)⟩,⟨(R u88 Z1217 88),(R Z4942 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2096,Z5631,Z2096,Z2096⟩,⟨Z3013,(R Z6492 u92 92),Z3013,Z3013⟩⟩,⟨⟨Z471,Z4176,(R Z7702 u116 116),Z471⟩,⟨Z1406,Z5054,Z1406,Z1406⟩,⟨Z2301,Z5767,Z2301,Z2301⟩,⟨Z3213,Z6700,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5317 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z5998 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z6879 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4818,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,Z5450,Z1913,Z1913⟩,⟨(R u63 Z2815 63),Z6162,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,(R Z7067 u83 83),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,Z7119,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4855,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5511,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R Z2881 u24 24),(R Z6286 u83 83),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3934,(R (R Z7575 u92 92) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1271,Z4977,Z1271,Z1271⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5667,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3089,Z6556,Z3089,Z3089⟩⟩,⟨⟨(R u106 Z504 106),Z4356,(R Z7763 u116 116),(R u106 Z504 106)⟩,⟨Z1497,Z5105,Z1497,Z1497⟩,⟨Z2358,Z5832,Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6738 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,(R Z4735 u86 86),Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6051,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z6934 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7148,(R u65 Z68 65)⟩,⟨Z1069,Z4890,Z1069,Z1069⟩,⟨(R Z2024 u104 104),Z5563,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),Z6342,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4040,(R Z7637 u92 92),(R u79 Z344 79)⟩,⟨Z1301,Z5002,Z1301,Z1301⟩,⟨(R u108 Z2217 108),Z5709,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3151 127),Z6607,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z562,Z4468,Z7851,Z562⟩,⟨Z1514,Z5144,Z1514,Z1514⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z723,Z4757,Z723,Z723⟩,⟨Z1797,(R Z5372 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2707 49),(R Z6091 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z6978 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3828,(R (R Z7334 u83 83) u92 92),(R Z165 u20 20)⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5604,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u106 Z2997 106),(R Z6456 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4116,(R Z7683 u92 92),(R u65 Z437 65)⟩,⟨Z1364,Z5034,Z1364,Z1364⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5746,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3197,Z6667,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z631 15),Z4560,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1545,Z5183,Z1545,Z1545⟩,⟨(R u49 Z2512 49),(R Z5958 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3274 63),(R Z6847 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4795 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1831 40),(R Z5412 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u38 Z2769 38),Z6128,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3575,(R Z7006 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3868,Z7422,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4949 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2108 u42 42),Z5644,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3030 63),Z6504,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4256 u86 86),Z7710,(R Z482 u42 42)⟩,⟨(R Z1418 u20 20),(R Z5075 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2326,Z5777,Z2326,Z2326⟩,⟨Z3218,(R Z6706 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z677,Z4680,Z677,Z677⟩,⟨(R Z1627 u24 24),(R Z5326 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),(R Z6008 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6888,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),Z4825,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),Z5460,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2829,Z6168,Z2829,Z2829⟩,⟨Z3620,(R Z7079 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7125 u116 116),(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4860,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u38 Z1943 38),Z5521,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2912,(R Z6302 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),Z3975,Z7587,(R u15 Z314 15)⟩,⟨(R Z1283 u81 81),Z4983,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5671,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3095 u44 44),Z6562,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4380,Z7768,(R u15 Z518 15)⟩,⟨Z1502,Z5124,Z1502,Z1502⟩,⟨(R u38 Z2368 38),Z5836,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3243 63),(R Z6746 u68 68),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z711,Z4741,Z711,Z711⟩,⟨(R u106 Z1752 106),(R Z5355 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2655,Z6059,Z2655,Z2655⟩,⟨Z3455,Z6944,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z7162,(R u1 Z89 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4894,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2029,Z5581,Z2029,Z2029⟩,⟨Z2961,Z6410,Z2961,Z2961⟩⟩,⟨⟨(R u40 Z360 40),(R Z4060 u86 86),(R Z7642 u92 92),(R u40 Z360 40)⟩,⟨Z1321,Z5009,Z1321,Z1321⟩,⟨(R u108 Z2224 108),Z5714,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),(R Z6619 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,Z4500,Z573,Z573⟩,⟨Z1518,Z5149,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5869,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4763,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1813,(R Z5378 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2732 113),Z6096,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3530,Z6982,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3842,(R Z7343 u83 83),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z4918,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5609,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u106 Z3003 106),(R Z6470 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R Z7687 u92 92),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),Z5044,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5750,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3201,Z6672,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),Z4577,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1550 u86 86),Z5187,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),(R Z5970 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4801,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5416 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2790,Z6139,Z2790,Z2790⟩,⟨Z3591,Z7032,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z261,Z3876,(R (R Z7431 u92 92) u116 116),Z261⟩,⟨Z1236,Z4954,Z1236,Z1236⟩,⟨(R u106 Z2115 106),Z5648,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3050 127),Z6520,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,(R Z4276 u86 86),Z7729,Z486⟩,⟨Z1469,(R Z5080 u86 86),Z1469,Z1469⟩,⟨Z2341,Z5781,Z2341,Z2341⟩,⟨Z3223,Z6712,Z3223,Z3223⟩⟩,⟨⟨Z689,Z4696,Z689,Z689⟩,⟨(R Z1631 u24 24),(R Z5330 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z6895,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z768 15),Z4836,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5469,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2846 127),(R Z6244 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,Z7103,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R Z7108 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),Z4845,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1932 38),Z5496,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2855,(R Z6256 u83 83),Z2855,Z2855⟩⟩,⟨⟨Z275,Z3881,Z7444,Z275⟩,⟨Z1259,Z4964,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5653,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3062 127),Z6535,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z497,(R Z4304 u86 86),Z7735,Z497⟩,⟨Z1480,(R Z5087 u86 86),Z1480,Z1480⟩,⟨Z2347,Z5786,Z2347,Z2347⟩,⟨Z3228,(R Z6721 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z694,Z4716,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6026 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3359,(R Z6917 u83 83),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7133,(R u1 Z37 1)⟩,⟨Z1023,Z4866,Z1023,Z1023⟩,⟨(R u40 Z1983 40),Z5540,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2930 49),Z6319,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4000,Z7628,(R u79 Z328 79)⟩,⟨Z1289,Z4990,Z1289,Z1289⟩,⟨(R u106 Z2187 106),Z5700,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6568,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z544 79),Z4428,Z7792,(R u79 Z544 79)⟩,⟨Z1507,Z5130,Z1507,Z1507⟩,⟨(R u106 Z2381 106),Z5857,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3250 127),(R Z6784 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4749,Z716,Z716⟩,⟨Z1773,(R Z5363 u86 86),Z1773,Z1773⟩,⟨(R Z2670 u20 20),Z6071,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3463,(R Z6968 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7172,(R u65 Z127 65)⟩,⟨Z1096,Z4901,Z1096,Z1096⟩,⟨(R u40 Z2035 40),Z5587,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2988 u42 42),(R Z6438 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z406,Z4080,(R Z7650 u92 92),Z406⟩,⟨(R u82 Z1332 82),Z5016,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5730,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3175,Z6627,Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),Z4524,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1530,Z5155,Z1530,Z1530⟩,⟨Z2454,(R Z5890 u83 83),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4784 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1819 40),(R Z5394 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2744 113),(R Z6108 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,Z6991,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3859,(R (R Z7359 u83 83) u116 116),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4939 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2055 40),Z5628,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u106 Z3008 106),(R Z6486 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z459,Z4160,(R Z7694 u116 116),Z459⟩,⟨Z1400,Z5051,Z1400,Z1400⟩,⟨(R u108 Z2293 108),Z5764,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3210,Z6696,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5990 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z6870 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4813,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z5440,Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),Z6156,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3613,(R Z7057 u83 83),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7116 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4849,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5506,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u40 Z2865 40),(R Z6280 u83 83),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3886,Z7488,(R (R Z296 u86 86) u102 102)⟩,⟨Z1265,Z4969,Z1265,Z1265⟩,⟨(R u106 Z2170 106),Z5661,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3075,Z6546,Z3075,Z3075⟩⟩,⟨⟨(R u106 Z501 106),Z4332,Z7740,(R u106 Z501 106)⟩,⟨Z1494,Z5100,Z1494,Z1494⟩,⟨Z2352,Z5824,Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R Z6729 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,Z4728,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5347 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6032,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R (R Z6929 u83 83) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7139,(R u1 Z44 1)⟩,⟨Z1063,Z4880,Z1063,Z1063⟩,⟨Z2015,Z5549,Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6334,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4028,Z7632,(R u79 Z340 79)⟩,⟨Z1295,Z4999,Z1295,Z1295⟩,⟨(R Z2212 u44 44),Z5705,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z6595,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4452,(R Z7815 u116 116),(R u79 Z555 79)⟩,⟨Z1511,Z5137,Z1511,Z1511⟩,⟨Z2390,Z5861,Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R Z6816 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,Z4754,Z720,Z720⟩,⟨Z1788,(R Z5369 u86 86),Z1788,Z1788⟩,⟨Z2700,Z6087,Z2700,Z2700⟩,⟨Z3498,(R Z6972 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z150,Z3820,(R Z7330 u83 83),Z150⟩,⟨(R (R Z1102 u18 18) u24 24),Z4907,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u40 Z2039 40),Z5598,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2992,(R Z6450 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4104,(R Z7665 u92 92),(R u1 Z415 1)⟩,⟨Z1343,Z5020,Z1343,Z1343⟩,⟨(R u108 Z2275 108),Z5740,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3194,(R Z6662 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨Z1538,Z5170,Z1538,Z1538⟩,⟨(R Z2504 u104 104),(R Z5943 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),(R Z6844 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4788 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1825 40),(R Z5408 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2757,(R Z6124 u92 92),Z2757,Z2757⟩,⟨Z3560,(R Z6998 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R (R Z7395 u83 83) u116 116),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z4944 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2104 u42 42),Z5638,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩,⟨⟨Z473,Z4180,Z7703,Z473⟩,⟨Z1407,Z5055,Z1407,Z1407⟩,⟨Z2314,Z5774,Z2314,Z2314⟩,⟨Z3214,(R Z6702 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5321 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5999 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3319,(R (R Z6881 u68 68) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),Z4822,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z5451,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2820 63),Z6164,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3617,Z7069,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7120,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4856,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5517,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u88 Z2889 88),(R Z6288 u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z300,Z3942,(R Z7576 u92 92),Z300⟩,⟨Z1273,Z4979,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5668,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3092 u44 44),(R Z6558 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z506,Z4360,Z7764,Z506⟩,⟨Z1499,Z5111,Z1499,Z1499⟩,⟨(R u38 Z2362 38),Z5833,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3239 63),(R Z6739 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,Z4737,Z708,Z708⟩,⟨Z1712,(R Z5351 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6054 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,Z6935,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3763,Z7150,(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4891,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2025 u104 104),Z5573,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z6344,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4044,(R Z7639 u92 92),(R u79 Z346 79)⟩,⟨Z1304,Z5004,Z1304,Z1304⟩,⟨(R u108 Z2218 108),Z5711,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3152 127),Z6608,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z565,Z4484,(R Z7852 u116 116),Z565⟩,⟨Z1515,Z5145,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5866,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4758,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,(R Z5374 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2719 49),(R Z6092 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R (R Z6979 u92 92) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3829,(R (R (R Z7340 u83 83) u92 92) u116 116),(R Z166 u20 20)⟩,⟨(R Z1151 u24 24),Z4911,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5605,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2998,(R Z6459 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z440 65),Z4120,(R Z7684 u92 92),(R u65 Z440 65)⟩,⟨Z1366,Z5035,Z1366,Z1366⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5747,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3198,Z6668,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z632 15),Z4568,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1547 u86 86),Z5184,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2515 49),(R Z5960 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z6848 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4796 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,(R Z5413 u86 86),Z1834,Z1834⟩,⟨Z2771,Z6130,Z2771,Z2771⟩,⟨Z3579,Z7012,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z244,Z3873,(R Z7423 u92 92),Z244⟩,⟨(R u88 Z1228 88),(R Z4950 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2109,Z5645,Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z6510,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4263 u86 86),Z7721,(R Z483 u42 42)⟩,⟨Z1447,(R Z5076 u86 86),Z1447,Z1447⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨Z3220,(R Z6707 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z678,Z4684,Z678,Z678⟩,⟨(R Z1628 u24 24),(R Z5327 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6013 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z6889 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),Z4827,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z5461,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6234 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,Z7081,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,Z7126,(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4862,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u38 Z1944 38),Z5531,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2920 49),(R Z6304 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3976,(R Z7594 u116 116),(R u15 Z315 15)⟩,⟨(R Z1285 u81 81),Z4986,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5683,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3096 u44 44),Z6563,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4384,Z7772,(R u15 Z519 15)⟩,⟨Z1503,Z5125,Z1503,Z1503⟩,⟨(R u106 Z2375 106),Z5853,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3244 63),(R Z6747 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z712,Z4743,Z712,Z712⟩,⟨(R u106 Z1753 106),(R Z5359 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2658,Z6062,Z2658,Z2658⟩,⟨Z3456,Z6945,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z7168,(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),Z4897,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5582,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z2965,Z6411,Z2965,Z2965⟩⟩,⟨⟨(R u40 Z366 40),Z4064,(R Z7643 u92 92),(R u40 Z366 40)⟩,⟨(R u82 Z1322 82),Z5010,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2235,Z5715,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z6620 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z577,Z4504,Z577,Z577⟩,⟨Z1519,Z5151,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5870,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6829 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4764,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1814,(R Z5379 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z6098,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,Z6984,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3843,(R Z7349 u83 83),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z4919,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2047 40),Z5613,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3004,(R Z6472 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z449 65),Z4140,Z7688,(R u65 Z449 65)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5045,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5751,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3202,(R Z6690 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z646 79),Z4579,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1551 u86 86),Z5188,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2527 113),(R Z5978 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z6854 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4809,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R Z5417 u86 86),Z1871,Z1871⟩,⟨(R Z2800 u102 102),Z6140,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3593,Z7033,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3877,(R Z7432 u92 92),(R u38 Z262 38)⟩,⟨Z1241,Z4955,Z1241,Z1241⟩,⟨(R u106 Z2116 106),Z5649,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3051 127),(R Z6522 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z488,(R Z4284 u86 86),(R Z7730 u116 116),Z488⟩,⟨Z1470,(R Z5082 u86 86),Z1470,Z1470⟩,⟨Z2342,Z5782,Z2342,Z2342⟩,⟨Z3224,(R Z6713 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z690,Z4700,Z690,Z690⟩,⟨(R u88 Z1646 88),(R Z5334 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2572 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z785 79),Z4837,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5470,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2847 127),(R (R Z6246 u83 83) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,(R Z7104 u116 116),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30116 ok30116)
