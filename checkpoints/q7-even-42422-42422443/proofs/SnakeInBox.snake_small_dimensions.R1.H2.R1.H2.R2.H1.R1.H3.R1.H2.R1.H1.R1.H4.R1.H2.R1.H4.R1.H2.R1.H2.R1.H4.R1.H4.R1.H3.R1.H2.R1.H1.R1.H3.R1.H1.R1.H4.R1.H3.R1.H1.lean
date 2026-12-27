import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s29010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 7231871355800711905300) (lf 57349)) (node (lf 31338833174537) (lf 1008919579315667022) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 9150593962542034059310) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 909832139095752740) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1188972292462395396) (lf 3318163) (lf 7674728330355460833316) (lf 1188972292462395396)) (node (lf 25841409253391) (lf 927827290380304412) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056162730178) (lf 13825065024) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161131920359472) (lf 127558314950704) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295408787) (lf 1008895937198424092) (lf 945864778902454320) (lf 14295408787)) (node (lf 31339772796951) (lf 8264961092519480180776) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139091) (lf 1080987063388209228) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 1004418178912763974) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 270351) (lf 1116999921649516590) (lf 8117504252211544850506) (lf 270351)) (node (lf 68723839311925) (lf 8043600165833586163756) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 105015708942348) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 846766893925957644) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335431) (lf 3522871) (lf 7231952420594004721684) (lf 1335431)) (node (lf 101716168335497) (lf 1080987068958376032) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132727140427) (lf 116553870213172) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117024664621449384) (lf 1004400584578973734) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624500363) (lf 3342697) (lf 7674674288259443916838) (lf 13624500363)) (node (lf 62126769446959) (lf 981870486714155036) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879364) (lf 1135023662652096576) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 990896933328093234) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 13087604776) (lf 8560136028093227171896) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 119858042454056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 122606552866852) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615707) (lf 1044957723190165586) (lf 8389615707) (lf 8389615707))) (node (node (lf 303139) (lf 963877534855512118) (lf 303139) (lf 303139)) (node (lf 1135011022429847708) (lf 1135001672419377196) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 127558314950668) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 101158828245004) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 9003001981259928535060) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 6862963500321660567580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912858300615) (lf 123151745384500) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517093) (lf 1098983323579875366) (lf 16980517093) (lf 16980517093))) (node (node (lf 13892968591) (lf 3539321) (lf 1044928579018031146) (lf 13892968591)) (node (lf 133603213631667) (lf 774711499179786280) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 138552290541646) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 1004423675531460664) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12550643867) (lf 837764099630121004) (lf 8560235107285029503032) (lf 12550643867)) (node (lf 136351858475176) (lf 8855392010868080934952) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 105012487651336) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084829) (lf 7748299118475156291592) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 125905692598437) (lf 1597504) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 9298140892434703007788) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1004406080929234964) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 891816085010481164) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 1098968476816900132) (lf 4764852231)) (node (lf 24741897609229) (lf 85767007666204) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 954863182198439990) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 1004423674591936554) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 119859854393379) (lf 990893079265738800) (lf 12013723795)) (node (lf 64324987412517) (lf 8855220874082240544808) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843415) (lf 954876376337989708) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 891820491177246788) (lf 7986667575) (lf 7986667575))) (node (node (lf 85835946946058649289785356) (lf 1080958479508570156) (lf 7748542345840383574084) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 819749693805723692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1004423672310235144) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 945830694041813000) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100616656707719) (lf 14362894422) (lf 100616656707719) (lf 100616656707719)) (node (lf 125358554259650) (lf 1116988373153087534) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577798375) (lf 860278799299035172) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 1044946171204288524) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 6936741465019331723284) (lf 90119)) (node (lf 26940786647049) (lf 981901280086278228) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 12214255668) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028456) (lf 1004418176631062564) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11342520455) (lf 3473761) (lf 8560226089090658467876) (lf 11342520455)) (node (lf 91277957943849737030778894) (lf 1080949679992602652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 16107044928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 1004403883919212594) (lf 17248952553) (lf 17248952553))) (node (node (lf 117108525670533) (lf 1134996726765027356) (lf 990902974870536240) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 7822257249148155150376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 8265105228598277226574) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130793) (lf 1044957722384859206) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269903) (lf 10939269172) (lf 8560280153176907939914) (lf 1269903)) (node (lf 33538661785629) (lf 102266124582956) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 107764957872140) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 936838887815544844) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3522875) (lf 9002839851673342902292) (lf 1597579)) (node (lf 128105521160357) (lf 1135043458626453624) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458688525) (lf 138546787123252) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255266891) (lf 1004406082137194534) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 7453331373773036159014) (lf 9887797112474035109892)) (node (lf 62126769446953) (lf 7896134290838605381660) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916693) (lf 13825065036) (lf 14295916693) (lf 14295916693)) (node (lf 16846315699) (lf 1098983324385181746) (lf 16846315699) (lf 16846315699))) (node (node (lf 1515671) (lf 954870334661230632) (lf 7748515317645549535288) (lf 1515671)) (node (lf 66524279136309) (lf 138549740404776) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 122608834625599) (lf 68725987057749) (lf 68725987057749)) (node (lf 114248065300118170422165562) (lf 1044957723861254236) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1351843) (lf 1135007172595253302) (lf 1351843) (lf 1351843)) (node (lf 516155) (lf 117659287601196) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1004392886789505044) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 114354578391052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 6936723459416915230756) (lf 11074084997)) (node (lf 102815948431499) (lf 7822194192156302082076) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 1008922871206674484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554573144292) (lf 860285396771553322) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 13959807112) (lf 3375485) (lf 9002839863767970807850) (lf 13959807112)) (node (lf 1089973376620322978) (lf 7822194198753371848744) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002017000365523092) (lf 136353669906516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 1099000916973879352) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627467) (lf 13087637548) (lf 8117450201319434911804) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9150593959243499175976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 860288693024784392) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 738665108900970504) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026913085091496068) (lf 116559171977280) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 680003) (lf 837765192095268910) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 1004411578487455764) (lf 1876165) (lf 1876165)) (node (lf 3178765) (lf 1044938474622779404) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 6936804524210208047140) (lf 9597689991)) (node (lf 33538393350157) (lf 1008892084880834588) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429430990) (lf 9150539923744552026166) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911055) (lf 105015708942384) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 89620667072540) (lf 891816085010481200) (lf 14161436819)) (node (lf 64325524332597) (lf 11274715176) (lf 64325524332597) (lf 64325524332597)) (node (lf 2040021) (lf 963886874261880908) (lf 2040021) (lf 2040021)) (node (lf 16712130743) (lf 936856487451033668) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 107214061076526) (lf 8117504248913009967172) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 94563100688428) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1099000913752653832) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 8117414143935113560072) (lf 1056887) (lf 1056887))) (node (node (lf 8486322024707362447522) (lf 16644595832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026937276495052932) (lf 119858445107246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 105014366699556) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1044949469739221004) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 909808493555744788) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1135023667417153620) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 102259682132020) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789388457) (lf 1044957720103157796) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3162467) (lf 828753594659766310) (lf 1138699)) (node (lf 1071961176664260774) (lf 116558702215196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 119852807848000) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 1004410480989077554) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 878297596123529256) (lf 990907372917112880) (lf 5838921751)) (node (lf 135802102669479) (lf 954855485616947240) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 8265123246295321624660) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 1004418179181199434) (lf 16712114409) (lf 16712114409))) (node (node (lf 1564823) (lf 119859854393396) (lf 1564823) (lf 1564823)) (node (lf 103916399599773) (lf 11543248940) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 111063492804620) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 846767993437601804) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3408193) (lf 8117450179329202356244) (lf 1089541)) (node (lf 1044936279962468516) (lf 92369446043676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51132458639373) (lf 14362001460) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925323) (lf 1004413778718703654) (lf 1925323) (lf 1925323))) (node (node (lf 5301723147) (lf 3195253) (lf 7748515307749944885286) (lf 5301723147)) (node (lf 1466419) (lf 9150539909450900865052) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 15033172044) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 882810542673657912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515657) (lf 1080971124227833896) (lf 7674755362948341383224) (lf 1515657)) (node (lf 35737953542185) (lf 1008898681950797864) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 122604673400840) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 666607512983797768) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 102265520750650) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 138550008840236) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1004396185324437524) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 846774590507466764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3260747) (lf 6789167521225479897124) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 783712100559470620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 12214337590) (lf 1712209) (lf 1712209)) (node (lf 138554170441900) (lf 1004406082405629994) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 5570207763) (lf 3506557) (lf 8560136020396645777450) (lf 5570207763)) (node (lf 33538930286643) (lf 9297933724652820332584) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672326) (lf 136354072559706) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1117027414004498644) (lf 1004411581171810364) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1286173) (lf 927848737165393964) (lf 9002920938456868274236) (lf 1286173)) (node (lf 138001394393267) (lf 6862972516317008347180) (lf 138001394393267) (lf 138001394393267)) (node (lf 9298167940976811344028) (lf 1004410478170505224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599029) (lf 8560027915313891016712) (lf 16980599029) (lf 16980599029))) (node (node (lf 30239724199943) (lf 131954482479168) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 1135002771930906670) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 945860935041040404) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 936856480001851404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 9002839860469435924516) (lf 13355835527)) (node (lf 11611234469) (lf 102265050841116) (lf 11611234469) (lf 11611234469)) (node (lf 63228026216531) (lf 1008908577555349562) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 107764957872176) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 878304192388087836) (lf 1044938474622779440) (lf 46732801187861)) (node (lf 33538661720085) (lf 963862685005807656) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 1117009263874179148) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 990899682979577924) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730837) (lf 11678277678) (lf 8560235113882099269700) (lf 121508719730837)) (node (lf 68723839311931) (lf 981879282806980652) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695248) (lf 122606552645644) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 9002956938666584981512) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1384489) (lf 117660831105100) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511682) (lf 138550143057966) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 860288694903832612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 1098999263142838284) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1098959680723877908) (lf 1335429)) (node (lf 57728185999369) (lf 1008926176385433690) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053955576127045770) (lf 1135009369000722484) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063144) (lf 1004396186532397094) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 3342691) (lf 6789203551122010554406) (lf 11476787339)) (node (lf 35737416622125) (lf 136349911810076) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045637) (lf 138546787221568) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 1004413779524010034) (lf 7718199347) (lf 7718199347))) (node (node (lf 1761431) (lf 837761900606865448) (lf 6936804531906789441586) (lf 1761431)) (node (lf 7010591510958326464662) (lf 11274911784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 9298276022413756923988) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185273) (lf 1099000918181838922) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999903581216882830) (lf 13087719478) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 103916332482716) (lf 981879282807078956) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876131) (lf 122609640030220) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 846770192460890124) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 9002947938064399990804) (lf 4630585349)) (node (lf 1400875) (lf 9297915703657241051164) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 16643981364) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 990896932522786854) (lf 15772246187) (lf 15772246187))) (node (node (lf 1433743) (lf 3375481) (lf 828755793683021866) (lf 1433743)) (node (lf 92484965266054652776169490) (lf 6420241649148895789096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832803989) (lf 116562057658446) (lf 14832803989) (lf 14832803989)) (node (lf 112434676557187077582389332) (lf 1004413779926663224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107144219) (lf 94568939159596) (lf 7748569360841078079544) (lf 6107144219)) (node (lf 12416639145) (lf 7822347321140702724136) (lf 12416639145) (lf 12416639145)) (node (lf 68725718491165) (lf 1004392885984198664) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 990866690986311688) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241712) (lf 1116987273641558060) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 1004400583371014164) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 936849882931986444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3408207) (lf 846766893926055972) (lf 1543577607)) (node (lf 26941055131685) (lf 819740897712701468) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1135007169977516086) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 1004411579963850794) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3441023) (lf 846774590507466800) (lf 10134659219)) (node (lf 33538661834789) (lf 95668786282536) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 138553498501216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 990896933999181884) (lf 8121147507) (lf 8121147507))) (node (node (lf 33537050976269) (lf 981879287706239020) (lf 9002956967253887303740) (lf 33537050976269)) (node (lf 102816351084699) (lf 7600842279266732589100) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1004413776705437704) (lf 1826911) (lf 1826911)) (node (lf 17249050845) (lf 8560036922513145774088) (lf 17249050845) (lf 17249050845))) (node (node (lf 88859811084653856798556166) (lf 1335372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953868503918561476612) (lf 11677466670) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 1044940126843371540) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1098986069003108364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3473755) (lf 8117414159328276348964) (lf 1122313)) (node (lf 1433647) (lf 8855274910680699322396) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1008908577555447866) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 122609103093808) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981059645083369476) (lf 927848736091652124) (lf 945863679390810160) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 819747495453573160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072694859) (lf 1008926169741606988) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926621122665) (lf 1098986074036666436) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 120958896808090) (lf 963877534318641198) (lf 9003056050843736145988) (lf 120958896808090)) (node (lf 33539064438813) (lf 100067101294636) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305041) (lf 12818186252) (lf 15101305041) (lf 15101305041)) (node (lf 2105567) (lf 846758097832804364) (lf 2105567) (lf 2105567))) (node (node (lf 57727112241189) (lf 138551552344140) (lf 57727112241189) (lf 57727112241189)) (node (lf 963883583311200390) (lf 1116988373153185838) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500754985) (lf 882810541331480612) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309863) (lf 6936714443421567451156) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 7748380189865518874644) (lf 155653)) (node (lf 57728185999399) (lf 1080977173353726030) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033081294923) (lf 9298276001523035996206) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282160193960349040680) (lf 1004413778584485924) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 145138219294726) (lf 3375457) (lf 8560172045895129923620) (lf 145138219294726)) (node (lf 61026049810471) (lf 954848888547180572) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 14227767360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194345) (lf 134153237332016) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537312389) (lf 1008913529384468508) (lf 990900775847247920) (lf 10537312389)) (node (lf 65424767508531) (lf 9150404808059149271080) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003542139083) (lf 1117015860944044108) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 990900782491205702) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 221207) (lf 1135014320159031342) (lf 8560226109981379395658) (lf 221207)) (node (lf 35738221912093) (lf 8264961094718503436332) (lf 35738221912093) (lf 35738221912093)) (node (lf 876645) (lf 122607894986764) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 882795691481792524) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597575) (lf 3359035) (lf 7674674278363839266836) (lf 1597575)) (node (lf 128105521160359) (lf 1117015865977405536) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921869) (lf 119852807749684) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 860288695038050342) (lf 1925227) (lf 1925227))) (node (node (lf 909820593553129611) (lf 3285391) (lf 8117396146029278461990) (lf 909820593553129611)) (node (lf 35737416605737) (lf 1008892084881031196) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 1117015860944044096) (lf 14832804051) (lf 14832804051)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659209) (lf 92369916100648) (lf 9002857885863061717048) (lf 10134659209)) (node (lf 1515577) (lf 123156577386536) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 122606687084582) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615675) (lf 1098993770618060882) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 981891933365026870) (lf 319523) (lf 319523)) (node (lf 138551150084252) (lf 11543347244) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990891) (lf 134153237331980) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 103358119936012) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 9003056024455457079316) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 774704902110019612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858300559) (lf 138546787221556) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175112365) (lf 1099000915765919782) (lf 16175112365) (lf 16175112365))) (node (node (lf 14026924169) (lf 3187075) (lf 6789203553321033809962) (lf 14026924169)) (node (lf 133602945163411) (lf 94569274638376) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 119860995244116) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 1044940129259290680) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698127515) (lf 94568939257900) (lf 9002956965054864048184) (lf 14698127515)) (node (lf 1531963) (lf 9150539916047970631720) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 122604673695752) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558109) (lf 8117233999950018412552) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 774711505958748292) (lf 10939367488) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565315) (lf 9150593961442522431532) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 882810540257738772) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 909830483788398604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 6789203550022498926628) (lf 2617434119)) (node (lf 33538124898317) (lf 927827290380206108) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206735) (lf 981884780365316150) (lf 15101206735) (lf 15101206735)) (node (lf 16175194319) (lf 1099000916034355242) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 1044936275599491120) (lf 14161207443)) (node (lf 64324987412501) (lf 819747494782468136) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040023) (lf 981897974504865868) (lf 2040023) (lf 2040023)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 1116987276527599660) (lf 8117477227315245695044) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 837764092583641132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1044940126038065160) (lf 1843423) (lf 1843423)) (node (lf 16980353213) (lf 990866690986606600) (lf 16980353213) (lf 16980353213))) (node (node (lf 127005875314855) (lf 14631329882) (lf 127005875314855) (lf 127005875314855)) (node (lf 116561454579844) (lf 1135002771931004974) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257863) (lf 1004393987374891044) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 1098989367538040844) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 828743699055116308) (lf 155655)) (node (lf 57727649128485) (lf 1008922877850550356) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829174300683) (lf 954863182198259764) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803303) (lf 990896932388569124) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1122437) (lf 3490145) (lf 9002947946860493013028) (lf 1122437)) (node (lf 131403384971431) (lf 1134992876326354972) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 16643981376) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 860290894866645042) (lf 16175145169) (lf 16175145169))) (node (node (lf 954848892909928580) (lf 1135014318951071772) (lf 1098989367538040880) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 8264979106917989695528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 9150593980134220103758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 1098987173548294214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564827) (lf 1597492) (lf 9003002010946742485066) (lf 1564827)) (node (lf 68723570810925) (lf 7822257251347178405932) (lf 68723570810925) (lf 68723570810925)) (node (lf 942187) (lf 122608700391436) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 1044925280483049484) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3277117) (lf 9002857866071852417044) (lf 1335443)) (node (lf 128104447385737) (lf 6346436651858344083484) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132727140421) (lf 622644) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 882810541465698342) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887797121270128132100) (lf 3506545) (lf 8117414160427787976742) (lf 9887797121270128132100)) (node (lf 11215908654132681343016) (lf 9298086840443081441308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206611) (lf 14227767372) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416360585) (lf 1008898686447255592) (lf 8117450199120411656248) (lf 12416360585)) (node (lf 35737953558569) (lf 927833887450169384) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 122609103093823) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 1099000919389798492) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368227) (lf 102265520652346) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 123156845821996) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 860278798225293332) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 115454224236556) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 7674593222366639472676) (lf 13221568645)) (node (lf 129205167038635) (lf 8043555121041219354652) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 1135023662652096564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063198040236) (lf 1004400584847409194) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1704072) (lf 3391869) (lf 7231970447087142141994) (lf 1704072)) (node (lf 1089971177395601554) (lf 8264916056523206393896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 138552693194836) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 882810542942093372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698111115) (lf 94568939356204) (lf 9002893916859104002108) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 9298167911833444024360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053717661) (lf 1004403881100640264) (lf 139103053717661) (lf 139103053717661)) (node (lf 14020102025499227422780) (lf 6789140484234552836104) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1026915284114751620) (lf 119857706909760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 95661807009838) (lf 1614019) (lf 1614019)) (node (lf 1876133) (lf 909832138022010900) (lf 1876133) (lf 1876133)) (node (lf 3195149) (lf 1098981670956531724) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3490133) (lf 7231952429390097743908) (lf 11208302727)) (node (lf 33538124849165) (lf 1080949679992504348) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 12482773050) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 122607894986800) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 107212853116956) (lf 909830483788398640) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 92364077432872) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040033) (lf 981901273039798348) (lf 2040033) (lf 2040033)) (node (lf 16577880279) (lf 1004417079266902084) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186389) (lf 878301994572759086) (lf 8560226106682844512324) (lf 103914386186389)) (node (lf 35738222026805) (lf 927836086473228332) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 105013292728332) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 7748515291257270468616) (lf 1056879) (lf 1056879))) (node (node (lf 8486285992611741450374) (lf 16913031292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 122606552743972) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1098992666072973324) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 936830091722620948) (lf 1106053)) (node (lf 31339370061833) (lf 981902379597906006) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233317385788735498) (lf 954865381221548084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899561) (lf 1098983323445657636) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885787659) (lf 3228003) (lf 846767993437683750) (lf 2885787659)) (node (lf 1071961176664260750) (lf 119857237147676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 123151745384512) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 891817741525762098) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237139) (lf 92369915904040) (lf 1098993765584617520) (lf 1237139)) (node (lf 100617327796375) (lf 1080956277062369320) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 9150566961834990714964) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 990902981514461258) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826967) (lf 123158389325876) (lf 1826967) (lf 1826967)) (node (lf 139100906021037) (lf 94563100786732) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 122609103093772) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 990883183660941324) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3440961) (lf 8560172037099036901396) (lf 872488965)) (node (lf 1044928033423917192) (lf 756690504405811228) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 14630469684) (lf 1695823) (lf 1695823)) (node (lf 1925291) (lf 936853736994242598) (lf 1925291) (lf 1925291))) (node (node (lf 5301985295) (lf 3277173) (lf 9002893904764476096550) (lf 5301985295)) (node (lf 32439284441139) (lf 9298113862040845713436) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 16107044940) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 1004410481391730744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101165137297544) (lf 1116999921246863400) (lf 8117477220718175928376) (lf 101165137297544)) (node (lf 66524816023605) (lf 1080956277062467624) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556749) (lf 860268901815189512) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315739) (lf 738665108095467528) (lf 16846315739) (lf 16846315739))) (node (node (lf 29140078370853) (lf 927843788759089210) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564847) (lf 954857684640301100) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 105013292957716) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 846777889042399244) (lf 3195139) (lf 3195139)))) (node (node (node (lf 882795696851320965) (lf 3293515) (lf 6936741473815424745508) (lf 882795696851320965)) (node (lf 8633913990596238000266) (lf 6862972507520915324956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 100060658925622) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554573095084) (lf 882810541734133802) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 3422773267) (lf 3359103) (lf 9002857878166480322602) (lf 3422773267)) (node (lf 31339638579237) (lf 783718697629237288) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672278) (lf 138553095848026) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 1004413780195098684) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129237069837) (lf 954857689941966892) (lf 8560226102284798001212) (lf 51129237069837)) (node (lf 103916399583387) (lf 783720897457799212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 891817738707189768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599005) (lf 747672308155727880) (lf 16980599005) (lf 16980599005))) (node (node (lf 56628540203047) (lf 136350381572160) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 6863008546213539004462) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1004418175557320724) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 945863679390810124) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 7231970443788607258660) (lf 11208417415)) (node (lf 12684992683) (lf 837755297698627612) (lf 12684992683) (lf 12684992683)) (node (lf 50033618214931) (lf 1080966172667019322) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856913489) (lf 122608700391472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836931262867980292) (lf 89620667170844) (lf 1098981670956531760) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 981877083783725096) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626206978131) (lf 1135023662652096588) (lf 67626206978131) (lf 67626206978131)) (node (lf 9150697582724241866934) (lf 1004423676336767044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103364630364308) (lf 13087653934) (lf 9002956971651933814852) (lf 103364630364308)) (node (lf 33539064504365) (lf 1008900880973856812) (lf 33539064504365) (lf 33539064504365)) (node (lf 12987084341976450695200) (lf 105014500835340) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 738671705165299724) (lf 2105595) (lf 2105595))) (node (node (lf 26940786663461) (lf 119859854393420) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736546106338197510) (lf 981880382318805038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1004403882979688484) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 738671705970737172) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 6936777493816350752788) (lf 1597573)) (node (lf 101716168335525) (lf 1080983770423492698) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173196812426) (lf 524340) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080992019110461608) (lf 105014500917286) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3178857) (lf 6936777503711955402790) (lf 13624270987)) (node (lf 62125695688749) (lf 138548935098396) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 1135020364117164096) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 1004417078058942514) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 92369916002344) (lf 9002839868166017318962) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 113260972589096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 9150666047623862812768) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712016057) (lf 1004418179583852624) (lf 16712016057) (lf 16712016057))) (node (node (lf 4362346525) (lf 107214598144054) (lf 4362346525) (lf 4362346525)) (node (lf 138551150198956) (lf 1008900880973955116) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925351) (lf 120959097602060) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 882798990016725004) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 32438747504683) (lf 6420241642551826022428) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 16912449588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517099) (lf 1004423674323501094) (lf 16980517099) (lf 16980517099))) (node (node (lf 1695887) (lf 3424633) (lf 846770192460939306) (lf 1695887)) (node (lf 92487031301390908245950482) (lf 774711498374479912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443416773) (lf 123159127523406) (lf 16443416773) (lf 16443416773)) (node (lf 112434676557187077582389300) (lf 945860937456959544) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6107389979) (lf 107213926858796) (lf 8117504242315940200504) (lf 6107389979)) (node (lf 136901614297257) (lf 8265069178910537269288) (lf 136901614297257) (lf 136901614297257)) (node (lf 105180088500219139439820828) (lf 860278797419986952) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846119099) (lf 6051198663690790535176) (lf 16846119099) (lf 16846119099))) (node (node (lf 88255274414891845003001860) (lf 1080966176089964602) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241696) (lf 8265096202707324796972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 860288693830090772) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 990893079265738764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 936838887815643172) (lf 2617319431)) (node (lf 33538393350187) (lf 837755296490618908) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716473473078771788) (lf 12214435894) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7449960527) (lf 909832139498405930) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 3506559) (lf 846777889042399280) (lf 10403094675)) (node (lf 33538661834773) (lf 783718699239850024) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711868629) (lf 136355548954736) (lf 16711868629) (lf 16711868629)) (node (lf 8121147495) (lf 1044940129527726140) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237020685) (lf 981891932693938220) (lf 8560280145480326545468) (lf 51129237020685)) (node (lf 138001260109995) (lf 8264925065921484406828) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 17249050813) (lf 6936741458422261956616) (lf 17249050813) (lf 17249050813))) (node (node (lf 88859811120682653817520134) (lf 1597516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512599404548) (lf 95662612414510) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 1044957719029415956) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 936859778536783884) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188972292462395396) (lf 3490139) (lf 8560136017098110894116) (lf 1188972292462395396)) (node (lf 26941189349415) (lf 9297996768450533867548) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410819158163) (lf 1135009369000869946) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577312605488242360368) (lf 122609640030256) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83418980840616371454885892) (lf 954870333855924252) (lf 990899676335603760) (lf 83418980840616371454885892)) (node (lf 93091568025198314593222676) (lf 100066832859176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961242) (lf 1080983764853276748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 1099000917779185732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120958896808084) (lf 981891932828155950) (lf 7748542346939895201862) (lf 120958896808084)) (node (lf 68723570860061) (lf 819749695282135084) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821469) (lf 14965669900) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 765702099425329164) (lf 2105535) (lf 2105535))) (node (node (lf 31339370061863) (lf 954876383787122766) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035941177349128326) (lf 9150512897748741242926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 1004410480049553444) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 7674584206371291693076) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 8117315071340380995604) (lf 286725)) (node (lf 57727112241161) (lf 1135020368882270286) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829174317131) (lf 837769590141796404) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196222757368004648) (lf 1004417077119418404) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 145138219294724) (lf 3408225) (lf 9002893903664964468772) (lf 145138219294724)) (node (lf 91277957943850287122169870) (lf 981870486714056732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 14630469696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194321) (lf 134155384815664) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295474325) (lf 1080953531236483100) (lf 936859778536783920) (lf 14295474325)) (node (lf 30239992635415) (lf 837761893963087912) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 1135030259721961548) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710125199416) (lf 1004423676470984774) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86441664369572614215221262) (lf 102265520603188) (lf 9002947967751213940810) (lf 86441664369572614215221262)) (node (lf 68723839311917) (lf 9150404810258172526636) (lf 68723839311917) (lf 68723839311917)) (node (lf 942181) (lf 105015977410572) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 891802890870751244) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3391803) (lf 7748461254658811691028) (lf 1204363)) (node (lf 128104447402121) (lf 1135030264486920288) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458688581) (lf 123151745286196) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960523) (lf 1004403883113906214) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 3375473) (lf 8560118003799113007142) (lf 42334217805837)) (node (lf 62125695672361) (lf 1080949679992700956) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916741) (lf 1135030259721961536) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 1044940128856637490) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376969) (lf 954855485616750627) (lf 7453367412465659838520) (lf 12416376969)) (node (lf 35737953558581) (lf 131952670539816) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 122608700391487) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255266907) (lf 1099000918718709842) (lf 8255266907) (lf 8255266907))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 113261241024556) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 134155384815628) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 107756703318028) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 747687701318516772) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 94568469331996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 981897974504865844) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517037) (lf 105014769352746) (lf 16980517037) (lf 16980517037))) (node (node (lf 1163400) (lf 3219847) (lf 6936777505910978658346) (lf 1163400)) (node (lf 133603213598867) (lf 774711499985092648) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 123159530176596) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 1044957721445335096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627475) (lf 107213926957100) (lf 8560280143281303289912) (lf 12550627475)) (node (lf 33539064487979) (lf 9298113868637915480104) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 860285394489851912) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 9002677715489687502856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1026915284316102818) (lf 13086851136) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1004410478975811604) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 936852081955274764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 6936777502612443775012) (lf 4764917767)) (node (lf 33538393350181) (lf 954848888547082268) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174948559) (lf 1008906378532192310) (lf 16174948559) (lf 16174948559)) (node (lf 16175194287) (lf 105015306240048) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 878296495806578716) (lf 1098979471933243440) (lf 12013756563)) (node (lf 33538930286629) (lf 837761893560385576) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950549) (lf 1008919572671742028) (lf 16711950549) (lf 16711950549)) (node (lf 16712130791) (lf 909834889686761540) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 1116999921515298860) (lf 8560199085085080240196) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 94562295382060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1044957718224109576) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 1044909887320358920) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 125357547602052) (lf 11677564974) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 860280998322323492) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 945870276460675084) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3326257) (lf 846758097833033748) (lf 155659)) (node (lf 31338833158153) (lf 1080980471888609364) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 102258876825652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404841) (lf 1004423674189283364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342520453) (lf 3514795) (lf 9003056033251550101540) (lf 11342520453)) (node (lf 131403384938639) (lf 10469605404) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 16912449600) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952529) (lf 1004406082942500914) (lf 17248952529) (lf 17248952529))) (node (node (lf 1237015) (lf 774711505823563816) (lf 1044949469739221040) (lf 1237015)) (node (lf 101717107957927) (lf 11274813480) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 9150666037728258162766) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130745) (lf 1099000917913403462) (lf 16712130745) (lf 16712130745))) (node (node (lf 1826971) (lf 13086851124) (lf 9003002015344788996178) (lf 1826971)) (node (lf 68723570810909) (lf 9150422824656682041388) (lf 68723570810909) (lf 68723570810909)) (node (lf 876579) (lf 108864469516300) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 1098968476816801804) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3350935) (lf 7453367392674450538516) (lf 1597587)) (node (lf 128105521160329) (lf 756690502795198492) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 13825065012) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 1004410480183771174) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017453136196747268) (lf 3539313) (lf 8560136018197622521894) (lf 81000834017453136196747268)) (node (lf 11216124826914795126824) (lf 8043735265026314502172) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330785941) (lf 14362001484) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056519836713138) (lf 860290895269298232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220745) (lf 1008913530189774888) (lf 8560172056890246201400) (lf 1220745)) (node (lf 66524816023607) (lf 954855485617045544) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057741) (lf 122609640030271) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 1099005865245966440) (lf 16980599019) (lf 16980599019))) (node (node (lf 1400995) (lf 12483584058) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 131952938975276) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 1004393986301149204) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 120952453464076) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 9150359765465805717532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 1135026961187029044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957100675244) (lf 860288695306485802) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 1204243) (lf 3416479) (lf 7305757423382114566186) (lf 1204243)) (node (lf 1089973376418857106) (lf 8855211866882985787432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003847) (lf 119861129461846) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 1004410481660166204) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698373275) (lf 107213927055404) (lf 7748542341442337062972) (lf 14698373275)) (node (lf 103916399648939) (lf 783720896652492844) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520916) (lf 1004406080123928584) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 14020088513050675216444) (lf 6936714436824497684488) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 123156241842240) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 11677368366) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1004413777510744084) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 891820483057057804) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 7674674287159932289060) (lf 13355786375)) (node (lf 11068316686594672508940) (lf 1134992876326256668) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 50033618231379) (lf 102259682181178) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 103360468844592) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 878301993364799516) (lf 936852081955274800) (lf 1220629)) (node (lf 64325255864357) (lf 927833887449972776) (lf 64325255864357) (lf 64325255864357)) (node (lf 136354475983060) (lf 1008922871206674508) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577880247) (lf 945863686705791044) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230805) (lf 878304193596047406) (lf 9002947964452679057476) (lf 121506572230805)) (node (lf 35738222026797) (lf 954857684640104492) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555735073) (lf 122605478772748) (lf 53332555735073) (lf 53332555735073)) (node (lf 1007735) (lf 9002893888271801679880) (lf 1007735) (lf 1007735))) (node (node (lf 8486322021408760414342) (lf 113262784528460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 131953073193006) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 860285396368900132) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 1098993765584617484) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 945837291111579668) (lf 1138821)) (node (lf 57728186064937) (lf 1008923977362178134) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053962173398212802) (lf 1008908577555300404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803241) (lf 1099000915631702052) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033271307) (lf 3260771) (lf 936839987327270950) (lf 5033271307)) (node (lf 1071961176664227982) (lf 123155772080156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 131948912148544) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237127) (lf 819747502097350696) (lf 1044956066809086000) (lf 1237127)) (node (lf 135801968418983) (lf 1116985074618204200) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817037) (lf 9150593983432754987092) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712114361) (lf 1004423676739420234) (lf 16712114361) (lf 16712114361))) (node (node (lf 1564815) (lf 138549404860468) (lf 1564815) (lf 1564815)) (node (lf 139100906021021) (lf 927836086473326636) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 122609505796108) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 93461709930508) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 9002893894868871446548) (lf 1409359877)) (node (lf 1044936279962468488) (lf 7822176177757792567324) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 15033172020) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 945860936248999974) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171595) (lf 3309941) (lf 8560226090190170095654) (lf 1171595)) (node (lf 32439284424723) (lf 8265123215508996046876) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832804037) (lf 16643981388) (lf 14832804037) (lf 14832804037)) (node (lf 66528305913909) (lf 891817741928415288) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 1134999476013858856) (lf 8560199078488010473528) (lf 1269787)) (node (lf 66524279119913) (lf 1116985074618302504) (lf 66524279119913) (lf 66524279119913)) (node (lf 51132995575837) (lf 1004384089891045384) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315707) (lf 765686706262343688) (lf 16846315707) (lf 16846315707))) (node (node (lf 88253503491431971867082756) (lf 981886984287633466) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010417) (lf 981879282807177260) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 122605479002132) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 882806686598234124) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3342667) (lf 7674611236765148987428) (lf 1105927)) (node (lf 8633913991695749628042) (lf 783712102170083356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434573) (lf 954863182198341686) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 1004410480452206634) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3383707) (lf 8560226092389193351210) (lf 5570256915)) (node (lf 31339638579221) (lf 6862972514117985091624) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248573974) (lf 131956428636256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748884) (lf 1004417078730031164) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 18143888187405) (lf 954870334929666092) (lf 9002947960054632546364) (lf 18143888187405)) (node (lf 138001394393259) (lf 95669054717996) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135028616763703452) (lf 1004411577682149384) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980598973) (lf 6789149491433807593480) (lf 16980598973) (lf 16980598973))) (node (node (lf 88858040197222780681601030) (lf 138549404860480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 102266258800686) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 990896931314827284) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 990899676335603724) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 7305757420083579682852) (lf 13355901063)) (node (lf 12684992677) (lf 8043618171436002656284) (lf 12684992677) (lf 12684992677)) (node (lf 102158438020456222141603906) (lf 12482871354) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856913457) (lf 108864469516336) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981046450943836164) (lf 13087506460) (lf 909834881834975280) (lf 10182981046450943836164)) (node (lf 64325524299797) (lf 1008898681950601256) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278171) (lf 981902372551442508) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039929) (lf 1044942878508122180) (lf 2039929) (lf 2039929))) (node (node (lf 120956816408724) (lf 107214061273134) (lf 8560280149878373056580) (lf 120956816408724)) (node (lf 33539064504349) (lf 1135001672419278892) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095471648) (lf 122606686879756) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105591) (lf 765693303332175884) (lf 2105591) (lf 2105591))) (node (node (lf 31338833174565) (lf 123158389325900) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 1008901980485681198) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 860290893927120932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 6567779561946705330196) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 9002812830075578630164) (lf 1138823)) (node (lf 92919941079177) (lf 1135026965952036954) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 5100798004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425576) (lf 122606686961702) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 3211625) (lf 6936804525309719674918) (lf 11476885643)) (node (lf 35737416622121) (lf 927827290380402716) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045589) (lf 1080980466318344256) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 945860937054306354) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 107213658521640) (lf 9002857882564526833714) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 116559507521576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 122604673818632) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 1099000918584492112) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6509830173) (lf 927848737836482614) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198940) (lf 1080958476085624876) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 122610311200780) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 936842186350477324) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 9002956945263654748180) (lf 2483134469)) (node (lf 32438747488267) (lf 774704901304713244) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929432590) (lf 116553870311476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175161517) (lf 1044940128051331110) (lf 16175161517) (lf 16175161517))) (node (node (lf 11745222795) (lf 3449251) (lf 936842186350526506) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 6715389554328785485864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14295802005) (lf 131955220676686) (lf 14295802005) (lf 14295802005)) (node (lf 112434528969722038816768052) (lf 1004418177973239864) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537361555) (lf 819749701120606252) (lf 8560226100085774745656) (lf 10537361555)) (node (lf 16711622839) (lf 7896161319033439420456) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1004393985495842824) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 6936642379230459625480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88255274414894044026257412) (lf 1135014320964337722) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288176160) (lf 9150539918246993887276) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6778560549) (lf 1004403881905946644) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 1044936275599491084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 990882084149395492) (lf 4764803079)) (node (lf 26941055131661) (lf 85766202359836) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271052884099148) (lf 116560447045686) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7449731119) (lf 1004413778987139114) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3539327) (lf 882806686598234160) (lf 12013707411)) (node (lf 64325524299827) (lf 7600842277067709333544) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761493) (lf 138554572243056) (lf 1761493) (lf 1761493)) (node (lf 8121147479) (lf 1044957721713770556) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 1008900885470511148) (lf 9003002003250161090620) (lf 51131384569877)) (node (lf 138001260109979) (lf 8855220876281263800364) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 1004418174752014344) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 828737101985349640) (lf 16980549853) (lf 16980549853))) (node (node (lf 100617059377319) (lf 13826023502) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910645915652) (lf 954858784151830574) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 1098983322371915796) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 945866977925742604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 145136138895364) (lf 3539291) (lf 9002857874867945439268) (lf 145136138895364)) (node (lf 61026184060971) (lf 10469507100) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605361377491) (lf 9298167921729048674362) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323012656) (lf 122610311200816) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10182981059645553156100) (lf 963877533110681628) (lf 1044942872669356080) (lf 10182981059645553156100)) (node (lf 1499191) (lf 819747496258879528) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1117012562409111628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515496) (lf 909835989198389318) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 270363) (lf 1008913530592428078) (lf 9003002008747719229510) (lf 270363)) (node (lf 35738221977645) (lf 7600878308063751618604) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821457) (lf 105015306240012) (lf 17248821457) (lf 17248821457)) (node (lf 2056439) (lf 90163174998028) (lf 2056439) (lf 2056439))) (node (node (lf 26940786663433) (lf 963883583041880142) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 8855392014166615818286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 891817740586237988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195179) (lf 9002749779680795328532) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3440943) (lf 9002758786880050085908) (lf 548869)) (node (lf 31339370061861) (lf 963886881576763476) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829979623499) (lf 100059853537332) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860044840) (lf 945860936114782244) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1122439) (lf 3440993) (lf 7674755351953225105444) (lf 1122439)) (node (lf 91277957943850287122137102) (lf 1008892084880932892) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 15033172032) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192074449) (lf 860288695843356722) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 1080971123422527516) (lf 945866977925742640) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 102265856147496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1117024657037197388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130805) (lf 1044943978019749958) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269911) (lf 107214866432052) (lf 8117513259410799607882) (lf 1269911)) (node (lf 68723839311901) (lf 837764092986343468) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 122608163454988) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 909817289648668684) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3440955) (lf 8560117993903508357140) (lf 1335435)) (node (lf 101716168319113) (lf 1117024662070427760) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 131948912050228) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 860290894061338662) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887652997285959254020) (lf 3457393) (lf 9002839861568947552294) (lf 9887652997285959254020)) (node (lf 62126769446957) (lf 1134992876326453276) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416787) (lf 1117024657037197376) (lf 16443416787) (lf 16443416787)) (node (lf 16846315731) (lf 1044957721042681906) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237129) (lf 954855490918711336) (lf 7674728341350577111096) (lf 1237129)) (node (lf 31339772813353) (lf 136350717116456) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555767885) (lf 107764958093380) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255135803) (lf 1044956072647655516) (lf 8255135803) (lf 8255135803))) (node (node (lf 417827) (lf 1116999922186387510) (lf 417827) (lf 417827)) (node (lf 532543) (lf 116559775957036) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 860277698713649172) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 111055640854540) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 102816082665643) (lf 774704902915325980) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 1135020364117164084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980418733) (lf 122606955397162) (lf 16980418733) (lf 16980418733))) (node (node (lf 1704078) (lf 3244411) (lf 6936804527508742930474) (lf 1704078)) (node (lf 837769598262853778) (lf 7600833269868454576168) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 131955623329876) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 1098983324787834936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111123) (lf 11544059948) (lf 7453367414664683094076) (lf 14698111123)) (node (lf 67623924949035) (lf 8265123222106065813544) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218709) (lf 1004400582565707784) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025499227619420) (lf 6125057697579801018376) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8412490009117514285188) (lf 113260637044800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 819750793317351470) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 891817739512496148) (lf 2007269) (lf 2007269)) (node (lf 3326217) (lf 945859281344233484) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 9002812838871671652388) (lf 4765048839)) (node (lf 26941055082509) (lf 981870486713958428) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 1116992771199696950) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 122607492284464) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 878297595318222876) (lf 882808885621522480) (lf 14161240211)) (node (lf 33538930286613) (lf 92363272126504) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843413) (lf 1117005965339246668) (lf 1843413) (lf 1843413)) (node (lf 16712130775) (lf 1004413780731969604) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 1135001675037114412) (lf 9002920942854914785348) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 11543150636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1098983321566609416) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 8560117987306438590472) (lf 1056891) (lf 1056891))) (node (node (lf 6715398561535624495238) (lf 16107724912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 113261375242286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1004396186398179364) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 990906273405468684) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3162419) (lf 882786895388868628) (lf 286739)) (node (lf 57728185999397) (lf 1117009268907638868) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 12482723892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 1044940127917113380) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1384585) (lf 3539297) (lf 6936741474914936373286) (lf 1384585)) (node (lf 855780147877691534) (lf 113260167282716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 116553870311488) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731804368) (lf 882810542271004722) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5838659603) (lf 783718705078321192) (lf 1098992666072973360) (lf 5838659603)) (node (lf 135802102669491) (lf 92364077531176) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 9150548947436481200212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018101) (lf 1004417079669555274) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237135) (lf 116561319460916) (lf 9003056058540317540434) (lf 1237135)) (node (lf 95509714830349899516968988) (lf 9297996777246626889772) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 106994141370981130044981282) (lf 122608834625548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 765703198936973324) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7748515297854340235284) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 756690503600504860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132727140365) (lf 14227767348) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056427) (lf 1004411579695415334) (lf 2056427) (lf 2056427))) (node (node (lf 9887797121271134789636) (lf 3178869) (lf 9002857875967457067046) (lf 9887797121271134789636)) (node (lf 11216124835161333678120) (lf 8265096193911231774748) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134704470319301) (lf 14630469708) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1004406083345154104) (lf 2007157) (lf 2007157))) (node (node (lf 1515669) (lf 1080956280485314600) (lf 9002893914660080746552) (lf 1515669)) (node (lf 66524279136297) (lf 981877083783921704) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555702301) (lf 105012487356424) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 1099005867393450088) (lf 16980599003) (lf 16980599003))) (node (node (lf 1466531) (lf 13087752250) (lf 1466531) (lf 1466531)) (node (lf 1564859) (lf 136350985551916) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 860280997248581652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 127550328537100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 765702099828031524) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 9297933718055750565916) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 1135030259721961524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573144236) (lf 1004403883382341674) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 3422724115) (lf 3441021) (lf 7453331375972059414570) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 9150359772062875484200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 123159932829786) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863572) (lf 891817742196850748) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8043618171440365453450) (lf 927836092177694764) (lf 8117477222917199183932) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 6715398563727063498796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197329564) (lf 882810539452432392) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020102025498824769596) (lf 7674584199774221926408) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 30239724216359) (lf 131952334995520) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 954858784151732270) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1004417076045676564) (lf 16443547813) (lf 16443547813)) (node (lf 3260685) (lf 909834881834975244) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 103915460059301) (lf 837755296893321244) (lf 103915460059301) (lf 103915460059301)) (node (lf 63227757764691) (lf 927843783054721082) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 122608163455024) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801122323) (lf 837759151358033948) (lf 990895278289027120) (lf 46732801122323)) (node (lf 64325255864341) (lf 954855485616848936) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1080980466318344268) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 1004418178778546244) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730843) (lf 107214061174830) (lf 8117513256112264724548) (lf 121508719730843)) (node (lf 35738222026781) (lf 963864884029063212) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 105014366601228) (lf 70925010313249) (lf 70925010313249)) (node (lf 1007727) (lf 8560226073697495678984) (lf 1007727) (lf 1007727))) (node (node (lf 8486322024707295297670) (lf 116561319460940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990151) (lf 136351119769646) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1004400584444756004) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 1044956066809085964) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 990873288056373268) (lf 1204357)) (node (lf 57727649128457) (lf 1080981571400237142) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982089117834) (lf 1080966172666970164) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465828) (lf 860280998456541222) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033517067) (lf 3309923) (lf 1044926379994775590) (lf 5033517067)) (node (lf 26941189365801) (lf 131951865233436) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158293) (lf 136347495530560) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332435) (lf 909832140035276850) (lf 8255332435) (lf 8255332435))) (node (node (lf 1499287) (lf 878301994170105896) (lf 1098999263142838320) (lf 1499287)) (node (lf 135801968320663) (lf 1134999473396121640) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 9150666041026793046100) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018089) (lf 1044957722653294666) (lf 17249018089) (lf 17249018089))) (node (node (lf 1826959) (lf 138551552344116) (lf 1826959) (lf 1826959)) (node (lf 139100905906333) (lf 954857684640202796) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876163) (lf 115461539381260) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 828755793682972684) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 8560226080294565445652) (lf 2483101701)) (node (lf 1044936279962452104) (lf 8264898035527627112476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028331806791) (lf 16107044916) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250187) (lf 1004418176765280294) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171591) (lf 3252619) (lf 9002956955159259398182) (lf 1171591)) (node (lf 63225878470707) (lf 9298140883638609985564) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482325) (lf 16912449612) (lf 16443482325) (lf 16443482325)) (node (lf 68727329169461) (lf 1004411580903374904) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 878297596391964716) (lf 9002920936257845018680) (lf 3959660571)) (node (lf 66524816023593) (lf 1134999473396219944) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 860277697908342792) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 846751500762972168) (lf 16846250203) (lf 16846250203))) (node (node (lf 88255274414894044227608610) (lf 1008908582051905594) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862534705) (lf 1008900880974053420) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258149) (lf 860285395295158292) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 909828284765110284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 828752495148138532) (lf 1006706695)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 1116992771199598646) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 891817740988891178) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3408255) (lf 828760191729549360) (lf 5570453523)) (node (lf 64325255864371) (lf 783718698434543656) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134471) (lf 136354475212896) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 1004418178241675324) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521677) (lf 963864889196724268) (lf 8117513251714218213436) (lf 51129505521677)) (node (lf 138001394393243) (lf 783720898263105580) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232471708) (lf 909832137216704520) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050869) (lf 7674593206973476683784) (lf 17249050869) (lf 17249050869))) (node (node (lf 88859811120685952419553314) (lf 622627) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412128261) (lf 9150422825756193669166) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 1004423673115541524) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 1044942872669356044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 7453331372673524531236) (lf 13356032135)) (node (lf 103365704237220) (lf 8264979100320919928860) (lf 103365704237220) (lf 103365704237220)) (node (lf 102158438002440724053245970) (lf 136351925076026) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084153393) (lf 122608834625584) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10182981059645553156114) (lf 107212853313564) (lf 936856480001851440) (lf 10182981059645553156114)) (node (lf 64324987297813) (lf 1134999473396023336) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626206978123) (lf 1008923970718318668) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393833) (lf 1044957722250641476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282651873428) (lf 927848737299611694) (lf 9003002007648207601732) (lf 990895282651873428)) (node (lf 68723570860085) (lf 819749694476828716) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450596896) (lf 105014769303564) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105583) (lf 81367081844748) (lf 2105583) (lf 2105583))) (node (node (lf 22542605918217) (lf 131954482479180) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442498) (lf 1080959575597350958) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454243881) (lf 1004406082002976804) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211559) (lf 6789140490831622602772) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 6936804515414115024916) (lf 1204359)) (node (lf 128104447402149) (lf 1080987066810892384) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 113254932676660) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465768) (lf 860285396503117862) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624369291) (lf 3309929) (lf 7231952430489609371686) (lf 13624369291)) (node (lf 62125695688745) (lf 954848888547278876) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 1117009263874179136) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1004418177570586674) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 11275624488) (lf 7231970454783723536440) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 117659019165736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 122605479125012) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 1004423677276291154) (lf 2056315) (lf 2056315))) (node (node (lf 6510092321) (lf 954870335600754742) (lf 6510092321) (lf 6510092321)) (node (lf 1135011022429847708) (lf 1116987273641459756) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892547) (lf 127556167467020) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 1044928579017981964) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 8560280123490093989908) (lf 4630618117)) (node (lf 58827026554891) (lf 6715389547731715719196) (lf 58827026554891) (lf 58827026554891)) (node (lf 100949364644899552838074382) (lf 119852807847988) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980467885) (lf 1044957720237375526) (lf 16980467885) (lf 16980467885))) (node (node (lf 11745222791) (lf 3506553) (lf 990885382684278826) (lf 11745222791)) (node (lf 102816619585683) (lf 6862963506918730334248) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443416725) (lf 136353267253326) (lf 16443416725) (lf 16443416725)) (node (lf 112434676543674628493180980) (lf 990896933730746424) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537361547) (lf 878301994438541356) (lf 9002947957855609290808) (lf 10537361547)) (node (lf 16711622825) (lf 8265096200508301541416) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 860280996443275272) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 7231790284410349322248) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552453) (lf 1335360) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268019740704) (lf 8265123224305089069100) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908965) (lf 860290892853379092) (lf 1908965) (lf 1908965)) (node (lf 3178761) (lf 882808885621522444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 1044925280483147812) (lf 2617368583)) (node (lf 33538124898341) (lf 10469408796) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271053890756684) (lf 136351656640566) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16175194347) (lf 1004418177033715754) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 117660831105059) (lf 936849882931986480) (lf 14161191059)) (node (lf 29140480991253) (lf 7822203205952626606120) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950551) (lf 138555109113976) (lf 16711950551) (lf 16711950551)) (node (lf 8121147447) (lf 1099000917242314812) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569869) (lf 1008913530458210348) (lf 7674755369545411149892) (lf 51131384569869)) (node (lf 7010609527555859234970) (lf 9150368781461153497132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 990896930509520904) (lf 778327) (lf 778327)) (node (lf 16980549821) (lf 846751500763267080) (lf 16980549821) (lf 16980549821))) (node (node (lf 127005338443943) (lf 14228676692) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943859833552900) (lf 1080959575597252654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1099000914557960212) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 990902974870536204) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972292462395396) (lf 3277149) (lf 7453367401470543560740) (lf 1188972292462395396)) (node (lf 26941189316623) (lf 85767007764508) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605092909203) (lf 622656) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991730552880) (lf 127556167467056) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537312403) (lf 981891931620196380) (lf 1098986069003108400) (lf 10537312403)) (node (lf 31339772796967) (lf 7822239234749645635624) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1135026961187029068) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 1004413780866187334) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 270359) (lf 1080971124630487086) (lf 7748569370736682729546) (lf 270359)) (node (lf 35738221977629) (lf 7896026213243641315372) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942032) (lf 122607492284428) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056431) (lf 828752495148040204) (lf 2056431) (lf 2056431))) (node (node (lf 57727649128487) (lf 981897981551394894) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466157489704943750) (lf 9150566940944269787182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1004411579561197604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 6936723450620822208532) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p29010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf341fc4419879e106220dc3cf0835121e1e884868a1f1594287450b8aca142a284c5650a1114362b2850c8aff158c2bf5271879a49da92ac33d24e1492e1e8924aa46706b491945ad8b5a495294bc5cf240d489e0d49226a3cb06bc8f251cd8762473294ac04f098d4a4e332868ea523032403781ea8527079c0f685e905254a3e02183dca51b03ec945d21907b94a2606890b6a50f207c438c88d10e1207645e881ca50b01bc0cc5283828205ca940c1e703d2004c2c881c8a4ff1af41ee88451169401e06790b6a0034004803527d8fb222d293dc5ed0bca1c7293cc63b0c8216ba93bc0770bde0ffa93ac0bf017a00ba1eec3c307b949ce2cf802303d549c61d886e9022e0c72937c55b0f4615ca858d01721de05647d6500386de49ba800d0012006127c8585001892e124c800526f8a564012936c3b3017246ea935c1a9009249342c881c682c7066c1b7813702c545be24b916ea2e3127c24b9170a4d3052c05a819890db1e6c2af926308da21d443b88d5119a220c436857302fe134a933c5bf0c3949963cd852b1e72067444781630fc320ec3f05005833e4012931c13b0e4e11b427d52618e620d822bbc55b0aed0f9e02583e6a4bf159c2b184eca4bb179430e525b8cc2197c2d74f438762045c18c4f3d910e22ee45e88ba9e73156c0ce852b0ae53cc679e8f3902ba057c7984f399e86056479c46198bca186279ecf3d1e6e056c7b45259a08245dc24a918ca16f0f0c02180f924320f72859c13f02e5401e80390b7092a42ca92bcddf1e4a125477d51e9a056456424a914aa22743fc80c8495222542ae3d391e9249216ba802c55b0f4615cc8f983bc9f2740147c98159215549562cf802303d90d8e1d78362a4a7061c09947ff905a1ffa928c19302650fa602883e8a49f4924926c06b03d9492e2b28567090149262f685e90f1d491e12383608577069c15d448587a2037c24252458e620d8a8f4c7a723d1490e1e88484a483176402e8605247f020491ec89f0f8b22043e2523b822e0c7a91cc3cd0bc60fea91bc1ab0bca07a21b2c3af06c948d61d7873106c948ce31c80a104a548c63c886b30e910a561d98294839706a42e781caa45f16d43024241834a024c120466b8cd6199c2d743d987860f62122c1a501260912916c5b507b948ae217842d0846458a914c3af0d3a1a841b3484591022112913c5d100a20722912c5cf0d99488e8de80f88fb322043ec52218b8e1d7c366521f8ec2487625b86cea4370f0c218815b2396478c90cc8470fb720b43ed52178b36167439e52158b26165439e4c578bde315a909c0f102c548462df85e50e55483e05c80c6a41b1e5c1dd520b8e561e943c74719879a15a42b383fe8e171c2c38c878ea413025c121480f9186203a903c1a9009a0722902c5af0d861922901c0e909110c261d58308a4031f0441f51ff8b8a071a8f7c3a723dd47f601c83daa3f700bc8cf82c3063947e6417880391aa200a3eec8cd0fb9229645288568e571cb439585ae838f06a40e341eb835607aa62bc1ab18ad47de09c84fc889715a4060844aa3eb156c0cf91ef0aea47ce41b888b911a222a8f8c3ab065647be0cf83bea3db1c9c09d8348a3d70ebc39c91e98cbe1e3a1f2c04f07c9479e3648764a3cb1aac07482caa3c70b8c24f80cf01f547862db81baa3bf06e48eec07f23b71fac3e0c8c50f81476602e8080a3af1cc43c751d5842206e28e9c7630c9d474610582590371473e2cb859107f5473637881210639213642688c31079048e0918198a39716e4021849f07bd472634486830f1d471e354873b0599471624b80d101f5470e2dd82f7037947060ce81850ae61f8c46a8882a37f03ec8dec7ef0faf228c3eb51bb8cca0a528dcc5c5038946de30b91b58e121c5c3c740db879e18e4050841881b3036c06c8198a36706a410d81c2a36306a42e581ca889719b422551af87660a4a8d6c5690cda113a899c1af226546ae2b4844a9097220442548a591aa2292424c8c310991ec63d88848800b001400085db03b1131e1e584c68ff7230c3fd4869823206623dbc7b710d1001e0038001113b17641f947b58f6a2272409c7b7102546a61e584bd07c520461e585d107c91fde3fb88c51021214e46287f6898f173426383e6851f0ecc14747bb8f76214a8d3c7f7118a1ff28d2c3cb07cd1fd646187f4a3470f2c1f251a18352072a329c0df0952042a327c6530b26193a8cfc11f023600ba8cec565017602dc017847b0a16142431b8418822b0454089802ea3371cbc0a1850aa32f16fc3474c5780ee07b21dec3a707791ef644487bd114e19f236ac0dd05950226044808d005d1b3e36a85950d9d2c0e62b8333064a0cc45814c57a32e315c1938b14a32f0ca419a8af8a267037435082caa257465c89584272265465e21484312249446e0a0813f223506e60d081b8a0cb06ac2ce82c103dd418e8319065232d3ec67d88f8105c23f2a832d06520fa0b4c88e5063a0c60ba416882e520cd464e4f9846d13e1419616b82ed20c927168c989c4a333416417090d8a32f418c8cb511b81ba00bc2d482cca0c7446c16e82f320c5446e83882d92235465e834911905c2448a8cac45908aa32ea8c9c975054227da7b9c06f00e6066279dd1931e7600cc01b8f729e77464c79d803d1e61464e01a803b00823cca8c8c19f0775) (q (ReplayFast.packedGroup 6 0x4cd60c4850ca6670774148828f0f0a063c18f52a381824a8a998c0ab265f1f4c423532d8f6a20fa986c3af26194cae9239276a6530624064532780960f8a959c19f25653dbe05a80c69eaf01248d84f4f9ede3d3c0fc8f56a64b21dc4425323a5e60f72968c7a925a14c86045802f027a03fc0b9531f8232136298ec24724694c6e09e813f005d4c663cf87bd07e9216643b8858a62f050491a53158e460dc43a553139f5a3e942128fa6a45b48b41de531188064c3e32e843aa61b1cd41b186a58d4a1e3a985c65d05094c2602691a0a60f1ed43f552df82824b7a884d109086210a487a5109a1f6109c8844165826e0dbc0b25305809a04ca96fc24725be1dfc1b253038c66093a97ec66501721a3c97e80c89f3b099c7ce5301833e1e8c2bb48698ace21a2418c8b3106148b6390922ca5ff040c07f802ea5fb08948dd52fb912e21bc26a52f9811e032a97bc0b925c94bd60dd92f38fe6211a978c08f25ca4bbe0c78132a5db1c9c20184fca33f467c18f52eb816610f2974c73b0a1d4b9e32185aea5cb023c06252e3822e0c72970cf891f3a09647d442c58e6a05141628366a5bb196415092dca5bf091c8d752dda58a4b6e456867c84db10bc13652d980d607aa96bd24f07e948b69168830a5ab17940f552d38b920f82968c5490afd4a7e33180bb0d1e465c94f844ca59f172c0e252cd82861432965c5ef07f94b2639084fc8ed704140ba4681829a1cec286467b8d021dac33d52c7833a0fd2962c19b257d4b0e95c92c1906e222c2bb52bf8f420ef295ec0bb018d4aee05c91aea5731e8c1de52b78092072295ac0b925494ace3d183bd256347cc1fa52af914e19fa456c83911594ab63d7883ca41b012490652ab8e461d2a954c1390e4211b427d48ab911622aa953c0b9048e4a9633291aea54719b48d752a18cba0a1a94fc5e30c394a7609880caa537170c1f05081884e4202934c88710de134a931c8b3118d493e3a592479166221291dc20520bd48b6459874aa43720dc445926ea42321143f247ff8ffe1f9a906c5c50391482600887e4a40b061444c51fd8cc611328fdc5b924fd22f639088bca3ef01240e151f58926403a8f8c6650521479e4118348a3c703a435582cca15706ac855519d816a46728f0c3b123f547462e39204a383156c8e0429383560a4a436c6dd10d9470e1d8923aa32306ac92745738f3615ca88dc3a723e923760d7911a91b7159493448d98aba498a46bc039245923561d9924691a706ac90848cd874e4832465c3c323f92316021921a918718ac90448bd8aba47da44ec3c5113922de02091c2915306848f0488d8f4647c2440c04323c521ee3d291e68aeb16dc8e842b9834e0ae20dac1a103690efe1d383be850b0eb41424243834a090a209c3c708250fd62ad857487e30f141f843ab878a0fd2185c3ab0615076e0d181da83af068c0eb41d9834607620eac1a303a90a1e1d68286881f0f1c207430787560c1a144c3ad051106ee0d081ba836f06840db41bd834206f215ec1a7057920ee1d3919087770e9c1dd43b9874e0ee21edc3c307b50f7e1e183de88ef0f2423b43f3878a0fca23ac3c908e913f62ae84fc8877158421d47e390761f8a41cc83b107120a641d8828904320ec4104185911a0612435c88d10d51f7e44687de90bb223442e482d911a21ea406c82d10191fce41687f28fa720b43e947c7905a1f1a008c88100211f4644087d0914f22a4453485b9152216a40bc8bd102d21be45e886e916723344654877919a21da412c8cd104920064668800912b235444a47b991aa1ee243ac8d510e9215e46a885690472354411481991aa2062451c8a3116521fe451887e9057228c4154729916e1ca2431c8b710c5213e45b884e901722dc40547cd916e1f32430c8c510c1224646188908f5f230c3d74865918621923b8c8dd0ee1231e46b87709133236c3b8489791b21dc244ac8d30ee11ca646387288b1f22542c748939126163a448c8910b1d1f9e44c858e8fcb225c2c741858fca06123f1c7e703091ee63f1818480231ee400847b38f6600423d7c7af00214a6602784c323490d261d4834886970ea41a544fb8aba13ea268c55f09a1134e2af84d289ab157c26a443f8ac210fa21ec561087910361e3840c88230f1c2084479879211e293bc55b0ae515c62ad8570a4df067c937526b843a49aa930c3af24c10f9e1e583e6a49b06ac92643e987960fa2922c3af248947be3d191eea4071aac90151cb8786472a8e7c06d239d471e0d791c6a3db0ea48f651b9835246e21f2c3cb07c946ee1d991baa33715148cd51b3809a46ca8d4c04f23510a461d98290839306a40e441c38352070a0e2c1a90389113e2b4844e849b06b41264251835a0942127c1ad049d141e2b2850687c70f2c1f143e187960f8220ec3cf0839105e1e78416882b0f3c20a46d5835e1b52224c5690891111e2b48446889b15a4226431b87620c6a18fc3b1063d0c861d8832089030f442404367875e0d9a1b0c3af06c10d7e1d7835e83db06ac0f641e9835607a20f7c1ab03dd094e0d68252858f06bc16342cb835e0b2a244c3d10911120e1e8848283cf06ac0f343fd879a0ff226cc56709b10c661d88318863b0ec418e42cf835e0b3a164c1af05910b360d782cc84ab06b412a43ff879a0ffa1fdc3cd07f50fde1e683f687f3) (ReplayFast.packedGroup 6 0xec69d8e2b1b56089c9a18e231c3e0b5c2638e4094b7296c12280310362378426a85cb234235cc13a80331c4e34ec1da82271c45296e1d783b1181a296c71e93431c3d38f61228031036237842e591a104e209d49be4245848a296a71cc1910265296e0d88de1075e296c71c8275073538e652d8d731b560ebc0c58e2702e6056453683af076238e252dcdab036237841d783b11c66389c52d8e3985ea0b6c7208e1f1c6b1a841644a5b836237846b98dab1c66389c0ac818b02e6296c52e4e33875e062c13a8e178ec64e7a52dcdab075e062c1d98e271c2e05cc5288a5b06da28f43228e1b054229aa70bc1591ae530661b78c18848b06c46f0804d2362091472083b1075e4d0c70f81b11bc213540ca8e331c2e09d47138e1b05ba0d1460683b51c46089c0624e33836209c46f04c11812602b2122c2450362378402685cf2342095c1388e171ae6024c6088e35252a38e471584c50eba10b47198e3d02a2029a71ec5790aad30460d88de1009a173c8d08d7304e2385c049824504ae02aa122c1b11bc201342e791a104ae0ec41d793431c3e062c3e487cb0ff61ed49ba8e2704e2385c6b98345048a160c2c386231c7a304471c817902be29ca608c3af0eba31ec608838118d938f60d88de10b9e35cc26a81f11c6a38e4262875d0d9e192437a86710c2a180471e53758362378402685cf26df09d48d052878f9a1fb271ac431252a38aa0d8d36f1c3e06c416f8dab05a64dd20d8c4d5271e06c41168d3b006e38d471585c3025e36ac94393a50fe21f6407c848b07c14e960d8938f0e3638d471584d5045a34ec01b8e1b03e206ec0da85bb04ca390471384bb0ebe1b3a71ad38f09aa06c41168d3b006e07c42de81bb0fe21f6438d812f1b564a1c07c84950916127c71a8e410d3e17062e086d083634e3c26a81f11c7a06c4715804511521fc43e284d503e204c40428d3aa7471d7436753a18d3e1d74369539f82ea0e62536ca5d14b60dc453641b189aa06c4119939d80964e6e2e491a2a73303e48de88a8a72f17341f3539580824daa9c7c4d503224e3c9c9c08f02654e462ec922ea71f13540d8938d825a08ba242c4d709094e2e082839ca7132f341508c36a6f3173425d83e6898f011c263536f89aa07c41d783b105920b1c8f293430d42033471a8dab1c82125c17b80410b764dae91181ba978f228c3f744d5a6d637849bc83b109aa301c57183b3178d4dae26a83b107664dbc9b5537d9c4e0d1470b536ba706387c9138e2b09aa39049be8dab250e010c24f936b0d2a0aec40a87d901f14e0e1d783b105920b1c9c0c595002e07229b5d36b05c6387a9bece41075e0ec49a1804d26fa387c0e482d70b8a388c9b9d37b06814dbe9b98c0715c62f1e9b78bc6a6ff012c8d153778ebe0e6a943c3af0762033406782c71c3d13569c18323270237849bf86f526ee04bc38d813109c636ac71e8d3b008216dc108924115e21b8408892b9250e13529c3caef065630829c2c5c307cd4e0e71193811bc24e0c1038e1aa7074ddc574526989361254934926ea7034dfc0c89381252e173c0e480490e2a04ca9c0d2271c564dfc9bb8e4126fa36ac24f84e9185d4dfe9bb83b118720d04711832d065e2b9a9bece41076201340e485c51c7a4dec61c83410df6388a9bdc77b0f1204bc38e5379a6d6387c1d89378a6ef4dac70f83b126ee37849bcc2d305c2388c9b88e40a6ef4dac70f93731c820b8c16b8dab26eb04bc7115373a6d6387c1d892971b560b5471193718e2a0d029b7c29d1c354db602485cf03914dae1d783b105920b1c9a185950d42005c6d581c91c820bdc6f0536987620ecc9b3c06b03cd47f623291fca6cb0e04466536387521c8c44a5361a5e606e223fc59d07f611fa148c1ad03560a4223fc47f09b14d7e23684030a36461a352c6a90d49408e811913f05ee41b29aec04103694d6e3d684670afd4c3e059930ea6b300dc10685bb05da4d5e04091db03754d5602d8039010248041ec52478f2a491a09fc0b5016e00ba09ec13f027a4d4e0458087005d4cee1c99234a6171bbc19052fd8a2a100c2299180a5731b84088830a904f20744134d1b841a417a686cd0d1a3641bc10490e29a37085c10890569a1b3d747b3820b1e95342e22b8a9699cf145c2988a4a997f048426c40e78dba1bfa071c0e701c6066255bc52d0a5e145455b4ca3875e05040cc4c7782820d92600c66d018211325fcc2611bd12ee682c8fa304c242ea402c111267509b61368d0c900318cc128426d88a24af43d3845125fa346c968863b26a24c5c63b8bb917f2328c5e18c011a160db414c823b016642ec9858763100a42fc400826c97f3114c65f4bb99a06339c5fc8c971772067c32e80b304760db414c92b9050b47e4142535184a202640635317872a4c5a9a7c19f2571346e3228d0d88a24b4406380bb1a0f341c68d91951a05341e9a78d0708a634329a7c45919694d360a092448c431a84368461f8c3e1644310531d82824c72083c1110dc2061440f830882030404083802ea697171c366534980b6076a9a3c10502ed4cfe336933e8e971c843a5534590b622228f6c2b323d94d0e06e82c6a48f49dc9238748a5af1e5496b534187a20f3c284533f81820a5299ec6a124414cee3708308a6731adc078904090bf1f8c42f5337828e066227dc13909f5))) (q (q (ReplayFast.packedGroup 6 0x16743f787eb10561ed4300873f0ebe1d74765838f1de118062e386009a8b06dc02086af05ae39041e18d451aae3c1c6df8079042206ec3f8884507b6235c72d848b0936395c7818ea11d0d36fe02085c71c820ec41d98d5323ba4da40358e9d03e239d40f78eb50376166c2ce87ef0fd620ac3da8dbf0c03192436686710dea18026dfc73f0ebe1d747678f03071f05741da8265071d355e3578d45076236fc75f8d5703e2083c9b493711a913afe02085c707620ecc6b1936900d607c40f781bb0b3a1fc442283dd0916126c369875d1e4d36fe067805d1d7e36fc76190b709363c9c750c7150eba48726dfc0411db506de16b81b7008a36fc750805d1d7e37640978ec31db708349ab4ebf80ba0114756c21126ad3a8603c86af1a8a01141e182d71c823c1c6e3821103761fc442283db11ae122c72d8e57025e3a1e2e38e4107620ecc6078ecf0ebe1b4c11b859d03d1303e1d78345181d396e6e58d8d084e3bf26dfc1b70b8e39047438e5b1b8e354c74e8dbf1cea3ad43af875d1d9e3c0c1da8c1d08623632743c5c71bb2358c74e8dbf1cfe3b0c3af875d1db63c9c1da8c1d0862367a72dc1b71aae07c410793691a9236be0978d329aaf477402283c30b8e06843c1818b07620ecc0dd87e90fe21fac3d888450f6a0f741ed939109161bd436786d10eba167434885a30d3e07bc448850b00aa007403583f3083610146ab41b79c823b8477a8dc31b5e1cfc3af875d1d963bc47248d4f26d23a740f88e711d6209941da81b70fde20ac1c7815f1b1139261088e0b806e01749ab4daf9dea390477085c71b7e353c01b8dae9b7f0ec41d9806b03de167425f86d29b5f17642e3821103761fac3da86030c0a19c437a86490967168c36642d79c820ebc9be82d71dc237e474793a5078a068416c82df05a63be47658e491b863ac42e3875f1d3a3ab41cd8d4f0966095c139803700ba3bb46c48e5b1ca50b5e9be8e411b5e37f46f682d71be23a7469b803900ba3a1c70982e305ba369c6fa937303e236fc3b18e0b09323a2e44e83dc9b7f0ebc1ce839b02a205c412b82731c1635bc6f28499086236fc1ee4e879c8236bc6fe937d1bda0b5c6f88e9d1a6e017401c81a707860ebc0978da7019e0b6c6fa875f073a0e6c0a8825704e637946b780931c9b1ebc3e480a685af0ebc16b82d505a2384c6d38df50ebe0e741cd815102e2095c1398e0b1ade3794218803f07b636fe9978c109b5f0ebc0228e871a8a0b6416f82d31c923a2c7508dbf0736095c13981b90fe21f441d7839b04ae0e740a88daf02e204bc75f8e4d1b0210c46084daf9ad636bc9aec093014d3ab61d883b30da61b3c2ce833f03d13a863af8dbf9d5a04bc6df4e9d84424da2745cddd025e3b1a724c3b1076607c40f493690b2216747248f2d0422359a724c3af1c923b6c6ec875f27161b4a724c20b042235026a2d37d1c823aa49ae8ea51c9207c410893691a89392672480451d3a06e2724c3af04ae131c724825f26ee3a2a74ec5c70fe21fac42287b507ba4e4424586f50da21b3c34f875d1d3a12347504e87808a4df472086af05c20bdc1768e871d263a946db937303e239949d387f10fd621143da83dd0d6a4e429d3c1b90aea095c2638e48a6e70ec49b953a59bf24e7e1708e8ea7331fac3da9390a71f4c8c0dd4e979d2e06ea9bec3af07620ecc16482c70b3a007c0f7535d875e0ec49ae5375875e0ec477c8e351d1d4d767498e351e154c0e08583970da54a6604980aaa3bf010416751dd9c820ec41d985d30bb207bc0358d52a36322741ed4e978072380602e91dc9b970ebc1d98d5f8c72028412a489d908e1f1c040404b8b92012a40fc62b081d132e00b91a4876f1ebc3f481ba809722742af804b036239041d7878d032a0e940c583b107660f948d183e10026005425a91b103de05d42cd841b089e31fc63a8be518b632bc5468ca90dc2044409d87270336197405984cb1012207c44c8287076e4ae269fc4f11541227602583e109ba32b2025c1b107c2012c8d144cb8ac202cc0c242cf819e0b7c9cc404b891639041d783b10766004c00a80170062013c025805103ce07bc0f8859b0b3a174c2f28255059e22742658f071cae371c6fe8e930b6e098406782df03721fc43ec80fb02b612d478144cb875e0ecc12a84cb1bb234cc6d38daf0b6e017413091de89970ebc1d882cf0766095424584cb1a6e34fc6a28261019e0b7c0da87f10fb203ec0ad84b51abd132e1d783b1059e0ecc12a91b10836372c21480951d2e068402e83c5075e0ec41678e010f621ebc1d580d1019e132c2448e9c9d2f12d4705489d875e0ecc12a8d9f1ad636346be8d2f1ade4a6416f805d083222a421987e90f62227272dc09301ae49f40dc4e018f7e01fa6e5cdcb1dfa396c6ab8e011d2e0f140d282610126017416f80cf24fa4d7294ccd9f1ad636346be8d911a5e35bc6bb83c5034e0b7c067805d012e22a493ec0110fe146c63c1818b094a12d42854e4187620ecc2f7807703dd38f602082eb2731130e02784c307c538ae2e192989c4f110406d4e2380da0ff270fc5cd07c1386e0a8873f073d378625a83e29b5715e42a74d73875e0ec469dc0e90d560b3a52dc5c326fd135602885d12349131e1d783b32605091607c927d0d7906c61d783b109aa06c46f082451c36296c6b98033007e) (ReplayFast.packedGroup 6 0x1fa43f887f3101e1f6407d815d0fce366c15e84ab0d32365a15bc48b076e16f40228d7d1ad636147678da3019e06f434a87e90fe21fbc40787d911460af4440837b0d7d07466c480f3091635bc61882b707fa35f46b581d11b450ff62de8045009635f46b58d81019e0b7c17f81f503761fa440782bb0d32129c6cb42b79ade36242de804501e6122c6188d7d1ad6033c16f81d11b460adc8de83fc83a31a5416f80cf0b7a01140e8825709fd07460258d5b03a113fe5e581bc876f0edc6db82f71d510ff61d783b1037a06ec12b81f107361b241a042b7891603e211ec3af26ed03ce0798d8883b716ec34a81bb0576203c3f441d383a61fa40dd85850b020aec3fb81d683a71fd44078d2e83a301042dd8be3037503ce0798d6f1862012c02285bd1afa35ac16f80cf03a235dc0e98d8105fe07d40dd87e90fea203c15d85890d221a640ed8d9700aa019c6c683af0766135c1fe92430b36009412a41d383a6126c24f8d9b1b461d846b341d3986235f40e88d77019e0b7c2de80450786012c1d783b10766302c6098bcf056e073c0dd87e90fe6074a0e8c0cf05be08f40e844138f7220ba0e8c04b075e0ec41d98c0b182607445e7423d819e0b7c2de8045092a126c24f8d971b36368c34f823d1b020ae638a921e847b012c17f81f503761fa43fa880f10920aec15c858b0b12075c0ed823d00aa019c6c684d707f2120421984ef09fe104c6c84be3875e1fc43f787d9114603ec70d86be9797033c91141d1847a07421dbc2e105be37720e8c5bd008a0f0c0d181cf03a20eda52cc0d70d3211e2079cd851ade30c40c58d891afa35ac0b980450b7a0b6476781bd0fd21fc43f987d901e51f9e1a28d77019e0f0c1d883b302ba0dec1b78d9b0eba31645f182b703a7012c0d183af0766074a079c0cf0786296477e80f317960d143f38d7697970f0c02581a3075e0ecc5e481d10f5e02446fa47e78096068c1d783b3056e0dbc5e581d383a607443f387af0c46024412a40f3819e03ca77ec3af16c62d941b78a3c9d9f095c12f84c71aed3b1e3ae8ebf8b8e1b4a75dc7f10fb203ca719c5c72741367e38a86d09acf1c543674c059072230252cc3af07623014603836f14b134ce27884789a5f075c2c482ba986334cc6b78edb1b4636241e18ead1ae6012c6188d971aee124c6b38d81270607c411382291a5e367c6bc805b11ae176c13d883d1ba31fd40ec4d67875e359c6ddc2751c660e6a6b3cd6b05de30c46bb804b076636146bc827b076a2f2a699c2b11a6616f42dd93749ab707cc6bc4d339d5a35ac6998d89009601140fa82eb03761fc43ec8d731b2e034424a80f89a6736247568ecf008a35cc0258d331ba2359c17b81bb0fe21f146dd8eb51ab5359e76d8d7300963c8c6b384951dd9374669980451ae60ebc1d881311d7636ec71a8ec69b770bdc75f81ba9a6736ec6e881311a6537466b98dd11db63774249804b1ddb016c6ec41b78b7e06da76dc3af076238d2767c04b03ee07cc6a081311cd13afe24b80d124453ad602d807a9d5b0ebc1d893429d4b1bec35e4ea189e2104274ec5d91d0d3a4e03f923d0c053a2e6c482611ca53a1e33c86029ceb39d401c80331b1139d66a7803f1a5d396e2ec86029beb0ebc1d98dc6836306ec97983da809706c46fa804a9c83476490083dc9c27024c04a8e531b963b92703c2ed037537f6022938e9beb0ec41d99237044a303a6ecc0391d15371e13b863304a906de3458616809706c40db804a9b7f129c921484b90961f926d3c219007222726b1c1ef002646826abc1f10101354e2cd865098d3004c0e34c3184e2131a0dbc1b7181f065406241b7843a4da2025c04b036e303c2db85b51bf1303e77a85bd1c1d06de02581b7036120ae2cd864887af171c36585a30c910c0e338860286030cac63442d78b8e1d7436541b785ae39041d8937d036e37e47078dfd1bda20ac60786f51aa637c427584e309d2306c6048c2b185e30c461a830106560c0c1eb92692482369c0968d369aa71c54607c2d70b8e37e49be8ded075e0ec41d98d531b4e12fc36886cf0b3a168c3af81ef1bea007460782551bc9354e06790b709161254368869f1c0d20ae707937d1bda384c6a98c390df637c4097882a9aa74df46f68e1326f620ae6d78da6836f0b5c720877b0f1206dc4158f071dc23c2c1e180451aae1c7474e8d53042206ec3f8884511ae127c0978dc69aaf39049be8e9318721bec75a812f1b5e371a415c3b1076620ac6ab8f2d1b7e37640f881e726d20d0402a8d6326b23b0a6ecc04503761fc43e2884507ba127c6ec812d23b2358a6dfcd5726fa3a94022877b0f121c7474e8d6300ba36fc0f893569b7f3cb49b98dd91b5f127c8034d579aae3a746d786f51cae08446df4e57808a4e640dd4dbf876213ac27184e9025e306c6048c35186230bc69986e1022249a26d7c04507620d040f881bb0fe21f1442283dd23b2359c24f8dae9aaf1764022877b0f121c7461c8d571b7e392602e8eac9b7f359c37d8d489aaf01149b481f103761fc43f588450f6a0f7430186711aae3b1c24f812d1b75355e61c83b30df63a0c6a2d389183520ae3bd87891dea3be47248d4f1d3a3ac4300c71d071f1bec61c41b785ae39041d883b3036e01046a28ee11dea39242ec8d4f26d201ac74e81f11ce207bc75881bb0b36)) (q (ReplayFast.packedGroup 6 0x159494a922ca37b1d842a645dd80ce17741f9441388260eea797c4150b264dfa794c4832496007c2ce87189e433cf43814f178aca471435f815126ed3c26254921c9e0f01b438c4ef7825e3b7638e925e9d8b12942b285671d4f120c9258e818b2a132a708d2511bb71c5492f4da18ace15a47544d538b22354a530cc4114c2146461f40df81be3682668c5630aca4c4a06fcf031e2e159406f8cd11e5210a47088ef71bb648dc79084f1091a33aa6edcddb094e3c826edccd1097e3ca47818f1709e206343b585651bb6056c5494e11897633442e38f031e2e3ca42148567031a15948d29295002e376c0ba848302b634fc7904cd18eba231625b938a8f9f1d742b18565098a153206fcf2f01be3ca43e788c51c223a046684e11a43a3c842618ef709263c0c78b8ea71c2216ec01e8ec51d9f109c1ef4ec5807a16ec90e8f210d26158c2b2884710861fcc45181bd0d7e09ac39f8f071db93a9e90e8f210d263c0c78b80950ac6159402685cb07c63bdc213803f0b72124c1ef884710861f4c45186bf0e7e15440a8930904ae02b2740c2ed05d246f2462c4b90f9f35946ed88c50f9e4dc26b2c563031a15942a78ecf02e523167818f17084e3bdc45bc5c9096a0f823e7c5630aca05440ac85530ec63b7206fcf2f1e063c5c04a8429118a037c6b28ddb02b6127405687cf0fa61f443eb88470fe203d400788b69acb231406f8f031e2e10a4797809527423bdc2dc84992402211c3e987f3015a057c76e8f231c2206f41768cd1825e3b12462c03b007e376c9d08ef681bf095c79785670aca23149d08cd11e42037c244859526123a02668cf2f1dee12642dc9201108e1f1c41e88651e063c5c2b2869309e211e452c80cd1d4e4dbc097812d09d23b146b293a51e124764668833518654e960c985670f0e15a493883f7063e1674165536f9e063c5c7978ef709324dba9d0cf031e5e12c479084bd091e3c5c9b7c7811a5d12c6258921c918b095c6ed88c51dee17249b78e819d023842462c49d02b63c0c78b8429118a472c7538847255e1f6c79080d101e94dbe02891a0916f3c0c78b84290076056c8e5849d01fa22dc77b82f51c22172476e805126dd4bce1ef92f3056d4e662b385650ad2105c20a80250b4612229c7c36707394e2e2b185650a994e262b28569014218e420e53838ec215429bec6a1059946f68de8edca6f71d842a953778e7e154a9b8c48b097212d425184b71bb63bdc7908f2f0086472c06891a29023014440853598aca15a420b8415002a164c8d2535791761c0a997cf2302e94b2e1a6839aa55f159c2b291dca4d3159c2b2856907ee0fe42cd801d0839480621883de9d03099c74051bd9e4638420e5c04d039519fe33f83f4a347486407a42858166197414247cd832e17249bf80c48f871f343e148ab906a0efa33fc8ab0cfd20d69578834a2130fe41fb80130b22468a750c5cb240d386e6d085b51c36361c90091091ada010c91e83dd108e20fc3ed87b51d421bd492f91bd24d2369425b8d9d02ba03d2934d1bd1b0e0bd407c51bd8ace159406680d1019e36646bf86ab091144266d092cb221249a490e8d99240216d48de87c7108e22841ee8ea1091a1bd49d18d9ca6271d742a65109a59648746cc8da1240216d46d292690926442290ec5670aca4872965cda1240216d42459269221344241ee5269807204b4698523d8916127c24a8da51b3248de34f924aa45b05cc2a7521d81be120a900c1f11af6082c10b8d7123ae34c28eec3d12405475e2e592b69c37386c0f88eb51ae2082c6bd4f278ec63c1e0b885509d6b09d49674e1b9e4e16d48eb8f071e0620f4423883f1c3621943ed87c70fe61ed46ce8ea11e5a1bd475a51d79e4e16d41ed883d108e20fc43287db0f8e1fcc3da8ea10dea475c75acd6d23ba360c90e8d6d2402369475a8d7124470bdc0dd4eb58b960714113821b1a623ad46ba521d84ae09d40dc8d70a40315942b4875f2442487c36785a30d3e1a846ce848b1b3235fc52c84f1082a364a8eec6f50df636943af92210d9e1a7c350848b1b3235fc06882d501f1475e79385b507b6442642387c72379363e8848d8ea37b159c2b4812d1a6247640408d8f00b644269388d749e5b12e47674f27808a010c6b88d6d1e4709d4785c5cb26113c1e7818e1b1b3a3b3c24584b907ba010c6b64f038aca15a477ec63108293b3e2b185650ec61532754c06d07f13a862da85670ad24e446c792711aea176c3024e1b884a37d62188d929bbb1cec0a683649b7f1e5c9164db7a2124c4a6d1c1ab035208c26cdc0772595365e2ad85290d6215cc685cf3d0dfd2a3e6858a8e9b231e9c8eb4d8d86720c7a6c2d32d0c0536060718dbe9afb17942c24d77812a10a47504825904a0d22609c26b182535ae18682949acf11dc00583aa90ab18ac0498261082221543e980aa9a5f11ac2888d2e9ab71cbc2834d2f8a0e13c42148cea997f13c46754c598c6609cc3284c318c661932609c2f102b246fc0de4be38c6210625e7c2510b3607aa5e5c6390835220633887f78af211a23f3c469017603123dcc54d0286155a3d9c5d900ba0fca2c2c30d03d913fe2ed934887fb214c3d943b7861a0b2a15ec6f1197d0ade02281bc83a309240a4835e81e735bc61880f30916362402285bd03a20adc6be8d6b1b0a3b3c16f80cf037a) (ReplayFast.packedGroup 6 0xfc06f85b5084e0f6c42188a3108e1f4c04a85630aca122c25b84a31bbe374c34980d30d721cfc2a981510151034e6e2803f0b6a109c1ed883d0f6202541e381070aca1bec6de81311a6a01743d983ab195e275c69240ad8ac6159426091bd238901666e4805900ae371202cc00d1aca037c6e485b50ad2159c9388dad091601646d08eed1a6901660ff8db4801b037c2b38569095e00346eb8dcd1bbe16cc02c8dc5007e126490088470f8e02b46e492711b4236b469a805b040a0202056cddf1bae371424c85b3007e480441e8849085202540c68175015a104431486250b1a162c20683c70ace159421c810f199a12642d9803f240220f41f780d30f5d043e6ef8dd71b8a1264214856508d6132467540d3821e041c24c85b3007e480441f87b5108621fc4518d1f0ace15642b28dd307a2480c6dc80d302a61b7435c86bd245e1d1417081f11b823ad46d4415389a621cc43787e3112e055c2b7853a815b041c24c85b3007e480442188a3108e1f4c41e87b1085202541e38d1f0ace15642b284f109ee374c1e892031b72069c34a80ad0dee1be4448862508122264438815309a2134c03283f282a7158c2b385691a12146455441078ace15a42ed85d91b5a49c46e440ad8d2a1ae439f87450a4a370405682570745035654c851919ad016621485651d8a374c2788cae80af159c2b49108801f1294753400d895e003425e8e10801b103c25780df1e12003c1e185b5007e10c400680571e223c64246869307be20f402c8891034206947018bc11cb901662b385690bb6176471892711dfd015e218803f01be16d41e18f090ace15a402c8f2500ae126446b88470f8e02c48ec8f0124e24d5471b40b1842e39ea02cc431007e12346bb884d07bd015e7848a66801b103c257800f01be3c242c3800d1e223c9404a86250c52299c78484310932015c01f85b507be211c3e9843f107e1ed469685590152057c0a98ed71e46382410888af1bb21bdc37c80592409015e01f85b507be211c3e980571bb202ac1088219040a095c7048ebd236638da006c58b0b0e103c257800f086200fc06f85b50ab212341ef883d108e21943e988511a563c640968d590162296423a8479001a002c06a936f020e38c46ec80ab0422086412b8e0323663ae2267c85f087510fe218803f02ae02a2083c83d0fea10c401f820509fe07643a08da70166041a058c431007e16d424683df107a1ec42b3856901621ecc77f92711c6208149aa40b19a5610c42ac8d6b0cb613d43928431007e16d424683df1086228c42387d3107a21943d8858b0a2e1ae437b86f911322174058843f0ada133c6b340b1816222c22b6c85d030a15b421d4d6b8ac632c26b3c58b0b0e359a692c47307de1eba458c431007e146405448af8b6a08443024851895e103c007843109e21f0e2b28cae801f037c7738efb001e1bec0978eb28f77159c2b485db0bb21d0e71692711dc51d060ab87c30151003e77d8f091dde123c34980df0b6634942ac938b1d2203740078dfb03421d042c386230c5639543a188b10f6a18143dbc20b1ce51d0e3c581970d721af43a282ed1d9a3acc1a68273058e35ac1274741891e13c434985b3078e35dc42887bb11461edc3f286b908ea11e42ea85d70bb21d043a1810f25f5003e2d9848f09e21a4c1e38d250ab222bc23a8479001e043c9d08d7710a21eec45187e50d7217542eb85d90e821d0c97d53a18c562f0472a48af90ca22bc35c87451e463b329c5c48f0d264e9443288af0d721af43a282e11d9a3c8c6fd4ec18ace15a472192711e19339e7848f1e881f12bc2078f1501be3cac67384bd1de6109c2d9848b07be20fc3da938b0df604bc760538b81be2efc2d98605025a3584674c2171cf9339e01f84bd1de5103e207803f006600f47798d611c1a17441f3440f9e56487478f869301be16cc78a809519ce3bdc7798493084e159c2b2856919d233ac67083df08e61024207883c9def013c1f14e118ef21e1c77b4d2f84ce39f2673c1a1034a38347308bc18b9609c49844bbf8ace15a42ed85d910ab38ec9388f04895f12bc53a8854950b01542b3856907f1103e42483c7081e1ebc448805507de4e2a53ac197025a0312427c5630aca147c4274a67825a357242ad237031a15946eb8dcd02ea374c2788855155a12346e28a4ba72e384242acdcd1bae48dc6e984f108521e0469785630aca213e2958cf8895f037c0c6848b097e375c6e68175085202544278855095e37142da803f240220f442387d30fe602b40af8dc1274209cc13a8db11b6a15d46d448559bae06340ba84290aca374c2788a4b14ce36a442a8dc102be2a8242ac03d04e621546d84a4b8ac615945258bbf02be339c6e0875f1781299e3c0818d0aca09d41388dc106ca057c53a8a8506d6299a427c4bf1b9a4eac41e8dd7031a05d49d6875f04ae171c24583a1094e374c4278db9069a219e6d8825d1b69213e278825714b2219c4278d770b064ea48d0803100a248046e253aba7564eb66e082691b694eae12b818d02ea37349d08dd6a75336a49d3c2671b694e962788a58a7431d7c432884909160e842538dd309e235dc52c862b1b720d346d8538b8ba61c6478253778d424dc606e82cc856f16f415b536f8aca15a467153139176225a916c5630aca1d742a947c38f8601fa8e2c563031a)))) (q (q (q (ReplayFast.packedGroup 6 0x15442882110baa38f44268715006e16dc9b582f1267a03523ddc4bb0bf11d0e3a184f71d811d0e2b3856507a2480c08387430f76122c24f848324963a042fc47bb80aa21441088037059d1d0e2f98f090add17e62b385690e8517de1fc80132349175606880cf0baa22bc35581068b0b0c341a040d58ace15a445840559b4217dc76880d51bfe161402a859b0b2215942b485f30fc639dc0068267007611d43f887d10ebe10549bf8c591dfe3b8c72c8427253117de6d085f681ab368406a45f79c5e16141a68dff0fc601542ce85f30b6e00342ea82f1008209ac0ac8ebb037917562b38565019a034424488ae8b0b36842c245898ace15943498695115e480c08345858be6225c06a8dff1d821de43c385f305ee04c4300884c81ab38bc02a8591043a4ada02ac7790f0e17cc7838e2f00aa041c06a884d0b0a37fc258834d1d821c74177838e8b0b3c1c71785f30b12161444b458980aa041c06a884d1e0e1de43c385f30b123b8c43f87d68b13015408380d5109a083c2db92af115e3c1c2f9804503761fc442287e3001a043c7818efe821f125476740559e0e38bc03581930f0e0ac4098831d011e07b2007c5d30bb6176402a88511e0e003c4eb40d59e0e22d2007c5db0bb20154428800f0ba638bc2c2810f043a4adc1a685951d820bbc17a82e3109a0354083458585be0bac083858510990d3610e936c81ab1e2c0cb8e2f1da20c3416582c9003e0d348d781ee80ab17cc2ea86bd0bb2176c06a8ec100aa1eec01c800f0b0216242b18565093e0b8c1ee883d108e210c43287db0f8e228c08392af115e034407a847902a202142fc86b90e7e14942a98bbe820f159c2b4887081ab176c2ec85f7094e22bc25b8bbf0b12122c2ea812f020e034402a87bb007216041ee883d10ca11e442387c70fb61c542b180f502a202142fc80d48bef17642ed85d5025e041c38a80550f7600e42c092370d9e22bc24a83dd108e1f1c04281f1042217dc2fc810f1a2e173c32281c48bab275c2e6c0790f89015600785d90bb6015442685d51d8212ec2e689d705d60fa408749d78bb2176c2f98897801a1f8a2eac00f0be60bb417789d680ab17cc35e85d310be003c2ec85db0baa3b0425d87150b9a1b443508e9505be01522eac00f0bb2176c17b8055912e043a007c5d90bb617cc02a813110a21af42ec85db14ce3b042ea87bb0b02159c2b280351552043c37c87f10fb22b8c00788ae95c7034424b80f89553176c2ec80550baa1eec2e9885f112f225c7174a678baa1eec02a84bb1bb5225e10d92268df308440dd45d58bb2176c55485d50916175e24f84951d8248dc45745d5955217642ed85810ace15a42ea9271200e38849579289115d175655480430b0201542ec85db0baa3b0438a83dd108e1fcc41e880f0b12174c71785d7200e3a5435082cb1872007c2fc81ed0376086c08745d785fa0c3474a80cf05751756554804314ce043c2ec85db00aa175c2ea85810b12174c2b3856924fe1be42fc889707ee38ba44bc04307ba210c45186bf06462f1c2b385590ad249c410d8c45112e20748038e95060e0c345714c45843615943908af2978f159c2b48d2924e2348a533c5810b12299a554c0550be61af2533d27f07ba17e497a4a59978e06ea4ebc4b1021d22d67178585844201ac2c248b19da249c471448719d2a49c4710405580aa1f1443848af8ace15a471b92711e0121c643885f30cb521c62ed85d9109a1de43c385f30faf180476047c581da494202ac055255e17646d08f01025a041c43887c501a2176c42685810be603e43eb87d9108622d44578ec110fe0f743dd487f897621fa457c5810b123a9243fc7790f0e4e5c76e48718bb2176c2458495092e1eec9cb8ec08f8b1f14020810e8f8b176c2ec85f3096200ec3f140558bb617642e981930f0e0c7402a810710e238bc3e28041006a043c6aa8873843a4932438c5d310bd1f1602a810703261e1c18e85d90bb6174c3bc85f324a236847178e95249a07c410e810f059e122c92f871d246e4e5c78084950f7501560c98787063a176c2ec884d0b02174c2f980ed0962043c107812d10a200dc0dd87f10f8a217c717808100aa08dc0f6485f8ace15a41fb48518ace15a46aa92711a7921362b385691d6e49c471247e38ace15a46c747cf844249323a2c7f50f7d1d060fc82111a791bde2d185950ca11af6097856e821f159c2b4810e8cb700342c5858c8c4b082c1088d4285a7189416982e51d19189675782d91d1117762468425197d163670d8d8a8b174a542b7c00d1ad910162b28569080e1014622456d8b6e082c74344c38972153a258c4b1001a35b470d84c31b1514ee2ed827b05fe075a258c00d1ada14ec25884fe8a77386c94a8d8a89633c8c3c087790eca367429d85651c36362c6c38da509621d146cc84f119fd14ee6ce84ff084a46a46c544ff9e06364a27bc4a7246d13d6255923689a305c42a944ada65a48ba006cf03001901662348dce801b00342568058895f158c2b28f26895b12e43e78e1088eb00f42db8267041606e221fc7630aa510e621a85dc8823176c02d820503b1103e2db91d4881316d41ed43ef82e2158c2b284c527050f7e36f889482af18cc1294153895a4872087c5db0bb2034e6f192711bfd02a60cf87a324360efa02cc00d1b9a01646b287cd1b8a) (ReplayFast.packedGroup 6 0x76c2da83dd107a21941d583e71c6e11e418188470fb6158c2b280f502a2101420585511c75102e06687cd1c5a17cc0ed85b507ba20f443283ab07ce38dc23c83e91c8610143ae8e3a880b0c0c06685630a32148c67643e9819a1f3471685f303b616d41ee883d10ca0f9c71b83ab0d2611e485b82f705ea0fa46f18e29080a38c427887631c750fa61f38e370f9a38b418183e8880b033402a87cd1c5a17cc0ed85b507ba20f41e2800f0aca15a49c48e19034a224431185cb04ea107400a91a087d3158c2b2854d1c7617741f44303819a1f3471685f303b616d41ee883f0f6a210c45188470fb60f9c71b800f080a38ec25b8e4308160bdc17a8de31c523ad413a876303e20c0c327440b8d26158c78b44058f9a38b41f38e3707d215942788425195d0fa67818e3087cf03342f98ec51c5a16d40ed8ec51c5a159c2b283d1240638841d583e7094e1f6472143e79d8a38b42b3856507a2480c710856309da48dc92586f51c861a44171927e8757159c2b280d1019e38dc8ee8e2083b7010c02284b11bc503561108584819b015406a83ab019a076c17882eb07d23acc09883e687d3122c91b849b092a3c7c76b82b91d790f9e2459237008216dc7778d511d9a124410892411de61bd490f41db819a0eac02085b701aa01540ed83e71c9235421f3c48b246e01042db84951c9235720edc48b019a48dc1d585b700aa158c2b381db092a04c475e820f08090e3e22a8b3a83b7122c1d580410b6e03542b1856702623acc10781bb0e861fac3da85b7001e1812066c3ab008203542458055001e159c2b2856907ce38b477d82f7092e3bbc1e892030906492c74880cd004a167434885a3083a3b9c1f48d51071e1f3c17e87b703b50e3e77d87790f0e17cc38e838f1d650f9e1d580410b6e068406a848b01da01541e2800f0ac6159c2b28569093e495c72183d12406120c9258eab019a009400f859d0d22168c16f841d1e320f9c15d82fd03da07c4202c7431cad0fa62db81a1078a017437c87e90f621ebc448840b0f650f9e40a8813108a163c20283da875703541f383ab07d237ec24f8e1487d3122c07685670aca0fa4250849f24ae11bc72144a18916159c2b28e2d1dde11be10d84832702492a1f4c48b01da064c2b387870aca11bc71683e91ddd11be24580ed0326159c3c38565093e495c72183e987a2480c9259251063a167443943ab87ce035424592371dde382471b83ab069a1f121d5c48b246e126c1d58f1e87cf035424584950922125c6fd8e2d1df63bcc1a687c507571c549d140ef8b9e367a06ac5c909160f9c24580550ace159406a84a507d203bc6ae8497015a35a2077c0ed1e76122c9ac83d301de382424b8a4b1c2903be02e8511078a003c0d085b70422476492087bf0f8e1f0437a87b111421fac3d983ab0c061be436e879905ee0bc417580ef0dfe1ebc45f886b094211bc448840b1e32487c76944a5894a122c0768a4b09963cac24b8f1e899712742488f24894b122c2b3856507d3132c24142cf9ac2041e01a91d881ab122c1f44055859e034c02a85b50bf201442d891a500aa16cc76085b50f7501562eb80d5094a22bc25a83cb020e3b042c4848b00aa21442f982cf01a612c401a80ed244e175410d92508bab17547178e3b0d7a49a43ea8e3110ca34ca083c0d50976175a06ac5d701aa22bc25380d5115e15a42b387d724e2175c2f982cf01a612c408384a31c7503562fc83c30bae122c02a885111ae211c3ed85f3059e034c25885d5006a035407a805510a20b3c06985f30962175c2fc83c30916235c42387db0ad2159c3eb9271006a054435e922d1c75035623585d70be60b3c06984b101da3b0426485f90786175c245805510a2235c42387db0be60b3c06984b10baa00d485b80f505ea054406a82750ec60e8a3ebc5f90bae122c2f982cf01a612c42ea8e2f0fae3b0485b82ef05ea213406a87e384363ad2083cec10bf2122c2ea80ed0ace159428884c907a2480c08387d985c642da3ebc5f90786175c245805510a2235c42387db0be60b3c06984b1006a12dc78286bd8baa03d40ad87e28baf17cc16780d309621af426a85d70bf11af616780d309aa17e41e1805510a2235c41f87b5108e1f6c35e8e2f0be60b3c06984b10baa00d40769251216e03d410d87d71d820bd475a80d48faf17cc16780d3096221c43f1815902b6035490f8f048d7b17cc16780d30962015442887d7115e0f2435e8ec10b9e1f6443f801300a21c642fc859d11ae20fc3da88710da121fe16780d30be612c435e8ec10b9e1f643eb88af0792015442891a50bf2235c41f87b510e21b442ce885e90e30154428800f0dea1c54917821910991f663eb88af092a0fa42fc46bd8fae22bc2f982cf01a612c424b87d7115e15a42b3927100aa214435e82171c391f5e2b385651e511af62b1856707921af43a1c6f509d91af616780d300aa21440078605113e211446b84d50bf1034e2b3856901a50b3e35e82cf1d821d0c457805510a200dc10885b70be638442b785d505ee125c9b546bd859e3b0402a8851006e16dc2f987d70df20bdc17686bd10991f5e2458743115e0b3c76083c900aa214401b85f30fe21f6442288d70bf212f42b782f715c50b3e2f988970e8622bc07682cf0916125452585f8859f0154428803704221f5c16781068faf)) (q (ReplayFast.packedGroup 6 0x2b0a185c8b91182206441c830b02fe0eea419c3bb26ae20ca684c32906662dda609c19d182533d667a82a105522ae267acac1053e2d4a666c6df0dfd32fe0cf889298bb063c0624c45a4de47cc3db48938f464b043db47298e52224a609cf210aed302e0ee87ce978f11c405c866e8e071b7c3814bbf807246c25c7c06d24712cf679e8576967702e41474ae38e36187a554d07d0df641a2533ca6707020dac5c74a67970e0ddc5d04a4b831203124ebc03900b610443a2c74500fd24966c283da91af01340e148c380b6227245ac09d04a122c60c4919c89ef13dc6c048af8b52478229dc1ff0a75043e021810e912f1e446cb487f8b6a395a439c7a125b921c629b933890d74da48c845d58bbe1752252c0e509490eae2de83aa90a300fc767484f8b6a4a3a426c3af1b2120ee0599310902b0e4496f481382764bb23ecc51f25511f5e0d492808ae7156c2b944ab895638ca2d8c11f0b610f9e1c183e6881f00dc20747d58a6a213a3e7c1171b19121625484848f8b0e4c98e47c18786235a3ddc1a511851ede3d1883a8baf01242eb474381da12c23a0c0bb23f91c962b2919a83b7076c71f46f98312031a35ec6bd05320a7448646bd92360a5c4a1465b8b6a232a312cd0d040e08547a8460582e2042a06cc0d9021517e62ef85e10f1d0c2636f8308887b0fd49a2843c8baf08ac8ff447f80ea0fe208ec01f023a11fa2eac62d0b7e16ba2e6c5e707f501c603881988b63078418f458f8426086468d458b816e06622c4c499093e40fa2c2c5db03b11546115920c89e74a5c90385c526e5132e9248f7303d912960c6818b09431a9416644718ad202ec0cc446f86d60dbc53444058d1e08cc33081ee87d31e8c88d43e7854e4b121d5c04525e50d3646d93530aca4cda181c467018d05960cd8164859f1e6c07340f59e324e2473140d585ee0b8c6f740b18ace1594297851919e902be2f9865b01ea02bc2e380d51bf616dc27b8eef0162033406880411b16304c766875f059e0c0c17582df1d663a4438a83278d421b32181c041237e06ea167c5630aca05440ad8ef3096e154207ac4bb01ea03b452540f58be6162a06ac5f3096203b406a85f3096202c405781db069a1f14258821b1d6a362c076818d1d9a05cc0ac8a30816302bc0ed80b101ea0d346a882171ce503d60f89226816302bc05880f501da03543db8dfa81eb17cc2b7812f0755035625d8a4a8163083c10c8dfb26f234e2057c5f30b6a02c405780d501ea083c1678df71ae2003401d8159019a0344173928c859f08642da81db0be612c4066804301a20b3a07ac0d5015e02c42da81db0be603d425880cd0086034419382cf87ba211c3ed834d1a9a0c0c69840f581aa02bc05880550b6a17cc1f3800d01ea35c46c382cf008a0b9474b43e78b6a033402180d107ba211c3ed87f308de37dc6b8830385ce11c207ac5f307d1035605785f3060603d41f382cf07d203d418180af016216d4066804301a20f7442387db0fe611bc06a43e9825a15ba1f3c5f30cb60c9e01c80550b6a033472042cf8b6a17cc6988d39001a00ec23780cd264503d618180b100aa16d40ed800f0be612c41a680cd008603441ee8847107e1f6c3e387b523b2181469886f5243e0b3c0ad80f4860702bc0ed821504320c9c057820f016216d42f98d71001a00ec06680d107ba211c3ed80d581ea158c2b2815126f60f9a057c5f301aa04bc2b780cd008616d41ee88470fb602c40688715060602bc0f880f50262487c3128eb507cf35c40ad8e0c860702c42f980d5025e15bc06880cd0e2a02bc0f881db0b0a010c2da83dd108e1f6c1f38303069a42dc07a83e91cde085c6a643e982b20b6c6bf43e784160fa46bd84711cdd0c0e6b88df707ce11c206ac0af03b603546f9834d1a96085c73540d5815e082c73540af8b6a17cc057804501aa360c00680cd07ba211c3f984751cd5035605780450b6a076c2f98715025e15bc06683dd108e1fcc0dd82f105be0c0c06a8475080a353499e8d4681ab35fc06a8d30860716d402a85f3025e15bc066805d1bb102be02a85b503b617cc0578d7109620d3406680431c8234c2057c1db015e37cc181834d1a9511c60ac80fa860717cc2e6800c815f01542da85f3001a00ec06683dd108e1f1c0578131060502be02a800f0b6a17cc006803b019a0f7441f87b50c0a180c42387d30f8e20f405880d10d5e076c1e285cf069a086c0e2825723b2347423884a1096e35840ad8431015d12863cc85670ab215a459c8b3d0cae133498980e688e3219434b847909e61c946b08891096e2492058c0550b6a13dc0ed85f31b32003401d80cd07ba211c3e387f3016211c4704834d23b23572238c4751cf502c627b80b11c12082c73d40b1869a02c46ae446f85d606ea202c0d51ccd0fa610582df1ccd0f9e1f38def05e23a321f3c2df05b637da1d5c1db1cd6085c1058d4b069a37ca193c34d1a850c0e8ec8d3883b717cc0ed800d1ae9076e02a85f3019a0eac3e68e2d0b6a076c1ee88470f8e0c0c1f48e43080a1a4485b83270dea1b442e78de305d638940988d3d0e824762193c3ab0f9a38b42da80cd00aa42dc20283e91c860c0c2f981db07ba20fc3da83e71c6e159c2b29391064e343c2388d12864f064c3c387151c4a0c7c1938c5c881707c49c38c0a880b03343e68e2d0be6) (ReplayFast.packedGroup 6 0xac443785af05822e1c17d872517322e4c289881308a6216217dcb870d6a2e8453385290e4648c475b924685f30be471e8ba70d6a03c43cd86630cce0a3417d819f1af60c6c5d88f670aee221c44188bb10ae1bfc16786df127e2dfc23e8b4e863738f4331828d0f0a045c19c831d011e3d1c11b86210d0e38a489f42fb8d6a198c5ca82fb16ee1b7c5c984531a150bee4a186610cbe25142d786630f0a045c19c831d10de1a84160831b0e4a10545bd913685f338f45d386b501e21e6c3318667209a0be45c8819f16ae15dc44388bb1d490be682686670cc60a345c8819f16ae224c1b4836b18ee40cc5a840f18f3638f45d38667051a0bec0788b65147a023c2958f39110e22ec17c83231e8e08dc40bc68701950be651e879b0cbe1dfc3bb8d29188a2dd41b48a4106de33d45b186df0dfe1abc3b2868526a237742a740f18cc2197c3bf878501e20c8c1998d0925c63c5c2d8894514861f3c2d7903f20ca350c09b8b8681e31ad43cd80f105f228fc52186df0dfe22fc4458e9724dd0be635a879b0a56333479c40f1a00e1ad4330865f0efe1e1408b83390f9e0c7478b85b1056228ec07888e5148616bc52086a120ca0e6489140f18d6a1e6c29580f11e722e044438945102e16bc81f82f894770e8c3678ba1149e0dfc89142fb8cce0bec7168b6485f71e6c33386b5209a337c51d852b1e720bec666cb81110e33345bb4a3b94760a7452142fb8d6a1e6c32f8667051a1dfc29580f11e722e044438943128a205c45d925b0e0240fc10582fa99bf28ac5608ab90a560dfc66f504d866a0ccc56050079af61db45214e3d851a3bfa6bdc5291c792e061998d7a919b066c1c388cd180a3bb25bec59d0b4619ba43bc56110261c9c43b4b7b972a2e4c2018b9888fb11f43924b4f969e2df45bd8b811e43114c41d41c7838e01240654a419e42290451e836f16c53c861b486610cbe1dfc8038ebb1e420dfc4724f218f1a1dfc3c5878524b642ac0d681af1e4129061bf836b148140fe1b48375200e2e1a819c29d157d0c6e1cd8a672245047e18e831b023e07aa803c2c106c222d41b14f678cc638a249fc93f127a496a7acc18f018d3c86790832098ef197c3bf814118ee0d8c0d68251058200a492d476d8f221db27a8c28d0ce23bfa7a3d30925e11db60ce876c9e5304dc1ba92129e43061c1b34f17835606bc18d476d871a14c4359876d24ed231e464874890ef21dc4634f09827e066277fc62d0c9904460cf87a3065a15dc08888869ddb1e4435886fe822322ec08886af01cd3aee49d89390b5d257e75d8b8890df06bc1e886ab0b5d1da65d5845717491c164b189650b5d1b864ae895f0b5d199e332828d0cce1932269c5490ec9044637081110efe1e14437881d09a51ab60d681ab1675134e269880508d60ac435647018e0a1da438046258ec21b3a308c28d0c99084e31282131a190a361468eff0c223bb277fceff051a19945ac4eff8c220a32776c665052d3a9e3ca8ea69dbb023c11b4165814a0592767c14302e93b161b887230d621d22308c611011e19943bb85cb0d0a101419c82369d83094404c92e49a171e6c35a85271a153aee1b58cbe9b4f067c1bf8da69d6f23240be91e69d4f14b42b84e878f361acc7434ea58dfe1b7c5bc4e978a4e14ac5234c138f36304a743c5710edb221c44288bb11661bfc3b692309d0302641284cdf853a31145654ccb99be332c35a8c3a998332dc2298cc09cb3204c42cc8591075395e5b58b7190762dc2724c6b718711d2e931874a9c83114c640443d88a610f271fd32b2555101606480b708090a5e71f82a3052e2f6271fcad905322c3271ec381188938ce1288099018938c65678b9f053a2d7a5accb59158538be10581f31eb138a65d58ba508a62e8a685cd0b0ae12d665c8829d16a92d5e714829d16b22d5a714ce29158938b65a6829d157538a65658453158d2d6e96c929096b32d642298b5a9c4b085c0fe8209209938761b48cbe8a8b1514966412182420c82666c8bb1999386e7f486fb1fd523064608f7f04b23e5a460c26704ba4142146c28d1a4a23045d64d298a620e1c62248c19a520a9c14688c09a530a3469488c09c2304c438e4703865a1c0a146c08f051a38446928bac9a3702e468d4e19830e0c82708c28d1a4a23026e8c37d197d369e2978da69b5b1e8c6d3d2b10f6d367e3cf8576973b1e7c2b8428d973a172c2df8233051a4b926cbc53d0a1935662bc876499eb2d841bf8a3e973b365c5aecd5915c233d45ce829d16b9365e2c885930cde02ec9724d9180ba363e91f8e5a9b1b0d640cc4d8181ca06626bdc37f188935de01b8e01081d35d6090831e837701140dd4d6b9ba21fa21a7c0e5069d359e0cd8387119935665708cf5159905a601e9299250e06e20b3c16702fa05a26a1c0f124c934f669180770cda1732699c21503f64132698c07303d934b66968f6703fe3d52696c21703fa4292695c22723ed2f7e5ef82a705362f62570cae1054e0a6c1528ad69a4b34941538d29854a2c32692cb25054632225efcbed05323222589c14d06cd2b865ef8b1305322b82691c07703d5347e7a381ff1ea134769a28576874305340a183a0869f0d3c1664bdf85460a5c5ef4589a06616248214d1b88d2032268bc7910d661bfa689cd09170a0c945cf4d0fa34e0762460cb910552))) (q (q (ReplayFast.packedGroup 6 0x144c4364a898f362a226cbc72f1b2d3dae32e92ea823b1bac08e45458e5e15126bac6f11ae9348e2f78d2298cf0e549a644cf8ac2133a629c08726412bf657e8c6718a6325a633c32b066e319a629c32f18a52f1e3c686f9178e031a7b3d09703ea417a638cc711ecb3d94197833718a134f62f48d3c9ecb317c1958c8a8bbf1a0c2ef4f5383f242427a8c2a905422b6a7a7c43108563ee27a4ca17143611b45064ccd80da17325f6c5bf0c992f666668bd917da0a746444bd9853e0aa45ec4bf7853a2fda716c06b1c593d1e2128fda9a23148c2978d108f7b11643de41b18b7a01140d84f459f12107c7c34f29a31e12548214cdfa41e38b260bccdf182e444a1c7cf2908b20e3a7a0cf41203212648074f41893a126c87f4bfd853a0aa45fe4aff865a2bfa3dec79f0f7a2e7279fc0b90189347e2f481e88fff18ac3ff87ba99bb347c66e4c71961a2c9c1968afa915b22b46384f399eba438c10290908ed31da45d64e0b8b6e382a55ecac1159e0cb455e4afd966a2c3c1968afc9c67031405c8e329e532cc422b8b2a9e13135c0754ec196362c8c22b8b249d772c3456183831461309e45692be9717309c65948ad915a19f240fc097103d29265cb8a4906de2e2a717d073084e41da712c27b13ad347e7128e2f1a3d2d0656f8b1105422d0275bd1db03693a9615b85bd008a4c8a74bc5b92511395e06885b9092642da720c5b9211938fe810902909264092718c337065e2dda106c20d1ea524760688495216d245e4998917065a247255fd003157d38b62f481ea93af08144eb4da79b4e127c24a91429b4f44bc24b91289a87350c79f8f4109263d126a1cd43093e12547b84d439eda125c7b54cdd9a863d9466e8f489a87350c91d90449a8708440fb90969a133d941078f4899bf337c8894cf5a022405c80785dd2029337e24b849f21f1337610881f91ea5274634986be877f17f41df496f9636114c59145df8bbe24c62df861a9223244449889d1053e25ba498c2a9053a25fa488c93112220a8448e4ccd95b22c341508b24997b4c7c2764c7798ee32c263ecc7d1e9d32962298cbc98fb31f41028211209531f684481f7216931ee021849f23f52d5e3558b5682d316ec0b44b898e0229f45c8837918d520d63d08835258929c628c8cea8e031c041c1836f17111c06522836d14e10efe3ce8701077d120e071848298ef465466a4c73a076124c8184c718f420efa613c457195119f63d0867c982f47d480a4c15a58247ba602c19f17531e8c961416984c205a259ec469241d28ee0a38a3a864f171c1934821884e44c240dcba926c90b3e3cd8b3d059d045616585a90229028e0c3818f01460452184c81b06111dc6273810a86930ea436f832905661dc4410882903070c240c1834897ab1ac42949246977b143c2a64701980a1c025d4cc051a2d20960d681a904ed206e412881a97330dd41bb8a8a95131e745444b958a3621da5c6c8b91a2d2e1e80f911905be41a25bfc19f0aed2dee35084b70da12dbe32385ae880b1e343c58405250a07ba5acc7a31b4d2d5e0748486969f1db466e41678fbe059a419c19b06fe20ca472c9e511ca2772144c0b305112a263c88ca4950f10942188fe094f70afc1ce4a7981d20af253bc36f17a929ce2988e3e94d7171c3244a4f8176118c0634a4d844e087418f4a43950e31c41bd8ca4948314646484a3f947e2a9c1b88a72947f34a41b78c7a927f24fc63f4a3b9476143a51ec0bb0891237646e8c2718e60dd454448338f3a20ca51dc50d08f6155a202c0730809179e2f383f68cdf1644337496586d60dfc1c08a7a88df11bc63e8a77071a30524a2c33318bd24fe65982a117c919be2c9866e86170c2c68b48e588a6276a46ec8dd14d60dbc60b48dd86fe0dac53c48b584e20d92202c78d0efe1e2c3bb84048c6b18d420c4897938223d41bf898a91271a84912486f8d0a032a42cc2b310090c6e18d80f11a4a0c6c332829701e1205e04e81988f6f22d44344405a49207ba18dce3d051a1e343bf878b0f0a023c20291c9063510163428777051a1994047878d0efe1e2c3c287b723921012162c02d00560b1492d47dd990e390463f47b7a342023406546878df205d2333c435190118862a4935a8a8f151c9ad42c3821a0c82160c51902724702136cc050f6d03c607882c10586185419f828d04d916c63af86d288fb217441b41118bbe186a078cbaf01e2139c14680f105821374161808f102e023c18d8bab17522e443318949128e2de492d8e290221008601083fa8637045c19c8133261208da078c0f10582119c97c82c285f7066c1bf83ba8587199c5ac42c19ea22eb2136c08f1e8e08da078ce3d01e22f0c5de8667051a197c33087051c620b045268ec1173e25944b18c390586344c6bd8bb104da4c5c65f836b17190b063c28c39173e1e8c0cf852b1e720dfc4428c450fba0c8c6898f2925c60b045c642f9835606a411740f1975638f45d386610cbe199c14680f105f22d9449c8b4d12763aec0cf829d15760b0c5b086df05f60cb444b8b7485f72d84146865f0cc23aec3338b4d0f36198c5b48f670a4e15c4088888316de215c23e8e568587023c3c6878b0f0a045c19c831d026616c4161810311ba3c2217cc0f11c7a2e9c33086630cbe199c146878505f20c8c1998d091e2e4b8c5a98945172a) (ReplayFast.packedGroup 6 0x12c0028d4f03fa016c765844102da394c11e8ef900be37e401b82430b0e03ca02fc3af03163c8c70b839a800b39c4765844102da394c02583b3000a017c2eb8df903e609640478ab880bf11040b68e5300961e340ca825704ea36246fc8c6f1c2600f40f98ee50b061eec03387fd0ff63b8442987e9171e178c0dc91ab0b0216ec0db81d71df24dd438982ff1d6100167388ecb088205b4729804b039a349c1d28ef503fe0014267825704ea36246fc82311c2600f423a83230b061fa43f887ed00c6017c3fd87d11016090415582ad014e19dc0cd81370825133e6c48f571ce23b2c220816d0766394c12e8df9047a3be41218dc305ee2d32121c3af07620ecc5a69343273d00166c48e7100963bd40ff8ecb088205b472983b304863b9412e87bb15721ff43fd827510a61fa46fc80050ae9110613984c68487384c738804b1dea07fc76583af032a0e941d984011b96394c0b6825d15722b5456b82751bf200f42ba85870fd21fc4033806300be1fec3e88ee10486189c06380a708a211040cd8137099e2b72637cdcb1bf23a2c01e8e1300960654738858300ce3b845c78441018d160e729804b02da07cc2c14b8d832a031a0b6c04b04f6394a06cc04701b205b40914855822e0ec43c7832106ba129240cc32b039e42420d0cc6f1eee05747d1407999ce3bcc03c8dd7084e367203cc8551ac236746738ef30342037c2da80791c1a12c402183db107a3c0c78a8049012a2e3473088191c760874542c271038520666738ef300f238340d084b1008620641e181a30f5e2a140338f04971b339c77980791c1a068425880431032037c00785b50786069431587af11222a145c68f051e56019c05748cb834a024c3d7485599ce3bcc0d080df0b6a01e470684b100860f6c0d080df00f238342588855108e1f1c6738ef3008633a404041a199ce3bcc03c8e0d0aa2358401c8f031e2a367421388cb07b2211c3e381a104ae343a465cce71de63c0c78a8d9d012a109c46585b91e56158c2b3848b0e2213b20d0cd9d0fa60682465c0791c1a36742a88d610072232c42387c71a1e095c6b54d0f80f238342a88d610b8a071442a8d5699cf01e44088e0c9263159c2b4912e834302ac94c80951cc24e2478a407980f2343c0f88ce7126201e40d08d0e99cf065c52cc68b018d06862f28e7d03e638ea03cc0791ac215942b48ce71de606847978f14834301e46b08ce71de606842dd93791e5506866ce809500f235846738ef31b423c141e2803d14b206840dc87f11e3e2064008806722864de47518f2aa287122c066938501bd3c7e52d800c9d47206417b939499cf01e46b08d9d007a29642de81b90fe2211467388511baf3c0c78a4ce78ac61e1c2b4848b19ce3cac91b8f1f092a00345c787111979339e24f849319ce375a6b5d331119501e603c8d2f832e031242ac5670ad2016c02e885494b334bc6ce49d18b7629644e8481981a2033c40c4d0f81be082c73e4b8d8d2a1a4c40ccea3255e3c7a2c3c0930b05051e0a380ea8b07161c2c185811a1e090a2c3c1b910321fa42c387fb048520666b581b883070ca415986df0e46060c5c6417d86520acc0be41839032208c0c1513f9a46030403b51378a3a236227dc51f09f544c692d868ea25f178c1fb51138296444a894c09b0831233619688cca2371a7c75f51198bc6388a889c147005d44269bf80ca8893111c2248785031e1362397c72f0a1d43fe22384490efe4cd239bc14d25d11cce39987370b5d013e02791a4889b02ec22650c1813e106a375c5e10dd616ba703c59b0c991a661078e0685771a6415d50b784e2200285ac269068a09ec12045d180a217448d0467f8cae14ac22b867ea1574adc2c892d88fff06943ff4dad833e36b2852c3b10dd21e3a7b9c63d25cd03de33280f6979702845e545ef88ca02e48dd807780ee17ba724c60f0c1616ba373c6e70e39332e7b981ee8bdf17bc1fd4c2f8b36164c30e4a298d4a0b22507cccb1c9230bc3598cc8932f283c5088a290d6a265a507ce49141e1acc4c74e498d623922351c6a70d461e3a7f6cbe301b602f48d748639fc63fc47ec85dd1fd9210611491b88d3b17940f6445f88be218c420469b8d3a1a6c3c750978b9e1b4a846c73106cd41de05992a0a09b16fc30b50458dca1b8c2d74b6f8c7e2dba821c7ab24f21b8c361871ca07f0cf48e14c0b8dd2302a81dc7ad0d1d40ce228868ea063119495e408588ca02ec0644083810a00040414f6781720c0a08ac1151ece083c1019044a04b195c07e45e787ee179c2f5878ea04317e430b4f299b360a5433685e685230a44017927500d60a522c4cf2922e2162280ac1f3040e4292808c11702653d4e34f84809e533ca48bc40218b4200821c5c38b18360e1461d438b86fa0e2c6464947928e25240174f419e8243ec88b849f202d3ade24d90f8822b438c7a99056822706bc089811702290c2687d9111092a405a0bfc637082905f60bf817d061130560cf8c14850b0a149a740af815e037a07ec7a125b60ee207bc6150f561a3a03dc2671d6e01ea001c0fd000603da803c1a103ee016c93e81b48cff1e7c0ce867e99371ee40b9855698df056c0af900c95032c1c518836f1619290e5408c6f06f6326a517ca2f162e0dec582446f88de290a7edc49f1d493dc613090c09edb07ec10a90b490db)) (q (ReplayFast.packedGroup 6 0x2b7e27089f095b713844fe4ad7879e0f444ee89e30a36100c8c3846d09c2278256ac14326812b3e299851b1439281e28a89ee933f03048d648c7933e0af450347d98e421f643c886b110ea231a55cc6a7090124be77b81749167116498c480b90162cc2452cac1159e0ccc55d4759a27e46ba378c38707f917361fe8965183101b61b88bd48043008403686f101721732378cd9b18ae1bc40108077254644fc0d5806d079a1d62434c86905e611d2434c8691ffa0b747fa486985b60bd483347598766022c4348131013a229497145cda67e173414a47538eb21d4c3c747ed8b8e19aa1d5d06f225a1fb41d5488587224a0a405ca331a522cda3f4c7a71aa51bc62f586f11c4515de3aa8d52826b115c58d402195aa00846918131161a475c3c6411d88ce40ea010c021149e00842708ea88043047401081d315aa0fac497868f08a2119455c819f0f4604d421ec29d17c904d65958adb1a3a3daa010c80b00da2f64497811d15aa1a3c23283fb0bd63aa408c8021018611443f48da1079a067c3d1843d05460a742bb8337110a21a41a6878f026a1c7c5f383a517d1221602581ff02623b0a2bbc7a3033e2d7c5fd8645180614b41fa8885116615dc1d7931517ad15de08c8869069a1e3c09a8bff0e3e0e9221ec92f15aa1a3c2328ea908a20fac21e85771106137442b8ad6887b149c56c843d16352b5e59c8f6b15bd047608e8bd8955b145429785271559047608e903100410476098811c90172fac14e8b22823b1dcc1e6808b1a461a34063813f15ae1e9c03680bb07f6166c3fd880b0eea470c03680c701760fec2c8937f0b361fec754811d15aa1fa4691812d09ba1b2c5994b5185562cb2599d1d70f1a29b456ecc7103a92b5e691868d018e02ec75483cd011604fc08e806d07f602d47ac86f90f4e1dd497f8c531aa60e4409891c305923c2256ac7e90c3e40c45c74ab997ea0a745984a538a62067496b47e994a62f623c6c78d1a661fa2536cb2d166e2bac4388a3294a729b42328a5294df10c42138f1294db2f643d5892f0d1e178c2718e2294a7138c754492f8cc63332487c92f121e0a8448d462d8c5a18bc3c74a3b8b0e2d7221ec0b30cba10f2452c0e5005d20ae2c8882a90f316f443c45878636161a3d9c6650f6519ae33585af0c6646ba189c3131b191b1e3168633257512ce2c984b28d871b0c36385ae90f301149b083dc817b0ecc05e809f0331216e1378d2a904f10b401f83da9043089c9b6481997fa2f7414f8c9c902f1eac898480b9476154a402c25d007e4a62313c6330c4d1ff613988008157025405547fb817644a23f6d13d085a3ef23f4c78d208e07fc83747bb863619443d9c7a70d1d1e3610590148cef07fc850465b8eea1e14347462782ae093c04c82948baf16f46fe458781720a522c1c0bb0cc611948d54575822e34c2001d28b000504863788120895b12b432d450386ee0acc8f68827100913f6307904482ff140c0bf440f881e084470044f388661eca267c2e105e60bdc80d447588ea0b7c178911c88eb40ac16c901c88831ba481f443b8b26168c3694413842235da208c15907fb29b44b28b9914dd0f1e1d78dba877f16742ca861c868b1654324418188061c9c09d8813068a21e40c0885b0875091634980d104890e9628a8403068b0fd499284fc83070ddc0c142bb914a20ea126c24d0132205a15ac1f503ee3d72106c20d21210ab628084808557369c71f424396ae0af206bc0d7057509061209081210d0906211842d20fd08f63c28e2d063d076614e881883af169c2cc865083ab07547da8fb9083e3eda0eac1d5224e108c89241d5885a20820e9c1d3161e2f6c14f8c9483a73d445fb8b32837b16d472041b7807a06f494380a6836b169c2cc864882db16942cb864882bf166c2c9861682370ec408d8d810dd20c7203dd31b02e5018e15483be80bf0ff40ec40059ce20ebc1d9800500be131c729816d04b62d4c5a8836b1699017e00283691ce2062c1d9805f04e2394c0b68d8900c63a3c76d8ead1df2370c0b982f502b22942031cd8906d2012c1d7818b07620ecc1a290b517a61ff417f88531d62018c2798dc302e6056452940638096089c1148d4f08223bd202fc0051ce237e402f8d8900c601ec17982d926e901ee6fc803d009607cc12b81b50fe21f440af812b1a9e016c03d415f87660ebc0b68d5f1dca025412b8dc302b2029a031c3af076639c402f816d0c6609546c48df904ae00141b48eb1076a0b940318dc32166056452e40639ce2012c6fc81f3007a001475882e5036a1fc43e883b5075e0ecc0b68d5f1dca025405380ab02a2057c2118ef11dd206dc0318e8e836f1e0c1d7818b076234ec28784b91b55018e02583b105fe301a02fce71009637e40f98257000a07341d783b300be394c6af86331dca09546c483c7012a018c0db8eb1076a4e3456b4063807a012c0f9825706d20ebc1d98dc321660bc40ac81b500c6294a0dbcd89007a0094738804b03e6075c74782d9036e06d40e987e900161fd40ea41d7875e0ec416341b79b120ebc1d982d91792012c01e82d9056a401c0958d4e80c71fb440587f10fa20aac1b780a680bf0da411c8276800b39c40258ecb0882394c0b680051a9e016c0fe805f04ae09d46c48e750b0e37e202fce711d961104729806304b2017c6fc40639ce2) (ReplayFast.packedGroup 6 0x45dc3a48427092a059c468443382c627aa1dec3bd0a7214d450843bd93f214dc4f742ab85560ef41e783d10ee615ec28343bd85560f3c1e884332682143c3bf857902c6165c2cf816d01960ef4347443383120aac0b185970b4a0c0c32443bd811e1872155c16301ce0f341e88932830327a407389f513f227bc0ce8bd482c7058c1e8818103e21cbc0c48bd701ce165c2cf83cd018e031465e84ed0c3a04c43c282bd180e16b432291f7022906060b1872f03122d4c5eb80e70b520f2c1e683d1018a13b40478131025a0af4494891705ae0aaa0b1c9db02c606041de846313b90ef60b1818101ce10cc2bc8ad713bd059607389de82c706043d4857f03024b444f189e90a22058c223816513ee23dc7b389751382066c1b783bd15bd05960b185110302278c393855d075227a407383cd079e0f440b28b3913821e742248a0309c2100c4098a171e9220b436e917b22fe10dc44c444982ca3d9c0c0416582c614440c092d113c611244bf88e70cc625dc409887d0fc227040b28645126d11260b1851103024b444f183a913d218144838b570cc623e432e844910ed181622385110302278c4f489c103360dbc27089e1077b1e7409d87270aba0ea436e88d910fa20b441c882911320ef413e834a888f058c288818125a2278c0738a0d13de23ec33189fb102621f43f0844688931e744e04447938219140b2895482c714444f189e901ce0f341e7879902c6157c22486550cae111c4fd455f93d2039c1e683d10e0511264f783a9079a0f3c43b8a3d13f5058e4f487990a22060496889e30e4e15741d483cd079e0f440b188f716ae157c44c8877105a23e446c844911f9157e1e683cf0caa195c22388f882c7058c4e044fb9fa2157c7f2416386de19c40c089e30e4e058c43692c5106e20b430284fa90db483c4e2416383020dbc4f487990a22278c393856301ce16a41e583d10ec60b5c43692c5106e1f7c416816309f603b424b91e890db0f3c1e68a3d0ce214441d485a50b3e0a847ac80c7178e065405c875312ee1b5c3b7c65710ed060607381810ede282450c886d0c8a256a436c9f30a4e0d0c01485a504ae094c1e68741256a27fc4e0897b08a60db414c92b28edf06044f289c101ce225c1e7926f110621d443688130b061dba436c0e7112e27a41e683d113de21b44f882bd13360cb4622864506da253244bc513140d1dbe4f480e713f621b44ce832d0c8a31141b689508e071b7436f88c68ae7195c32c899d167225aa2b0c453166d0f7e150832d23dd0e961e683d10dba1b7c44b418191821c0c2b08a27075227a407383cd07a227040c089ef13ea27dc5ee89f310da067c289872713e215cc15e888307be266a0c0c9c111821c0c51383a513c61dbc28a845303011dbe1d489e901ce2f245ca8a0a874b1dbc32b8a211436067c229813b07491c0e51383a913d2039c4fd8a01140627fc4f6855b10da11642898727133a15c436f88871116226445d89c1065a1c0c33a83e89183039c1e683d111821e1465e41138ad202ec089493396661ee61e783d10a1e1ee428348b981ce0f341e88b328abf124c7f545418f5215fa239c3cf07a24d7a1f6c3ed08e64822073c9e901ce13744f042cf8b6a213c2ec921081cf139c1e683cf01ce114445c40e789ce279407385411316278c167855f11e90b3e4c583cb07a204142a584c90d5e27040cf8333059d23061e683cf180515062a08b52917f0a9c4e0455f8a322e044e0426d918233a2073c9eb01ce27a426e86dd13c1039e4c580e709ba139c13689e912f222fc44589330abd25f693789c0926711441e683cf117328f4472455f8f2a2dfc4e0426d875a288c50a8bc90f22157c499826d117225e66878d1692670f345fe865d14421d04500426d879e0f4444a93630e422ffa073c98b193a1374273893313d2270435987910702260459c897912fa09b4073498193ca0e044728cbe926716a401683231a1e26044e08331064a24cc5ed89a69a1f0ccc4e04ce9a172415c1308fa099cf0a748024bc9879a0f4436e86df179133362af855d142532762cb85a50ca126761e683d1133a0af44fe496b879a0f444b582bd12f12d5e1e683d10dba1b7c5ab489794260af44d143f58a2227043d1819f07ea223c41c898b1b5a4d9444b854b13d532561e683cf08a2115c51e89dc98df25f41508a209833262c1928998980f0f341e78469180702ec2274bff94321cdc4dc4bfd8cae19645008b3912f92fee331864897ef109c8a84be984d63a92459c659054222ca45ec403117923560c6878e837716f40dd47ff84f61ffa378c14106bd18165eb84e12325173637885cc85831e5416044cf805a006c302428f879a2ce43a0897313ce0a844e042478172091c46a84cf051d2f9e1da89c0837316f40dc4bdd8cb2195c4ba8b3913d92f6e0ee93331e86091c16641158f1a0452089c0290036319c0898ca2966f145472c472f879e0f4439748f1879a0f3c59b4663879a0f3c3318461088d23b6478890b030623b25ebc53d16a5133e0ee82ca88eb133c23a4bd3879e0f444d7873713c52f264d282bd14292e663cd8570944f2e64511879f144d2e663cc879b1441264e4d2818313252d7e4f189dd25fa276a5abc8ed057a23f25a9c3cf07a2356a29fc53f15a92ce633683cd079e03042274b378cc6111a599c77d1979))))) (q (q (q (q (ReplayFast.packedGroup 6 0x832036c06d13b502964f0846d17a501b603683bd02ca02942d4859701ce05b436589e9079e058c155842d1fc60f3c1e884931fb90aae1e583cf22ce1ac44f5416382da039c0b28163014a16a42cb86cb08a223c44f483cb083e108c20386b11fb105b60b180a508a223c40b688e4848f10b41d2416d82da02940b280e70b520f3c1e88247055610b47ee82d7074b124c7f142ab879e0f2c12383d122c2029422892d102da059407385a9005a006c16b9167092e042c8164247814a11445eb816311e205941e583cd07a2107c2118fcd1fa610d44ff846d15b505b60b1935b014a058c22888f111c902960b280e7048e05b412380a502ca01b44f480e70b52165c1e783d105561b2c1d2854d0e6e1ee44dc89bd0e3e1e6c35883a8855702940b1816513d2039c2d4859707960f3c1e886d1074a0aac8b09167092e1ad481684cf0c8a3f3c8a383f112750aae0b1864502ca02942cb85a901ce1b441d283c105550fc61e583cf04d243d21e0c3cf07a20f047ee8763220e09a48a643c1879e124c7f18763221609a48a843a587960f3c1e89163230e124c8c542ab805a008c014801b128d091e052816501ce16a42cb83f105561b4412342ab87960f3c1e882ab0af2458c249918685570f2c1e783d122be124c8bf4247879e46142bc918a814b01b41de83a507e2058c331816513d2039c2d48597014a1b2c20386b107960f042bc82ab048d101e50e8403140902960b183a502ca039c2d484070a9210cc32282d7080623fc052895a8867058c331854911f2059407385a90c8a0b5c4a880a5814a15e41234407a6b6058a1f8c1630a224d6a0b6c51108922d4c0b643a580da0e941dec4ef17a50e960b183bd07490f068bb84271fe10ef61e68740874b0ef44ee89e902ca100c1d289c1086e26421deca19080628020b1c16313cd0aae213916c848f0f2c1e884fa82db0ef429982ab1215059e8958fba82c70fc40b3824702c605b43ae816d02c60bf41e883cf0e6e059407385a90796305c1e0854f0daa319a1e0c9e907960f3c4e0832d0af204bc0ea416387a20f3c39b816501ce16a42cb81630d962b3c219416382ca039c2d485970da21cc41e883cf0e6e10cc22487a902c61d92123c3d1079e1cdc0b381650b2e169412383c10c9219343988393080e1d943d4844908670f2c1e891172222124c87d4407879605941e88c17079e1cdc073802d0036042c4f486dd02ca0f2c1e783d10a922704203846d21f2441c2138faa880f264450c8459086d0f0607385a90b2e1b42123c0e70b52165c368816d0e6215cc1e883cf0e6e059c0b280e7005a165c2d283cb00360f3460b864d0726091c15e8a130a361ef450a87a909a6042a123c5731346268428d87bd09c226920b3c16d048e0f4436b80e7079a059c65e4247848e13bc0368bd2848f01b40b688bf080e091c22c89e902ca270421b84330b2e1694326840711720f0221bc3331a150f064f48799080e05b4036824708b205942248571110e22ec4e082a1074e220c2ad873f07820f3c1e884470dfa1bfc2fd86750bea0ed444a843722ae453c27c86970c522384394443781ce16a41e783d10a9e0b5c21b915122b21f1427c897a888f27a4203816d02ca270415080e70d6a14fc2a78447086d14fe357840702da039c1e683d10eca1dd465e4537a292124c8ab42478b52165c2d2859f1372091c45f86e0848f1cc42d4802d072627041548c6f048e24b2224c5270a362862223c7c512d110de036896d11822cf2219c987072624ea203c16702d90fc603689ae82cf2f5c52783f10196031c05c816687e305942bc8ad687ab45d47eb842922c9059e047891082c7165c2d283930c99018e19b806280db10dc219806d01ce059c47d83d50a7e2824290855f13d21e443918163132e263c3a388cf1176343c37f43d580da039c21b89e908661e440b18997141614b439183a98e8e2344445897c80db0f541d4843313d22704036899287ab27a40b18167086610dc1d483d50a7e0fc420389c087e314cc35887910e461b7436f83a502760fc2203c5330d621e4476288cf11763bb419689a309c2111c4d043d5868623b447543a98752059c1ea853f11e90f561e683d1057a039c27643a9879a0f4415e82fd086e10cc29989e90d621e4439185a90b2e039c0b186cb07521b7436c86db074a237c09d83d50a9a0fc61f8853725910fc62cb85a508062fec4ce43d587820f2c1e683cf231645dc8be8403080e0f5442583f087530f4421b84330a6627a435885a90b2e039c0b186cb07960f3c1d4918b22ee109c43143a9879a0f4415e843313d210dc07381630a9a05b466685330f221c8c1d486630aaa27fc22488950cba3d9c4bd44498f2211222aac5330d621e4422389fd102621d4224c8c91d8a2702223c5330e46155221bc9e908661e4439180e7079a0f4422384490a7e27bc4f986b10a3a10dc15e89f10aab44dc29bc87511921d1a224c16711ed111e07389e9086627bc4fa806d138110de4f484331336060c4c6406d8e46067c03642ab8a222b54567418187521e643b7416781ce058c4f483bd055610cc391837b02ce27cc4f781810fb22b7a0b3c43306f61c8c0b1815101ce0aac2aa83bd0b52165c36589e902ce10dc9ad816c886f10cc1bd89e90f22039c505819d14e5059e3c883cb079e0f44358918b231a) (ReplayFast.packedGroup 6 0x101c1de812106ea06b4086895d139a24041b790bb0c8a0a8450f410d904a0ef4203855b035e06b4090926106ea0eb40d481ab1286238c1fa819f0f4604dc84790c5217609fc0868185106e0eec191846c821b06bc0d5810d060a24f419c8318880f0ef40d781ad024249844a088ef136e06bc0d6812124c226ac0ce81af035a048493083750c8a26c44dd852f11650ef60d781ad024249841de840713550ef60d681a9077a0de482983cb035a0ef41bc90ba88e70b7c80443bd84ae06bc0d6812124c20dd41de88f2888f0de41e0440784ae06bc0d6812124c20dd41dec29906c30fd485d41218242095c0eb4121835e06b41b0882512ce0484203838706be0504471412182422094239833f0b56166449c86cd088e0ef2239c121035206ac236c08f045d10de1ba81a9035606b421b9058877b0dd40d581ad0779111e1dc8375035e06a40d581ad23320b8421bd05304f641221bbc375035606b4806900904f63ffa1b0c12106c20ddc19f843686ef0ddc21bc98913aa0dd42d58599035606b44e986cd0d660ef687990af04f6434a1dcc375035e06ac0d690c521b209ec84d43778b32169c6d186150c910d864ea8361128627541de88f3071a26221b0c36113550486090882512850d861bb8988824320941ba8437053a0d842d581af035216642d381ab0b4206b44b38941080e1e5c8498e6d20b242ec0e7828303ea24f41dc8121105e255c9b186dd08821c12203c40712850b0e36b82c2886724d41b8891886c310cc49a8361135206bc0d6835f028224241ba81cf13aa0a740d5909306fe2652219c1af035a0d7c0a08433088e23cc1c088e88893109c01f8c10888f10cc1c389be886f20944864433835e06b41af8141010620941ba86bd128625644718525033636fa1b0c1af035606b41b0835f0efa38621bac6ad12e10dce219837312820e24477437386e60dd44714433927226141bc88e8880f0dc44a043f587ea238c1b7894087eb0db41c188ee87e325844e7836d1375060636e818087a3169c2cc864c879f067c61343c1835206b41e083cb079b3e0412e9052879709641338f98878306a40d68bb8877b06bc0d683910de1020e0a680828753338422b8cee874b006c0658f6f26a50aae15485fd05550e561cb817a86871d3c3b3874c857b19b431a42bb8bca089492642ab833e115c32b8028850f1c1c387878e834313041f141778d0a1a3434d416599b22a542928cce82270e540bb410b83f2477a07ec6e50be103de02180d123460f72059c01b0e6a1ce472440a5834242c2041c1af035a1cec1b3406d80da0e041bf8ab280db312c1c38a64805b2cfc51a8b111a522d12014c7a11155008e2df86488037262c0368023003600a404184eb13820a9c6e8837d17fa03f2011c02900da13ac64a89e48037042c059801b0b5200b41e883cf0e6e0b3427785110052020c03689e117a605944f28c95173a221c40e885924aa266200dc06d09d6279405980290106006c64a83f48037042c052802913c2278c4ef846d192a020c03680230b2e167c00d83d122720cfc38d8131067a072449081ed18f902ce08580f70165042e271806c81ef029403684e907a20f3c28387730afe2d4c56a83cd21fe1cdc01485a9005a165c00d810b0da603dc089845713f623e44388a04822716a42cb86d3003600b40858a0b144a21c448140f78b52165c369808313820e744b28cbf22aa282c35b8a2481670f3405283cf147a02cc4f089e313ba276c23989de816701b41e784e516be2792052c06d09d627944e08451005219c404182ab197e0a841c0837f06d6029405984691672239c089896c8167260c48589bd01722052052c0290ce203c460340298166029403680230b3e279c30a802903de0cfc0478234805301b405989e71316020c01680230052006c4e080f708a20a1c4a38dd105750a1e4f3806d016603dc22889c11316020c32289eb070232fc15d40b3814a248405982870046167c0f685970036186c15e81c90f190af609880a5124202cc1438f3f12210a1e011859f03da49b44e0829d12e502ce4f38921004602942cf81ed1382020c03683cd13321d0493689dd12e602cc32e81cf050e201c401881d105e4ae444689e109be279215dc4eb13c90aae041828f8f463052052c9e700da1ba419e9255088227041e683d1057a020c2d4802d09d613a414792730cca27944ef82cd13160d0c6bd80a513d63af4426428f80da13a492a833d0dd200a42d286151816058c155812d051e08dc1388250855701b419e811727250a3e2d4802d0b2e006c0859377262e1b4a106c46d1cf505b632c82bb0cf90596275806c8107059403689c103e20c8c2d4802d079a023c27589e502da020c4f387410c2a277411a8c19039a302c92a8973059a41dc1a1880917a6276c42e8f20810701b427589e5033e13a44ef83d109c61bd41e583cd192a367c5d48889114e08347b0910121f2020c3e388a1272219ea106c9e107a211b405289e320060dc447a872513d505b60b289c102da252414c92f712e505b6147806d02ca023c27589c102da279c1508d1b12e505b614789dd064601b45f38165011e13a44ef83d109c627042d4802d0b2e006c1e787ab0c2a3064374925520221c74166930306862f4c05289db080645320b2c92113820cc44c541638f56185438e40e7856a)) (q (ReplayFast.packedGroup 6 0x15a467c8aa302ba056c6c38efd0ebe364c6d284f11b324abc6bf82e31881149620a85630aca19546828cf90a4a2a8a32ac655154e145c55040598a2206340ba8521082a158c2b2856900b235b42b784150ac62edc2df864d0c66219a02cc63500b1195628c853119fd192620a85630aca298231ccf2505ee382216fc4f1092233aa06ac0d51bbe36a41708db881ab035475582df1c2918d622b8aa50a3233ea2fdc4150aca17ec295c6350a5629c231acaa10a262a7a314c5a30b2a1932310c15d1a7d148620a85630aca15a46718ce50a322a7220acf030a4210542b1856908d23c3c2178d928a2b172432644158a4215a42b28515082a18843e68ee68c4314842b485650a2a10546fa460980b6017402a4521884a10a43e68d8a8a2b166c2d185a707ea14842b2852d0a2a334a290c59b0b4e168c1fa85630aca333c2908cd88c0f16cc2db8e148c0b3bbc9578e908bf7158c2b285fb155e2a8c28d8ab48bf7158c2b287d502da33b22fac6e50dc6118229ec53d0afd17a6409845310ea220c75345d586e231122d8c455204916be2968dac81f3171407c45ad81a2125423b45a1829a1cec6ee83630aba479439b459786ea06bc0d481ab0b2e168413d9047214e0b8484c45a9835e06ac19c8f428b4b14b495945a1835e06a40d690c320a20b84864459f86822c0c2cbc1af0352439482b82e121ad16063af80188af700641cb81b48ae7171c2d840758b7e192a038c07500e115c63cf92c68abf133c0ba455d814218e412841138282044a1b6c36d1809156e32b82a7184d112e691844b00ed03e611492068003000400580f888f3034423c42898cba0a222aac7850eee1c722a3c5e5044a186a2a2c6090b02181a29fc3331035006e00d88168a67006c335450780361fb227ec01b0d8513ee00d84fc89f3006c5b744f780361cca277c01b0dd5137e00d911280f7006c03d44d3803644c2148c01b0521133e00d931a8983006c82144bb80364112239c01b233d11b600d8e4888c3006c7b940a38036028a1a6c01b0699111e00d85d4886f006c9a9413d803604f209fc01b027d101e00d92fe8203006c08044058036314a1fac01b24f10fc600d88d28783006c90543bd803647421dcc01b0e550eb600d88b08113006c044402f803600ba1bbc01b0b5d0d0e1c38d6710620d0a12cc37704b23e721bbd05504ba3e221b9c1310229047e1ba8279035e06ac2d081ad0632047c0c3877d06cd0dbe3bf868e86c3062c46a42818b32168430e419d833a0a02155c33705550d2629088bc848f091c487434786d221a2182c42d10090ad60f982b4858716dc34c423b8b5608ea0dcc04503710ab635382ac837b16f40de42b38976387a141c21d21550a063ca8a7284ff0ccc419425f8d3e13da11dc6ed115d05b629a8d10826f084470541218bd2101200cc375035a04dc0b6827f047642ec1ba816d04fe0a0c00c8121004e169c14c825f139a40c44e18419138e15142b089ca84ff0a0c81882830242191409080190b4e009c20c8545026e0dd40d581ad1296253c4ac8403219e42a413d90ea82db00640d781ad0242498413f816d08a24b44140416d86ea06bc0d6812124c209fc4dd89ab054226c400c80270b4e0acc4db92d108c610644d9854502da26d2159c375035e06b4090926104fe26ec4d582a10cb204dc1e7427f835e06b40909261136204dc00c8375004e169c3109031104a26dc20c82c3128226ac2a28299136a14549594137803206bc0d6812124c204dc22892d1056609fc1b6828120620b0a13fc019024204dc22892d104fe27344e1903108a6271a161c9b71366114c4d842b3904a252c00c8121026e1144968882512ba116422989612062253a09bc1370ce20a0e41283d0826f20940d781ad0242498409b83f1003206bc0d6812124c2009c2d38621206210642a289ad06ea0db44e189cd138e2cdc4e54137904a00640d781ad024249841ba80270b4e25044b08621206225744a784191296151459b8136850326ec4d88459136d09fe4e789c308b2273209bc13712b1097e090801906ea009c2d392d108c2270c2288419138e15144e58e590a36139c4e441859f2a097c7be410d835206ac08a813119b9006613f8019030a0ee200cc27f021a00641bb4185830a06bc47481ad02424984477827f021a006414088f306ea08ec4718137120a0a840d482df20b10a060d781a9035a4314239905284ff06bc0d6812124c2061447788e906d623ca00cc02b00321dc20c2c825030909f62cc85a10c35091e1ba829d053e273a0c2c10d035e06b4090926106ea16ac0158599004e169c00c81851282250c4a583f5149e253c20c83d10a8e4d6c4a991a50a2214f44ac84870eba100c72c9147048e45320c2c121035e06b4930844713560fd41e0410d904a043209bc6450241043608681af035a04849308375035609f413f894111c6257409b819d05860ee4849834705060a04159893d030a250a159c2b312710b0e0d781ad024249841b941858ab60dd41d681af03561e8c9a78837105e0614161889484ff06bc0d6812124c20dcc1e0427d821a09f412d8259086d09f61ba810d04fa06bc0d6812124c206a40d5894112ba156c4a186bd07ea1e8c1dc8347011e08bc19c833f127a24e41a48962821b04341de81af035a04849308375104a250c35e8360821b) (ReplayFast.packedGroup 6 0x86c7218e851b4a0f9c77d82750ba10f9e02d85b51c4a2efc21380f485c30b841148eb4879f016415c807885c303b4158805901aa01e207cc2b10162016403c821901f236f416a80d58572035216ac24b0add03e605882e101f23c8c6f940f985aa0b8407c813887533b2407c8e1485c3016403c83ef01620b840978ec885ab016403c83ef01621d0c09783a91d910b4e02c80790ac6159421f4139816204e210ccdc1016204bc75740b1843202c4125c5511a5d02c610c80df09620bbc173824b015e076c0668edf04ea064c3c385d11df6213c42387c7016249ac52691f6816302c46b4424b843212c4177824b05ce3b7c13a83230e863d5c928424b843212c416a82e70b9e0734191805900f2158c2b284b705a6092c8de8e8c8497016403c84b70b9e1e1c0c9831f03521e2c3c0818d0d42425c16582c90ec2005c1b291a10392092c27e82351b4203f2169c05900f2189436886a11d190b4602c82d300f1086602c80790ac6159410c82d1079e38541748df702e2130a1e7c21905a20bb41728edf00b23cb403c42198432016403c80af05a712dc09d421984320c8c17f805900f20b443b0921f096e1c442b782eb05aa37bc3508ebe85a30b4470a82ef1b510b4617582ed1bbd086619187870326073418f805900f2158c2b2821909720b4417682e51e4e3b7a168c21900b201e470a82e9095e37da10cc32300b201e489983ef05a637bc1688df6820f0b8c6d740b1843200d4040810701610eee11284e924b90e9e2e2821f240d0e4e1c98043007234d21c9cdc5006a354217fc2ff072636f41728dc087270bac1788eae85ff37cc6d482e71bed035e17f80d68713159c2b485e307fd0dae8ee8f00869703e43a14301841236d2150c59b25b103ee02180fb24320f62106c5650ace03548ee86391ba5067e3498695033e38220d9c5670aca3a648ee8f10833f4abc6f7417d89d20d020b4c1ff03f237aa0aec3370601056e74c8e9b086a3a5209dc71124bd04ae0cf86dd0a7d016602c815b0f0204ec3bc85110c8a15942b48efd0eca04ac20a856302d205742908635097e129c2348dcf1daa3c3c3108f1a82d317ec0aec511031a04ec0bc415b827604ac20a8511031a159432a9347041904ee02c815b06d204ac02c84150f16065c2b285210a4a05740cf864504e618d48d7813b0a322a9452a86570542309a09dccfb154221cc5f9412b827604ac02c815b872e056c106412b882a158c649812b0aca33e402c878b032e15a4292813b0c8a09cc68091af17ea0a8477e816909e239ea0b4ce790276158c20a8c930256159467c80590c8a1d7c13a82731a023c646c981b31cba0aa40b4413b8ac610546498c41027631e41b5812b0aca33e42b48ed709e2058677e8ed28277158c20a8c93025631042b28cf900b2063409d852515460e4c99d837f27123b5c2788ed282770164288818d072205e2095c563082a324c2b18565082a33e495783cf18f21c9c620856719ee14440cb8193031a1e1c1d3838906d6058468186dd0f3a04ec41782fb07762a8c0be8c65018a0c7409581748277158c2b28cf902761c9c2b48ce5032e156441188950696195c32e82391a024a945fa4161a55e0e2420a8563079e31e462085110f021de42b3856507ce34140b0876510f63d4a0b0c563082a016462092af079e31e41c483e71a0a4e642b28cf9072e17ec364827502c10f9e2b1856519f2159c67b850324aa31921e7c0590f0206341b18393072214921c4c4150326158c3c38323063a31941928c4080b3158c20a8059196106ce70184f11c1105860b080d5095206cc2788f1905c23a620d9cf2505c23a7a0b0ce0309e2382495784a901a904e609c8da882bb290453f40b180b6015202cc51101620e241f38565082a0e240c685110162057402c81b302c246e40ba921d1e0617720d9c3cf0a262ed40d98b2e879f2ecc0d98b2c82c31444058818d02ea1634076800c80b310541c480b102c2016428883ce87cf063449743cf811e0634497925f03e21bd430a833f01be3acc6a5800f09590e260ad80b084ff2c640d98c2a82c30c8c02c84150f0e15940ad815d04fe144c6478333064a0cc46788c6102c22cb213fc3230f0e15946488333064a0cc467e8c63165e05860b184410c2a0734057415d987e144c61e415b8a2206343b540b182b6016420a856502a2146405885fb192205742748cfc82bb159436e8c3f0aca2ed43c58779066609fc6e885f3206504e60978df280b3105402c815d02a2148432481390a321f0a09cc0ed0ac62edc68083890cae158c2b28cf9027234045db856919260f9c153819b106e1f7c0b0800d0be631dc41a43a985c237ca106c4150ac615942948cf91a0a1474676415d82ba016420a8569041a04143318513176633bc6708c3d0752323c153865706fa0f3a331c4150aca2ed46758c3f19220df433145dd8aca38246fd85dd1c05198e20a85650ad2144c67d8ce3176a32441538457180908362b18d011926158c5db82a70aca33e42b38cf7020a48741068cec8a53198c294851319fd198e679851719d5057620a85630aca14845518a47154a18d43248a7f0ac62a8c153837d18090166288818d02ea01640adc41515190166288818d02ea05742b284150a4218d402c85630ad2056c2348d9482bb14440c681750a4a016420a85630aca))) (q (q (ReplayFast.packedGroup 6 0xb3a03ec3c3078a3b8a02bc0350916135405880350696025403385670aca015c75591dd24ad015e058803506960b540338497093e1812028c5670aca351c8ee8d5c806b02c4097809500220da4058805900f2083401a80571c2a36a424b80510dea1c6c06f860700fa381404088b71bf50206007805900f215a4427883f0f6a22042ff407d801e034424b8d21033e02046fd884f107a210c41f886511461ed423c84770d7217fc266807c8103016403c8569096a4d6465c84351c0501f63c9872100b21564339874a80a3025410680571b52385424b803507d60144058805900f2158c3c38cbd096a04c41c98dfb1a7216e402e83dd108e1f1c03e4057806a025410680b100ae0bdc2dd856f026202b40678393012e017424983dd108e1f1c180808080af00d41f58051012a02c402c80790ac61e1c6ef804100ae12d405680df0c0e32f437a8131019e084492040ad80b201e425a85630ace1c6c2764057812a00d402880b1012e495c2de8131019e01746ec8095015900d602880950ace15a401a80d524e224c46d081db01be15bc06781f705ee010402b809724ae03da01ac095041a0f24008805900f2159c2b48e15033e37fc0698da91262368424b80d101be34e430382050c1200d4076883d0f8237ec42f84b50b2217da076c1a30f5e024400781a30fea22443d78585047e09e43fe8de681ab02546e482f71e19033e04a8d6905ee34d204bc0951df60bdc6e2409580220f3c05840118022016403c84b70022376c05840118022025470a8edf05e2025a056c2091d09025e04b8dde812b02540088df705ee086204bc12f0161025600882f305ea04e202fc2231af9014602c807908d613d40a9820c8023019c02c8079012e004427a92af1d55004604b80b100ce016403c80111d563a7c74688210b9e351c02880df015e017c0568e9080bf0814058834b00ce36e401a80f880a302c41a580671b7200d406883c90452489c8dc81c91d22095c00983891afe3a540ac805d00a209c472540518aca15a446587c91dfa112474c4011812e02c41a58781031a15942b4801100be0d9402885510452171491391b903920e4c12b8013002a005c1c482cd26fa3c342d18ddf1e4a36947318d691df60f1402e841d01a205644658f190f921122028c781031a017c1b28011012e016403c85650ad2037c25880d501da033c0288efd03423c6404a8d68819f12c401d80ed01be02c41a580cf1e4a398c6b48efb24ae0f2406881a50126182495687c081db03b405840d58f02063402f8365012e3694067c0b100b201e435085cf019d017e008809700be037c25880f501a903e624a80f791861f0207ac1970162208406240d5847202c407a8da5012a03b46b4409582b200ec04a8f2501a20f24058834b0c12035410d8e431d0a068c1348e4c81ab3c949138efb24ae16d407b405f816208a413891b88023025c058834b00b201e476b8dc11dbe0f2406886a100221c4c25b85c0802303546c393891da60254058834b1b82025c76f88211a9a00d435080df015e003c30482050346017c00882790ff24d2417e82cb004a42da06ac0971dbe173c35080b100b201e43c0818d06ca033e9be82c9002e072419d8b7a812f02c41a585670aca033c8ee809709620bd46c385650ace02c41a580cf23ba025c25882f51dae034434983c901be16cc007803b01aa39440d28093021e1f94008860901f1043e2b285690c56058206ac5650ace02c41a580cf23ba025c25882f501aa3b3413885d081ab15942b380b10696033c8ee809709620bd49c48ed300763b5c06f85b3021e035407ccd4d01db089c8eb40d58aca159c058834b019e477404b80df0c12211c3e385650ace02c41a580cf23ba025c25882f501be39bc10b8080819f019c74682f51b71025e2e280b1045207240098389237215441a592270726033c17a8ed71a9a3b346c38ed10d26125c2dc805d07ba20f442488650b5a11e41e485650ad23bf41388ed31ca218ac04b8427103e06941f640cf816208a48dc82570aa20d2c91383930aca15a469a8dc51ada16e477e82711b9a36c404b84271ad502c603380b10f02064c0c687871d12033c76480d51d5e0bcc17a8df31b7a12c41d3831f26862f041b240d58162016403c80cf1d92035412580b10aca159c0338e8923ba3af40678ec90d260f242b480df001e16cc07680f91be612c424b8d83034e393c0d28efd04ea3ae42e8862b1d66224441e8850834f09bc96540f981da02c40678ec90aca016403c856305ee13446de40ed80b21d8c03c40d59be60bdc7968dbc819f02c40338e8900b201e40c9878705a202bc0e6831f2266033c17f87610b8e1a8402c8079096e1b4a067c0b100ce3a24350878703260b4405781cd063e0b2c00b82c90b9e46840678781031a22d2033c06705b60b6405882dd01da03546f984b11b7a016403c84c5027503b66ef8e1507521d0a06ac05900f2035438984b724bd0356258800d1ae1019e05880f905c6019c7578edf00b201e425b8dda80cf03e403380b105c63b24067c05900f21d84462406781f203b4158805900f2035407c82e101be003c17180cf034e1e2c0cb82b9044e208442d9227256e46bc7318efb0b223694742828301260f0c0218f071c863c3413d81ff00ce017a15cc0f900b201e415c82e101be0b8c6b48eb503e2) (ReplayFast.packedGroup 6 0x76e8e184410bc218720dbcc4f070e3092059c3af0166003a0d9cc37185a115c61a41b1818e1be4075813e834f05240d2c145005d068e7d290f7084643d20d0c5c92211067e043813d001a02d420381748333150c1d641978762045c006414b804a052c8e3850e832702e40064135964a2c8c2268134831b172429941778d1a3d62039c07300de00320b4c0e90d560eda0b0c2110bad056e2da85d927220a942ff41539a7a1d6469140fb81f6054c81e8499205d054e246848f206903ee639904081db030c08b833d24aa00341a680ed01f604f404e814e82770bdc7ed40718832105c31b850a800300040384139800205da091c001050d046e0008a28817b000405e410f800218b2083c0010ea503ee000831281f300048da40f78002093207ac00110a9036600080d881db000408d40e38002120a06fc0010941035e000902081ab000435140d380021a6a068c0010bcd033e0008cca819b000485240af8002048a055c0010995025e000858a812b00042fc407d8002213203cc0010d49019e0008ca280cb0004071406180024c3202fc00124910166000886a80af0004385405580020f02028c001239100d600091ea802300048db400f80021e3a006c0010331002e191858f04263422004cb1b16322b645918b070ac22c82001cab70ca900060008003001229d46d440099a5e000400485510019000e0008009012e000c216803f002216f453a83db108e1fcc9d382b680130004697812d1ad9000600580010802002402c4001812e00242b48d2f00022e3c001800b1e323c3420f84351951002e16880008013000c04b80090016107c781800f0365002e04b85b90086127c1ee883f10c220f442487b10ad234bc0008b8f00a207c400184510022159402a800f1d2a3bf42df81b3006a056c21c800b1c4206b431985e506ee1a4463d86f50c3219c422e40558f6215a46978001171e014400185670aca0ac48ee8f011dfa06cc21c8e3700d6017c75e8e7b040e15447044035800611442b385650366207c0ad843506d5003e02b80968013025c2dc8008801700d472f40019e060002004c0111239000604b804301be01e420488470fa601440f883d31a5e019c00091f70b1a095c05540018002037c02881691a42000c04b804301be01e4204883f10c2210c451883d10921ec42da800f00a2004402a80af019a10d470a83f3033e0024005806500c231ec35f840d01f617f4160845a8003000c04b804301be01e420488470fb620f43d8800f00a200440fc8055019a10d400083f280cf025c02180df00f2102442387d300a207c403e80671c0501f6001809707a634bc0248a851cf216341828e5c80cf037c0018097008601e4204883f0f6a003c0334079812e000c216841f09fd019e2b68e7880b315942b48efd1e31014604b80430006016402880df0b6a209c91e83dc80a301640288097008601e41ec91cb0916019c09d8e1480f301e4697405980fa016203cc095045601e204ac003012e107c2b285691dfa380a03ec09500f3000c2b1856912dd016603e805900ce034202cc0cf00fa20fc3da883d101e0144001809701be003c2da86030cf237ac00180df0cf21bd4697801100b201e40698227043a3a1473581db0eba13d44498e7b01ae399a069c5690ac60e3c00140cf907e1ed404b80cf01be003c91740cf80fa34bc06780d104562cd2068c05105a23852067c07d00a2019c3888e1480fb034403380d1019e01f441e80510f62000c69785650ad23bf470184350872378c1128b2a81a3014441f87b5019e01f404b85b90006037c0078e9d245e1bec6f5883d109234bc02480030aca15a477e8e791cd610d4113881f150a391a067cda11a5d01f604b85b9107e1ed402880031bfe019c06f800f0c0619e473b40679a5e08ac58c40518ad2159402c80791dfa004404b80030bae06c4245849f083e334478c4003812e0f4c697805900f2158c2b380cf01a2000c276812d091612dc25180508007016403c85630ace13b425b84a300fa019c0018095811e34ba033c09700223af472b8ec88007025c03e85630ace13b402c8079096e128c008800301be16d448e80951e49000e69785630ace04b4276848b00b201e425b84a30006064c3c385c500cd01f669785630ace04b4276848b00b201e425b84a30006064c3c3856f1b7a171411580678776034a001c0970022019c001807d1b5207c42eb4067812e00446cc8d7100ce35b203ec0030ade1a2c30f4003812e004403e8097007e00442de8be9123a000c76b815105a5034e18f8c7081a304c469740cf9a5e016403c84e9025a3592058c06b044a4b5204bc7cd012d02b60ac826b036d025e04b80110ad230b42b28c33080630aa04bcf031dcd025600887790f0e180406f40818b3a165430d407d9c2a395c70440678b7a247202bc5b9020d01460088dcf1e3a3c6c74b8eea806b4abc725401180a20044058803504ea210406f80670696174469583931d6a07c402b8609113a1f02033c035016200443f181970f160a542e582752342005485b884101be003c2e8858d03b615a42b28efd012a019c77d8e730c0a3b9c72a85b30d260f2412e87fe80a300d400882750ba2172c8d0801300b201e43b18d530e3201f43288623016221043f181db0346037c695805706960b5404a80671ad235540288d510d26)) (q (ReplayFast.packedGroup 6 0x17400341bb84ae001c10d858682b701dc0ad41699f7e097486541619f920974868415b9f820974866414d89761c72083c10f020e194209bca4b02e5035612d82691f1e3e7c79a8f9b0143275c14d83648133423c12e8f90811b3d6c12e8f3680ff01fc12d82691f2d02260e6804b00f20c54087837680ff3ecc12e90c680bb172c1274055876a0b9c60d401f803e0a42019c77d0ee61c72018c2271ff5001e00380990766006412b83930c6601fc01986710bde49b4345808d06d601547c28f8d0b66017479982171b2200c401c838e80bb001c03f80330d160dac12b801901320ecc1c9863324da023402a8f8d0b6617bc7c285d91f0219c413c805d03e208843018f7f11420ed440682ae80bb001c03f803300aa1a2c1b58f8102623dfc10a83b516190156003807f00661a2c1b58257003202641d983930c6649b404685ef0ce209a483a907d0b6601549cd939d00623d3410b8d9080ab001c03f80330d160dac04c85ef04d241d42ec84650ce20e4c83980d5007e31fc15183a68067026405c80c504ae026400383930c6602e404480331f0219342e38f8d1a4a08847bf83b505d2306a019c257000e0e4c31985150032026405c808900aa0dac134805d1e9a085c839803320ea095c00383930c6601fc1348e270c9a17247178cb3054e31fa044ce3d05290176003839301320a2c05c83b30032095c09b805d089e193c0509233179605346928471248a0384044405d800e09a404c8393026e41d4145939d20e600fc2da80b90c66095c06a83db107e1ed40ad8d250032077c110805d155104de05c92e5004101fe907809880bb0ecc2e3850705c2192a02ac5bf0c660152019c5b507a600cc02e807f177e1efc71787b109e6036a06ac0db1c5d02362e3818d0ca1011689182f7203d001e04c808d24da02640468665050e18cc13382650766006412b80070b7e1a242f2837701a601e406a8fcb1f623f1c328873f07e201443b286ed05763cdc01b820913a2124c24b8fbf1c563de2020c6890b7e18cc2f2837700f20aec11292550c39001e0468671050e18cc133826501320ecc00c82571f92082c00385ef1f8204dc320818d1f9616dc72d889f114221143f980411ef20f947df804507ba06ec16184931f623ecc0b48fc6826f16dc1058671026e19447df85c7008a058472d8fb311421fcc45482d9061a3ec2003c08d013209941338fc9050e18cc12b87b30196001c1108fb302c20b3a003c0cb04ca099c7e28099011a1ecc7e485b704160a1c3198257004230047e08e9d1136227c3d888450ca2036c2e48fc3000e3efa0c6c6410f4e04e43a882b082c3011410586710ca2171c7e586fb05864c1c2a241378b92194202ac0550c950236143863304ae2fb4046405587660a2c2f28054811b026405c82870c66095c171826504ce3f2404c80b9050e18cc00c82571a4a07740ef808d1e6e18a4326818d0a0e0b647df8fcb026e05847e084931b36135c7e3408d813202e469281df0b6e082c13382650032095c046822127363ecc7df80450c9e1cfc31485071f960bb437d82c310fe1fbc7e088a30d761b04349849f1f8e12147bc42e38c220a5202ac6170976015216cc5950b8e3f2c16c8fb085c31d5c06942d985ee1b547bc428781324ad404c824d84ae0932127c6c70c9909363638611257502665ef809905c2095c1c98633049e3a0414382d881330b8412b836b0726200400a809901964e6c12682691e663e0c10b8bdf052e19c4232823300ee0cec7c2424d85c20e4c12b8801002a4e6c2ae8f811c5e0b8a04cc25705c20e4c400809d0132131c1c4824c874f16d44924393879a096c1348f7a871f4e6c7c14389824a00321b5d07b04d23e2a1b2c05b0bb6085c01c85b51d250d2e2c881ee8677017401c85b51b1d0c4e2ed85b51b0a209a182c68b01950c0600b8204850f1a0c40086330c4e027414342e184ca0f2c12b880101324b9414b42cf83423efa15bc1eb0bda01f46a9424d859e093412b80cb05c20ada17fcb7d088d0b8e63f829917c90b86127868b045e2b8216dc683050d0b6652c8ae0849f179400c88010c6616fc00e809d049e0ddc832873506c50b5604c82d3813a0a92168c2ef20f9093612683cd049a0f2a167c08f052d0936132825b04d209347bd42c18b7e095c15cce070c2d0ade76e829684f7017c0f740078b6a107c21a800707b5093600c82571002131c319809d049e0adc126827b052e185411886511aa6033c2e386e902c509ee3d587310c8212ec00780510cc21302126c2570aba0adc2c18633049e200404e826504d23e1c263824d076a006418d8297050e08c403b8f8504f6199c7c4868d0ca20184398805f07e909ee13d8c8a856f095c319824f1002007457082b705721cc43d2864d0b22184c1468231019a07ba15cc2570c9d0ade12b863304d209341da8265056e09ec32642b797c20a6c65342b180be0dda152c12700190a1e00c860d0b7e1a24030837684f716fc2e38f8b0df63e32126c24d04ca09a47bf426f880e05ca12cc0b5005f0374017424da0d2099c7d9424b85d60bbc830423f9a262d845b2832d187102563aa80948457416c7d4826b21d9089e17582ef211508761ce8dc684331e0c28640418b7601049114213a0da437c0f990a0842307ec103904a841b4b8412c905b04c242f2102c0790595) (ReplayFast.packedGroup 6 0x437408a83132121028e0088039000e095c051865f0cca1a147168f59018e068418a87fb038908364058b0e8147095c00880a30d1e1e9c6a98f590df20d4c01c80070342031c0c99031016a4b6418a8be3038b083418b83731631028e1a982570186028c2cc8641011603de16d82a48147095c1a9808b018603dc32881d718b218c405182db001903de1a9868d273a030c12b8465010e0a2c0078039000e18ec3b1825d004e023419480f6804f009c0e240f7807200441a9846508ce030c07b8c71026209b207bc08b04ae08e407b811504a102ce25d80b286cb2f9458c81d918b50d5e82d909503ea437a008c68b171a004434185bf04ae0a2c07c40118d162e34344803900210d5646b8132824b209c216845e81ef06b40438125001a03dc04e81a485b7021c09e81a7073d0a6e617935085232c346028b22850b30d460d8ce7179909ae66e8b19161a2c8c2d28b2884a3001c5748b0d16462c6c56c837d050903461d7835905b500ce01986e701a1077e2c88c68813331c45868b19165216bc5914061813a094c12881450cca0a4201cc26b00720a6c065403984d61a14346808f013200e412b8a4b00c23c2c1c58173246a2e22030ca4b04d6172c01c80990032095c78591a1026e00545c490b700c202e493681df0a650cee0f182c080734be413580990ce207c400384651022439c34590f10b6a0cec87480772126176c0478f5f0072016c749433b83e20cec0478f5e84d7095c0478c5d1496303c04c81850c664b940c98e8084c71f741c28cc119b108ae003822a830b001c1aa818504d6098c8274185800e06121a9c257098e0d4a1aac00717710b0631d8641077209e2145c7550c5e19420b0cc81191a321c63f8c6b02c232120e2cbe31b6e27620b2c00302c9026616092b504ae023c97280cb149621bc60780b70d161a341aa8f230b964bc48d08339002e0264102828b073607141b34355846608dc19c832886a7001c7228bf91af10ca60e6804b03de15dc13d4317834610b420f8fa685874b9405b80b5035208d49788077009a0404203865319790b0612b808f25ca317405c8314825732b465b8c2b18fe32d40958cb0844f31fc1478cb0806300c411382ed20710a66046831c8437023497140ab89de32f204ad25320220b0a003c0ab04ae001c04a821b15c1025605580950172296214bc09d04a5086e3638bec8023095c0084095800e0a5a008c5bf185e187404a8650800f086c09792e5016a0b0414c80b70436101c05d80b9011e303c055800704ae0e8c1cc8731062e08bc2f285bf05fe004218bc5c52611086e16092f1067e086a161c5e5019d0b06047830501550ae62df82b884370b040554035875e003c01a821a815702ac1614315900201fc26380b5001902ae04780aa861f107c7ef429b84ae3d5a14cc37505360a62171d27b0e3a1ba40f742e180ca122216dc00d01c2081214cc3750532273a16cc73b16250b3e087873c8273171c09c86d28547171c259864a852b034c9a5424d8b4e1664325421f8a121cf20e2cd530c5e19442e58233019e0d5c1d09214820f04bc0ba40ab85460934055800704ae032c525886f181e031434680b50ffa0b3c2e5828b043e07148d08651020e005c317829506ce0e6a14ac29504090b3e05582970156001c5258c0f18ba025c15180cb0d1a095c1198237067207bc2bb828c849b0934161c0ab052d09361518a4b04ae001c055886f049a06a479185cb078e468400a80170ffa0e8c1cc80990c76023403e424d8546032c3468a4b015608cc11b81cd0096001c12b83a30eaa093414642b18ee60dba157c237046a172c6b142a780e6079a151c0ab17bd0936003825704990a5618a830f046909363aa875b04990a3602f80ce85171d8c10f42878dbe2332126c1cd00960c4418d800e815702ac95a80ab049909e6046800e803f007400f426980020fe2133c13d054909962ab855309461cda0bbcb0d197e2c8a066c7a5019902ae97b800702ee1d6c3aa825700fe0994320827906ea18cc1d98665001e02341d980ab24d909961d98c310b220a3405c8193052a065c698425d84f20dd41d9800f052a02342f681ec82ef095c003807f25ee0e6c1aa864f1aa619941d980b924da003403981ed062e05dc007425b8cca09e41ba83b30f5612ec007424f893603ea112c0fb093e496210fc189265d086e39a8376803f004c00f41dd9836321c64285171d0d05a66108c4b189216bc61e41618a5a17a20adc003188903565588d151a523462050c065248502661cc83a30eb60814846408d8dde1bb41bb407f86a602740ab405d8eaa1d6c007405585a60942024c5cb0d8e1942003c0070092095c9674049800e015412b85cb2342012402e830517bd015602e800704ae172c8d08015216e01242e881f100aa05a404681610142026403f86710196119419d815a80ff01745ef405580ba001c12b85cb2342005485b80491e16174412d82691eea035410d805500fd06ee62883291915017600382570b96468400a805d043e0974127805d84ae001c2e591a1009206ec02e8f0b044a095c00385cb2342005402481bb046a077c02e86651e160064319815706ee07743dd425da3e246ec319815703120b6a127c00704ae172c8d0821f0376012478592ef1dfe0a520eec68d03b9089697792a483bb494c030405d84ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1eac06481db011e08d411b81c71816078480881cb05c5071e06481db022606360478235046e354c02481c6822718541108da3031a044a110c7a704421a3a0c6c1cd00961e9c320863b031a0532110c6610aaa16042604209818600320efd097046d071e0f7806b055d044e1188f5704690326008832303b60324228846508ce0ce419f81df039a088408982091e7e071a104cb7317862e6c5c18bc515121b7c1c0830a83ef1e9c0e6804b03560cea064c1df039a012c0f481db0442088c19c80c926520ac405c827b0fd2033a0f4c1cd009601ac994807280bf07340258b5b25aa0ac402f41df83be0c8c02c801103e2114423381e915860ce4089cbaf17222d9c5d58b7917461b7c5ac8d0b148a2e9c2a581050226257a0f4c33f1585077e9368323002207a40f8845108ca119c0ef83391756071e0e38b77173e2d945d08b930dbe3a9c79e8d16838f2ec465f930106d20e040e38883169a2dac5b485a110ae2dc20efc46700b2004455d8ad115822b2c1c081de83e34be40ed41e9867e076a0efc059002211442d78ac483b7004402c8ac2838f299c5ba837116c506761bd819c80fb114c14740619bca00fc9ae405983e2016403081c7041207dc03e85e51496039e2ba8073032607aa03ec059038e07c4030820900fa004407381db04a5039e07390571e9607f4823406180b207c403081c70016077c46b901083bf07c402c8f3f03d2077c0f341c780b23cfc1918011038e11442338bab16aa2e440ecc29d051d071e02c80ca80fb016479f807d0c16071c0f8868b16b501f602c81f103b201f400541d983b2016479f41d9867a0c8c2758059010a00440ec41c780c21a2c0e34209a3fe317498240e781ce0ad410482071ea9071e008829b00c2183c2758059010a07c40e3830685371c6c03041d996aa2e4414e829a80c301640308cdc80fb31741aa406183e24b3a02cc1f1010e0d5c3d3805903b206ac9b482510bca0b0434e405986ae1e9c0f882dd03564da4128868f0186190431d813100b201f409382a505b6018202cc1ab0efa023402c435783e207649b481ab0116021c1ab811706f24ad405c8193013a08ac0ab437983b207c46a992d886e70cd415b8b9e86af0764093806183e24da4045808703da079c2cd92b500c2064a0ecc13103b107ce73481f31be10766936801103b207c416e81db8b7e076a198d06b03e6427a195c35105910c1e714821083b32de45aa81d91721084e04f84168423084c108835685bb07c48fb83728283050c0a040678746019c1cd42d39e82305c280854c859f1b7c40e88bb060e0b7437f42b786620cdc61c429b97562d545bc8ba523de073c14d414183160d840a082ce83f307e48349049040641ea0fcc1f9041e07d4856406580ca121a0a2c145086d0a6e8fc907684ff065c1a78f4283ef012c0fb820103ea34da131c197013e10da129ce31173e0cac5c2422b875e069a0fbc04b1a9207dc6f84055972230145d540418096017a01ccb91197e2eaa008c25700724b3c008403da2d248ac7ea4011807a095c00881850c6638ca01ec011030a18cc1a980190072095c01e87a70c82010401e86410f4e00440c2863306a600e412b83850d0a030c02a806b04561cc412e82b684570b4c0ab4055802206141a9803d0f4e0e14061863304ae49b402a403d802206143198353003200e412b803d0d1616fc14d403d8022061431983530032095c01e8685018608ac169801f04a6022c0d3422b9d02015201ec011045600f40c283850f5a40c4131403d802206143198353003200e412b827f0f4e190401e80418d16010201ec007002209fc9ce90e70f4e41647d1803d030a0d4c33890f1070a1144232846701b643ac213838921d217641bc43898186119431982570bde1edc75443858c66095c949935085371a24020c683008249b431380b3053509fe008800720b23e8c01e81850c6600e412b86710ca217242df90e721e209fc115846508ce473c06d90e921d617642138379874e31fc658820f197d09fe0038fa320b210b413f42db894a0a62135cb29164614c451841f9a13a07e489041a7834e0a920bcc01902f205ec02384ce8433062c10c425b86f22972120c4df2181075e12082db1f0503de20f8fe081470064043808b025a01ea013c10d124d006e5848b3f162217545a24011814613ac12b80271aa600441b48039000e006c228835301ee031405b80b903d609aa07bc1d70116030c07b401b819600440518257004e1bdc0eb81310f56196c00d85c70e390336217842108563f3a013c0cd0ebe028c3d58011004e196c7084027a73a1d543b186410c76028c3d5800708ca1a141a9800f004e12ea066c755014621bc06686410c76096c3d580110072303c00786e5097607a466e891e862b137496940a3870a0c5405180110072114423380c50172095c6a980b703d633741b4800705210c5618a83858146032a1bec36f19f233b428f8aa286df2ab4295432983aa2c6218ac76326b61d54320863b0f4e028c00883690d0a0ca41d8800f011a06ac66e8314865311443b1935b0146004401c832886d72d1c2918a368653001c1a083290017002c686432986d20a4218ac039000e1144148431395d62b945768af515a6158457940d581aa327a16dc2411e890a2e7a7913b085a3eea128c6651c5907167d090df21c6) (ReplayFast.packedGroup 6 0x4a9c9b38115003e00e41c88369254e4d9c1d780130c7a190c62c80a708ca1a1401980fd006a020c495815b123500d63d584bb006900ce3d580331d52136c09c40f395d228c45918b591619029e01c864300c31eac009865b05621be4347871d06ce48a416282ca803f007c06584510026018463880390c8603cc13a8271240e4ad409b87d7014d03ce01c863d003e032c22880610026002c02c836904ee031479f80b504a9007e0308c71003d0166638817d197e044a00fd1d70072190c31e8061002603cc1ce801904ee4e7402c83b30cca02e4936801f18ae49343a080db02521a3412e8127069a485a094c1d503950166079839d00b103ce01c812926ce094492692b5241e04b42ce85ed01e504a603091d7002604540be8087011604b4089812908660da403d4129988a32fc28884510d0d044e58a8af9160a2c5c0c18ae681e709cc346814102e502a61b28c7e814f029c02fcd2d1e71016601c939d0c7a0184009805908a2017c053c1130131017e9b380a700be11ba02cd36700c2004c5c686f9054a40c43fd805903aa022202fc3fd00be14bc2988cb680b3028c053846f00b228fc094405988a6290c02c90dd085602a2053d09d21b607fc89040a3a27a19dc86f4091807218f40098671022a02240ea84190e8200840e2408995fa0832030c0390c8618f43d5801303b2119434280610352475c0e484bb029a292c6078015001e04e40698419011101860ec868508ca00e4321863d0f56004c008839d003209dc25d814d01b601845258c0f001e04e40698089896e129c10f4061807218f400987ab0c860764008839d00320534159846504ee036c274812d0aae04e40ed821901120df2008c0390c8618f43d580130022292c607800b00c20534489891512360c942cb406183d204e2008c1510072190c31e87ab002600449ce84e9025a028c0938c59038e4d9c08a81f102723afc88d818b0096001403080f30b561a840758853007e10dc04880a70fa21fc40dc8df11c1e37946f4853b1bd907c648f814c83d312dc25f817483b31eac00980392526196c15880cb171a1c748eb81d9073a371c16a827683b31be406580390c7a031c09687fb02ea12dc2558bbc802700e43228012839730ac65a8c75196e060c62d417d96022d2c57a8b4903062c2a009c01308ce4a72009c12f0262076409b8013064605f419f819882fb04c409781d9026e004c1a0817d0e2a326c0e541d98262292c60780cb00723cfc8188013064618f413a868b0d1a076419f8233035601dc14680cf020e0e440cc41078b3a1df40988a4b073a485c08381090a0232f20ecc13101961a2c5258c0f1e7e004c1538cdd1645073e07e8034838f073c01c419999b230d466b86b3038d042601c8391018a1cf40cc8543021205d20e5ccd9152a30d44388cc4838f336454a8cb1190e14e41a140d58356337449540138072191400981cb0ad60c8c01c863d038e07a40f8845108ca1a2c342868d026203140978f3f181e292c3fd829503b20994340800303ee09c4408835f23ca021426480d502d20814541876d194108160368cbe82d305a40368c2083ef000c13b823304720734146835b03c20d1c23a907883c3000c61c8b991106200c42b887503c107660ec81df87fa17340ef41f1a5f2004a0f4c1cb026204bc09b41e183d207c469481e1183d07c66218c47189a20ec5e841e994a20a2453141e1983a30a41a48c2283bf32341c68c1a83b703cc76c8dd5075e10420e5c013039608b418241d9997e323460d8c7f0a5a3a1c64541cb86d20c8c0ec80cb08a232fc5258c0f002600e43218c5904ea1a3495a8233051a1c7c0e540c9991a294c0648a7e83b3023c00941cf84e64ad20e5cc8d18fe14b406441c7867e004a030c7cb0fd606e40308d6e802700e43228012831b2fbc0e78c5e82f7027412a412998da29fc1bd8c9880bf017c1fe8c8d06f631aa042d259044a45bc07d401380260d02029c35b04ed004e009871b00320da40d481ab064604c466e89351236032c22885af1245004e38d8323253a04c4029812f0e1a138c274846508a21eac2b580390d0a190c13a82710392021464d92b5181e292c00980170fae003c1fc820501fa0d7c27b800302520ff42e680a51e623e4c0fe8a2e825315ac6d6816080a704c494e84650ad600e431e86850c8612ec27184e925a6014c094414794be306c1c38c3a82531eac01c8c0f018a292c79f82a7016a02dc1fc80fd006a0872029c4e909c604bc09487ab007203144428c0f1496014c08d800f020e04fc15681470a99044e2e68a2e81e314b4078852f14ae076451c407d98fe01f411340f18a5a14bc54540c98f2a493c7534089800a29bc0794085993605ea01ec03d24560c3a03ec43d1631017e6d683e900b30ff414e8a768073076c01c80c900220164089807c80b3016401c801100be01f65c88baf06662d9a02fc1db0192023c37492550c2a13a40b186a103bd01660ed80390192004402c8113047d016601c8011047e03240ed8615031901260f4805f0cca07948cb8088807300e434581f08073012400881db011e032411a80cb08ce016422881cd010a2e445d78ba317562e9401c93010f3a01f444380f103ee2de41678b668093076c04780c9046e172c0248d53038e4c2480841c7811e0aba02cc01100b2071c30a8ac2838f)) (q (ReplayFast.packedGroup 6 0x57462a832f193d0026018902280030004004811d10de023c00084eb00020c0c03484670012047466f865f0ff6068432d8f670262470c638806080130004275800108ce032c04780090072190c30e85e1050200049ad8467171a3d64028812d09c2022c27382ad0361002601c86430c3a178400084670f5a4a7c7b380b10c7a4d6c5c68f59011201440968009002615441df81a1059603a427382d715ba2bf400f8b50801304c418f40018022000492a8033018a02d405b8a4b0012003c00ac01904dd003e0048011007218f40198c5d0002190c01e80cb0d1a21bc322846508a2292c00b80dd07620da413a8391002a0c8400781ab01ce01dc083401586460c440468cdd0029002601980cb0d1a21bc01c864500220ec431e8c5d0002190c01e829508ca031405a8a4b0326114406e80470efa0c840e68009064604bc016804904e20d7c0ef40499b8e09dc1a3873b047207840db8a68805b1c7c191807d033232fc01680c880130c8c1b48273073a0b64004807c808f0ec4007808d035a4e3c00c4009810604a40b2815b001232ec2018cce807b0a640d58318806700e4321863d0022000401981ab02623d0a019c131043500b6078852f0a5a114c5554025803a46047f3842722d10076066803c802f0c1434580168037006c00e8333056e2cd200ecb0f066a325a00dcaeb056e307200bc0dd1eb20004008801701624c2c933401781ba00e4321925d24d9002666c8797050a321c65d8beb152a4c3c23e82fa800712441279172800340c400880010d164a740294001802200e432181af0c7a023432280dd076200043d58441067a007401980488003004408b80390c8606bc31e808d0c8a03741d88009002e1a343428079001e118409b80012386079409c835b06ba09dc1048090800300e400880dd0c86002400b868d035e18f404683b10d0a003c09b807908c211440238645064e045c191830d24da17c407a8139000208241ad8ddd07f209dc2a98315240e135c26e800300da154c0b2814a8007154c0168a6d0006021200bc117035e0ec437c83a50196064c01282bf256e371a004c0390c8a0c9c00881170c8606bc31e808d01ba0ec417e827500121a343428079001e11841a783510ba608241ce91e326e2037c39e8f3b1d9e042409980170a223784191830d19ba006c8008d4300b61d149a44009807209cc95a86450022045c31e81af01ba0ec437c83a501960ac404481a101d20afc287839d033e153409884dd0012025c15b8160812f075409540538072190c0d7863d011a0ec434186890d1601e47ac84610bca0c7a023c1af00220ec402986f91eb2032c0638173012e011c12c40538072190c00881af0c7a023432280dd07621a343428079001e05040b9920700a64dc20a6c20b227901b6036900105a607fc2c4406d82d201b4650838d1505052e7b490ef042e456a09cd1e30e7a0b340a580170392371a09bcbe31dfa00948e341299916077464641139e2e11ca06ec011076200e408b808f067216a4099863d0c86023410d87cf01ba078c1d2846110de1a3403c40fd83760c944a24011802203f4047830481fb004497b80110026044c07e8235046e292c0658c0f08ca1a34161877d0519044e01c86450022004c30a80391b4617d40b180fd0196303c01940fd811e0042072cb4315fe2c42008c0390c8a004206ac241001902ce072800c814f012c10081fb1a8102660258e6903fa3522041c26b164636b458640118022020c182409198ba481c0994083812231c40088083003200e431e86830d161a240488b8d14b6190c15d926d0026182c053846d016603e4388858300f213dc2a8809920c60c4a068c04b03ea07ec6f440a983e6012a041c09118e200e400980110c7a190c341868901220aec936868b04ea296c05385830132020c5c680a90739020e04180b28153182c01c86430c7a0aec9368391010613ec02884f70011026610880990151029e34580390c7a022204cc1d7040e0c5a048c0110d1600e452d863d057649b4009806101131fec063401f94b60aec00f80a903aa05fc145406183aa02a200fc33121b9000e001836a802b035465f891a802300540658a4b0072007c1d7864310de1a34008827504e20d7c18081c8802300446388011002a004c00580cb0072007c34686430c7a0ebc041814d006713a409c4011802a004c00580cb08a2004400c80d51c3a246a008c011002a004c00580cb0072114462e801f006609dc12480c5026602dc20380f3011100ce00880150026002c065845106d20262008c0150196004c0058451002200ca01aca3116520e1c586403381e6083200ac01f002a475c638801300724a9c9b381150c8618f43d58083029a00cc0538c5900c100ce01c86430c7a12ec1d784650d0a00cc2f880348107244c48a8325123500568eb8014803b1eac38e40158106004c01c801f254e4d9c08a83af002a09dc00e80c30d0a1a3414a80d120c62ba200ec01f0072005413b82490032020c9539367273a101404840158072020c009801f254e4d9c08a8369002a114404c40158072190c62c801f0722020c9539367075e0ac437c8367035e4e740488015003a02d40d34083802600e400f92a726ce0ebc3d58083003218f432184bb029a029c23286850066073a053c01905621be426986a106c5020e009801f0072) (ReplayFast.packedGroup 6 0x244a0dbc1a9037106c611981ab037106b666d8a97169e33520d3c4e70299068e57a8a2d03462bc20a6c001039104260d580b3022a03d448940a7a73a0532004c0a7001204220d2cf43054200f204ec3b1032e021404e417798e205da0a6c19d18ba12f4099409d813a05320cec19d2539068e36e8c12830306041478106833b139c09880010fcd060666b85fd19a900a60cd802882c7060459041459ae60512085c04b1bd239946d9810b1cfd05260479367249a01ac020859b052d05160d791dd08f6236c21b412182920512034c19b00d101fe03f8ebe81e3171c078411b80f618a477f86f300b903c631486d0819f1d8c7a040c9819e032206fc11b01e2037a08dd10d20b6083c86f40f786be07440d240cf81ee068a058c1f9019d024604883d6805b1b143a8875700590256058809481db152c0db402f835e00ba06bc0ed0881025671c8094819b29946108383038d01163808c0d04b62d92008c011019a01141688ff8808b0ba41738ffc80230114008907105ea3fda046c63f0c8e023427c40cf82c641a2066c2eb05ca0bb481540c1847a0332037cc57133e01ba05fd2d3004502960ce81bd210a16cc8414079a1fa21e482f4057998e17f466440238262008a029ccb1196632d463f8b19055632a201bc47104d1009679480bf01820fe2011c0250e36008c0128ae3004a08a40e487a90b7e303c79f8a4f018a02d40298755006d014e2df80191b8e014c39880568047057c01140378e36035a012c1c9004a00dc3af8078806f00940e481e1039200942e384e70f521d742bf84eb08c63cfc60781d6806b00d45468cab0a3e32ba01ac0351986148c54840358a3614d45494025804a09d41b481c906463cfc06280cb149e02d42288be3006a2f6401b81bb19ba069c58c403786d21d8c1cb8db7036100d606280b71496303c19c82330242033c0f785ed00b900960e482571e7e03140658a4f149602dc05a801517c600945ec80a51d42046c41581bb07f6337401a8036823700940e480c5019602dc05a8a4b002a293c5f18f3f17b20294750811a814b15e4052411b8f52032c79f8dc70e623562012c1c9018a02dc05a84e7149e2f8c52580150196114479f833f0236009450781ad0361046e00c81c9039e06fc0dc82710672293c06280b517c6292c62e80cb1e7e303c27387a91b2e48d408d812f01d613842bc8ab90ec9073e19c80c5016a02dc79f8c0f1b8e08cc06787a90e62073a03cc07901d2139491041e180f229ac3198277212e139491241ad835a452a0ddc0c5016e06ea067c1cd0096292c06741dda5462f2c4cf40a59b6e029454641db89223ada0ecc5350a4e2a5204ccc770132116465241d78eae060e02186d081e703cc58c414386de060c0a14037a0b23d7c01b905921e23d7c20790e8839f08cc19c827a839705d405d87f683931f9c06541c7984232fc62440bd817a0af47f641c5831205ca0b4cdb702d106ee41581ea819f20ac06741b9827e031204dc09b17c501be69181e71a3e01bc22741b7820a0e520d8ccb318fe2a344398be4805b00b427c41ad97ee3f2a02bc05701ad069e5928b0d0b622c6a0d1d16508463f5a0d0c0190c8e0ee43b2419d837a16ec2db917882370b1c08d82c9010a11145be41998a6e45720a1c36f02860df20c9d1751fde109c8c4418386fa146c29a8ab481ab18c422180d482b7056c45240e5880e04ca007c00f01c905fe63f8cb5066630aa0becf4300b1051e5868b2715f62ca45188287163903f607e8c3918120cb460d4025804a051a0b6cac1180a2b2a0b4cb31161e28cc597851907d105760ae8b0d15d20ccc59341678b86013a0b2c2531579053e03b814e82c721e488f408d811a07948e141619d760a420aec2b719160cd460d415b856e0dcc5b2415195962b345638a2b0cfe2b220a7cd7507ee11fc2f5831e829b0d640a7407380e64b52022c04520d1052e04282cc8273154c17084c8804b0094646838d14f901fe2d1807e820f322c2fe8c88804b0e041bf8a9a803b00740128139020d050e0b68aae8283137c10940f7885a03da09dc7570ea2033209cc4311e8d04de0b7800c8167001c05940fb800228ea070c1af099d02ce1ba890d053e2582042c0e10165000e04280fb093a000a09ac7890ef61c72095c14302550426572810915e90376895816701ba10947db412b8a8605d2094cac3175e17f45d6411d80d62cea07ac0f520ae402c17b90e481a730e457485fd186d010e5be80d2807f0c6c95d8b5c807700ec021803f1eed042657b819d1459041e7e8842922bd03d61258ff305da4062078c215040e4222064d16b0192460a074c43b14d5039e87b905b221e04ec80940df829a41b206ed12b1f6903460568022819b0ec413c40c9884e3fa2056c59b0b26186a054c8191681029e228813481332e2c6584097951e2a52048c7070e1e043c53540898d5a091a041c35300ba061203fc5950c9500ee7d2803b201d01f658c8cb50bfa32ca03dc5911c0d01ae9b4806b26ce02e414940798b460d12036c2f1015901a622a855a80c3006403d401d88a2007202dc00706d9014e34182fe80a3029c04c404981a202a2023c6a9065501061d9819280731ea429e403384e601fa016c1cd0081007e24b8244802f402c86e905702764392009c317034644142138fa880230bc41799028801f))) (q (q (ReplayFast.packedGroup 6 0xfe0d4811512190086047808b0356008405c813f227e4d9c53c81688043023c9b481ab010e0d3401f81ed18ae16742f6802109b100fe0479369035600248e6806b010a098c22540338016023c8fb80010016023c30f8131022a001c01580bb00a900ae06380058016023c8fb8004804300241a68064803b060487140058016030c228812d0262023c04580870012000400e93850c3e1c4404084e309d6008400281ab26d20aec11580d7014200fc60b802a800b1144047800901f600cc1d78db3000a3a0c24f802a806703d406180090142305c5b64021811e0004040861f00124e140618451000e0d4c07a80a1182e008422085bf0a8d0086577840b0199007600580c308a204b40938131011e022c04380090042138c275803300b606ac9b4822b069a052406b803f00564c9c00e403f800200fa02dc0c3022a03ec4868ac1159228ac565822b157d00ce0058021024e0d4c1048033035604840a480d707320612019c00b06a64e740108131000204541e881270412001c27584e301861144096808f001204841a68033003b153c0a1801c80672cfc588805b161100860058131011e0084019806903564da4000808f00124c9c2bc8a4f024e022c04382090242050403c831b16ba4aec16a815680f336dc5d14069822a2b0a019c00b0012030c010932709c2293c2bc8131025a049c047808b010e00040038353041201a408a81ab069a05040718db719ea01f465581db222900860058131011e00cc010936900d900860058001011e00cc094800909da049c098806d0412030c0478009035604841a681490a9e050c0358021222901b60008129001200c407d816521c500ce005812706a60824003800909da030c0988033035604841a681490a9e050c8e68fad20ba027413090be8067002c00384510262023c019406b84864732034cb19161a3aec5188b1b00d22c9202acec102c100767a0825f0611002e005800d89d60532005c0c501763174000801d0c3e00341aa800b14622c6c5928b0d1d762b0c0348b18801b053427080cb0af2000400e861f025e4b3c06280bb016e02e405a8a4b00120004969800d0c9e18a403d8be31b2e07ac2408cdd00062c7200ecc5d029a00740998f0b00020ae411b401d818a02ec27080cb0af215f405c8c0f0012000419c801d03520154327862900f6172c08d87650e5a0dda02ac04301dd007600082b9016e02e4000801c808b19bc08840378a0a106a015ca49005500c66ba844109d900b65c4805480572eec6028b96801b002400080f08013002401581a7010e041404580610256067404780a70002139c274861f001a1be406392bd0ed602d404c841700a612dc06481d501a609d4018400d8002069c04784e90c3e049c27380090056021c082808b00c20da444280ed033a1144061800d027a03840d5810d02f900360cb800d18e201640258ec303fe39a2015c009000200ac37c802d0ed5009601281dc8057069c06180870012041404580610256137404780a70916000427481270c3e00dc0d4802b035e16ac059810b091204dc264875f049900de0d380870012041404580610002474c2af402d8a96193a00ec23300f607ba008c237045e17948264009814e122c000819d00120064008818f016a02dc05c80bb020204cc9c9808b018610dc27384e9005a08f40b482bf23ae371c400801d030a011496c85c7064e166c09d402d800200440c7819d0012006405b80b502024e4c27481330186022c05c80a709164d9c00e82570c3e31c48eb803701620454586837f1461007630f880116ba070c0c28115025201e2008c01d018a022c0048019011e021c1158127025a13a427384dd033a029c00091d7018e09dc228863300220ec40cb834d05aa05ec11d808d269604e2008cc7100d6004471a80110c3e00645c381df150200b408a406b8c3e30e406990e3204e3ef489081a302b223741548a5c808b000430f8011014a30e406980370366422486a8e1b22a640dc049806c806f187c06983aa803b0314047808b0386002400c80870456049c09684e909ce067400080c708a200dc1d8801d0022171c15186c50296086c36381a4803b187c0698045003a43c4003815a806f0004047861f029228ec019c11502c1007630f80d3008a4482004c4e7034e00cc0ce801d01aa02ec06180b9016a06540c78275011e022c04380a700021374274812d006e187c035823d047605a40d78145027e0afc91084c90ec6002406f8d07012e06cc19a80f5035a0a7c5f5876d17e10026000800882d30c6418e85ed16b5047e0d78a7b027d01ae000861f04e609d4035811506d202640bb40d5803a09d40d3808f006606740cb80c708a20da427482a5009205da00ec1a7011e00cc053800101aa0ec408b8197041211c4274864f0136014c3b1801c81ab069c047808700660da40ce800109d2049c30f804103ce2d748fb811501aa031c05a880118e209b456140d5a3ee1144104835302d900ce2738a4b0066030604791d68067292c0478001006613a430f403389d2292c0478189033a029c000811f006606ac2d58089021a244c13f92210b3d00ce00086f908d200cc9518451011e022c043818b0312061c090834d01aa0e743b1875b0eaa18fc32380c126ce31c408a80dd03a605a208fc08f00020e641d18121023e1d7c044810d0b3e) (ReplayFast.packedGroup 6 0x4b40028009264e0014043800301160184005800900021be40ba800f000e1d8403f4007801e002c0638005011e47dc00380bb017200045ae80f515d230dc61680df08aa30aa007c00300161be40ba80c7017602e40028087011601840048001001e487c38780431d8d003e002800704ae002c06380bb0172023c0008bd90182005c07380f502ba13ac0d9400b800a021c00180090186002c05780d902d605e2005c005273a00140438003011601840618007011e0024000800b23ee099c2d585730211002e00280870006022c0308003072e0014061808f0012000409382a5026e04f42cc85ab01121b4c7a08026800f04c4002c0cb0006002c08180ff001200140278599037100160058007018a02ec0024007800e002a006c003000205bc23887f68017000c00080c51496072a002c005000603fc0818001018a292c0dc80b5016e0054059810d124605c40174005800603fc0818004800f000c07f8103036e06c2002c003000215ec0dc400380062e34001920f000a007c09384eb0006002c00380010df211c404c800d002201cc2a88210801b026400d40058006483c00080070c3e000c00580050012008400f8127025a4c9c00e856b00320e94012800f002600342a040258002187c00840218002001c30f800300160014004801d0196049c096932700320e9401081470027031c05a808b0025008606380b50196049c5278009264e04b42a08039082e0084638800d8002002430f8019074a031c05a81690ec60032010d327065100760038003001600242768119003a007c01086f9006211c4063800100a631c404d81d4803f000c065401d80123bdc99381328023037c14180a31eda44341019094801b0afc006400f8002187c0659367001e2f647b290dd21c6402c7d090910b6a04940088107093e0554031818c802705a415f811f001b475c6e340038016001c0008451002613ac00680030766006c024855100924db409a40038002004c2758469001a030c09384e300061ab41a680248007000400984eb08d2003409384710186138c0038003223200aa001c001002613ac234800d024e002499380c3025a138c37a800b000e00641a680e30a9e050c001870f0e0e043c1de80910cd21d440914003800602a401d90fb21c2445488b9017222216d4177801e801b0034009401b97b200b2009c00b000e0024000861f00260ec408b801d010e022c09680c3264e0a9401484e108c615e400c822b069a0504071803f00362c645938b2516362c7c583803502c5006e30f801b1b6e08540c98a8707a9006600c8026805300740618013022e0ec40058007001213b401891cd03560d34035809d02a500760098001000e11440058005202246a40a684630af2053c00e8f3f17b200a4017c0c5013636da00ed0110002187c12b80091e7e2c645938a31163a2f6429a8f63222a440c87086fb0826445c94b905c802711440058007001200040198087024e04b40619327003a1384231857918e2004c01783b30d5a04741a680db01c600fa017cc710c3e079c5ec803d005243742188fa080272c6400980dd017a2f6200ec0090066030c0938001000e11440058469006e007458c8b2714622c9458e8afb16462b640ec802f0ae100fe30f80dd00fa451489a902705be450201ed14521c207fc851403787661ab4951933f069a2f2c0374019803202240da875f019d00ce00080070c3e002c019805118e2017c79f8a4b054d00ce0008007001600240198579163228c458e8c710a6a438479f8bd8806711440038c7101e5007630f8c7117b20072017c88f10720f7c586400f8c3e015c00780a921c500b65868a3105220dfc574402b815a1c2438b85df089e027c01b8360805332d45f2807d18fe32cc5468659066e00a2009cb1b161a28c45928657033622b2005c00b000900465188a990bfa2a5a005c009000202fa003c08f001a4b9405d80b9016e02d40c78005011e002400080070266002c77b8011009a00bc32992f9038202ec05c80b7016a06540c78189000215f42bc80710a12060c009815f007a00d407e80dd0055004e11a80710a120be40008035005636dc06e827504e2351407e80f70026078c0cc81a103bd00ae0bf893f21c10046000808f000e0042009ccc90666320a005c2f909da004402681c1005e194c8e6800b046a48e40af80aa801707bc03b85ed1979001e97280b9016e00140048001000e135401140078672023c004800100464a6c1f0834b04650016005808f23ee001c00984eb000a002c0968131011e0024000802b0312065405c80bb16ba00b42f9871100e6054407a81b3042100b6000800b011e00ac05c801316ba049c05d800709d60014098808b010e00cc09f806903ce05a415f87690059001e005808f23ee004c005802b024e065405d80b9000e13ac0028131011e022c0438001007e015438480ad1d0206142ef805d00e9015608a8054807f02e405a8cdf25b2079c5e785ed02d20614041811e8027002c098808f0002187c0098129005602e45ae815b21c500ce0d5803e802700cc005808f000a04b4098808b005647dc05c80b5000e000430f801320be3ebc4008f70802700241f180bb016a001c00080130d9e03d40694013800200e403e84170025015e02b8b1c80670004005808f0c3e00140938131001213b4010803300d9)) (q (ReplayFast.packedGroup 3 0xc002818b02ea001c098808f01160da402581cd0322065400080fb0386019c5c6804906a61524228816c8003000c1cb8009000203a40038003072e00140c58175011e0da48eb8131011e00141d7877b07621e240008b8d009211442bc805901a21c72003cc0f000b000c0008007000a09f4005813d0012022c30f8131024e04b415284e30e12067c0208471038a025405a813f0226011407c82ad008e03aa005c001000a001c30f827d0e36000c0628c5d016a02dc0724007811e001400180090002031405a80b7000e059c20385a705f2008c5f640078006023c06280b5016e292c00a80cb18ba00340ba4005800a) (ReplayFast.packedGroup 0 0x409680068003000c002818b02e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29010 : (runProg 6 (evenMask 217) (s29010,get4 s29010 0) p29010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z7058,(R u1 Z3 1)⟩,⟨Z978,Z4636,Z978,Z978⟩,⟨Z1871,Z5504,Z1871,Z1871⟩,⟨Z2669,Z6202,Z2669,Z2669⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3756,Z7250,(R (R Z165 u12 12) u36 36)⟩,⟨Z1141,(R Z5140 u96 96),Z1141,Z1141⟩,⟨Z2130,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2130,Z2130⟩,⟨(R Z2885 u54 54),(R Z6392 u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u76 Z489 76),Z4174,(R Z7533 u88 88),(R u76 Z489 76)⟩,⟨Z1344,Z5243,Z1344,Z1344⟩,⟨Z2327,(R Z5811 u102 102),Z2327,Z2327⟩,⟨(R Z3095 u44 44),Z6580,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z728 15),Z4364,Z7799,(R u15 Z728 15)⟩,⟨Z1513,Z5347,Z1513,Z1513⟩,⟨(R u49 Z2509 49),(R Z6054 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z6906 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,Z7108,(R u65 Z26 65)⟩,⟨Z1004,Z4712,Z1004,Z1004⟩,⟨Z1926,(R (R Z5535 u90 90) u96 96),Z1926,Z1926⟩,⟨(R Z2699 u100 100),Z6244,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,Z7336,(R u65 Z239 65)⟩,⟨Z1191,(R Z5160 u102 102),Z1191,Z1191⟩,⟨(R Z2157 u44 44),(R Z5737 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2947 113),Z6434,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4216 u36 36) u100 100),Z7640,(R u79 Z557 79)⟩,⟨Z1393,(R (R Z5272 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2356,Z5886,Z2356,Z2356⟩,⟨(R u63 Z3127 63),Z6664,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4448,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1551 u90 90),(R Z5372 u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2533 113),(R Z6092 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z6947 u70 70) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7169,(R u1 Z43 1)⟩,⟨Z1044,Z5076,Z1044,Z1044⟩,⟨Z2004,(R (R Z5555 u90 90) u102 102),Z2004,Z2004⟩,⟨(R u118 Z2790 118),Z6290,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R Z7408 u88 88),(R u79 Z346 79)⟩,⟨Z1274,(R Z5197 u96 96),Z1274,Z1274⟩,⟨Z2179,(R (R Z5767 u36 36) u100 100),Z2179,Z2179⟩,⟨Z2991,Z6480,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z647 79),Z4266,Z7675,(R u79 Z647 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5295,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2380,(R Z5974 u88 88),Z2380,Z2380⟩,⟨Z3183,Z6742,Z3183,Z3183⟩⟩,⟨⟨Z903,(R (R (R Z4516 u36 36) u96 96) u100 100),Z903,Z903⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z6128,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R Z6983 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R Z7214 u88 88),(R u1 Z101 1)⟩,⟨Z1082,(R (R Z5106 u90 90) u102 102),Z1082,Z1082⟩,⟨Z2064,(R Z5618 u102 102),Z2064,Z2064⟩,⟨(R u127 Z2837 127),Z6336,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3954,(R Z7508 u88 88),(R u65 Z446 65)⟩,⟨Z1297,Z5219,Z1297,Z1297⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5789 u102 102),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3037 63),Z6534,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z692,Z4302,Z7742,Z692⟩,⟨Z1495,(R Z5327 u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6016,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R Z6800 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z951,(R (R Z4568 u36 36) u100 100),Z951,Z951⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5462 u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6170,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R Z7013 u70 70),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,Z7071,(R u1 Z8 1)⟩,⟨Z982,Z4656,Z982,Z982⟩,⟨Z1885,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1885,Z1885⟩,⟨(R Z2673 u36 36),Z6212,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u72 Z173 72),Z3761,Z7275,(R u72 Z173 72)⟩,⟨Z1155,(R Z5145 u96 96),Z1155,Z1155⟩,⟨Z2135,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2135,Z2135⟩,⟨(R u118 Z2896 118),Z6404,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z503,Z4186,(R Z7542 u88 88),Z503⟩,⟨Z1364,Z5251,Z1364,Z1364⟩,⟨Z2343,Z5824,Z2343,Z2343⟩,⟨(R u108 Z3105 108),Z6592,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4378 u90 90) u96 96),Z7812,(R u79 Z748 79)⟩,⟨Z1517,(R (R Z5353 u36 36) u100 100),Z1517,Z1517⟩,⟨(R u49 Z2515 49),(R Z6062 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6910 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7117,(R u65 Z30 65)⟩,⟨Z1011,Z4732,Z1011,Z1011⟩,⟨Z1933,(R (R Z5541 u90 90) u96 96),Z1933,Z1933⟩,⟨(R u49 Z2717 49),Z6252,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3830,Z7345,(R Z269 u8 8)⟩,⟨Z1200,Z5166,Z1200,Z1200⟩,⟨(R u108 Z2166 108),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2956 113),Z6446,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4228,Z7646,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1398,(R (R Z5276 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2360,Z5918,Z2360,Z2360⟩,⟨Z3149,Z6692,Z3149,Z3149⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4466,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5376 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6104,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R (R Z6952 u70 70) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7177,(R u65 Z64 65)⟩,⟨Z1057,Z5081,Z1057,Z1057⟩,⟨Z2025,(R Z5568 u90 90),Z2025,Z2025⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6298,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3873,Z7433,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1283 u90 90),Z5201,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2187,(R (R Z5772 u36 36) u100 100),Z2187,Z2187⟩,⟨Z3003,Z6492,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4276 u36 36) u100 100),Z7693,(R u79 Z658 79)⟩,⟨Z1470,Z5308,Z1470,Z1470⟩,⟨Z2390,Z5982,Z2390,Z2390⟩,⟨Z3200,(R Z6750 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z914 u90 90),(R Z4526 u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5419 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6136,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3372,(R Z6989 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,Z7227,(R u65 Z115 65)⟩,⟨Z1090,(R Z5111 u90 90),Z1090,Z1090⟩,⟨(R (R Z2077 u100 100) u102 102),Z5636,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),(R Z6354 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4134 u90 90),(R Z7513 u88 88),(R u65 Z452 65)⟩,⟨Z1301,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1301,Z1301⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5796 u102 102),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3051 127),Z6542,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z697,(R Z4316 u90 90),Z7750,Z697⟩,⟨Z1500,(R (R Z5331 u90 90) u102 102),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6028,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z6835,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z965,(R (R Z4584 u36 36) u100 100),Z965,Z965⟩,⟨(R Z1763 u102 102),(R (R Z5468 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6178 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z7019 u70 70),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R Z7087 u88 88),(R u1 Z18 1)⟩,⟨Z986,Z4672,Z986,Z986⟩,⟨Z1896,(R (R Z5523 u90 90) u102 102),Z1896,Z1896⟩,⟨Z2686,Z6224,Z2686,Z2686⟩⟩,⟨⟨Z194,Z3765,(R Z7308 u88 88),Z194⟩,⟨(R Z1177 u88 88),(R (R Z5150 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,(R (R Z5720 u96 96) u102 102),Z2143,Z2143⟩,⟨Z2912,Z6412,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z4196,(R Z7553 u88 88),(R u15 Z531 15)⟩,⟨Z1376,(R Z5261 u96 96),Z1376,Z1376⟩,⟨Z2348,Z5843,Z2348,Z2348⟩,⟨(R u108 Z3111 108),Z6608,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4404 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1534,(R (R (R Z5363 u36 36) u96 96) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2525 113),(R Z6070 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6921 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7133,Z35⟩,⟨(R Z1018 u88 88),(R (R Z5063 u36 36) u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1942,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1942,Z1942⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6264,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3843,Z7356,(R u15 Z315 15)⟩,⟨Z1235,Z5176,Z1235,Z1235⟩,⟨Z2171,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2171,Z2171⟩,⟨Z2977,Z6454,Z2977,Z2977⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4244,Z7660,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1405,(R Z5281 u102 102),Z1405,Z1405⟩,⟨Z2364,(R Z5956 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z6713 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z864,(R Z4478 u102 102),Z864,Z864⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5381 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6112,Z2541,Z2541⟩,⟨Z3318,(R Z6960 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,Z7190,(R u65 Z71 65)⟩,⟨Z1072,(R Z5088 u90 90),Z1072,Z1072⟩,⟨Z2030,(R (R (R Z5598 u36 36) u96 96) u100 100),Z2030,Z2030⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6308,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,Z7441,(R u1 Z415 1)⟩,⟨Z1289,Z5207,Z1289,Z1289⟩,⟨(R Z2210 u44 44),(R (R Z5781 u36 36) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3015 u90 90),Z6500,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z671,Z4284,Z7711,Z671⟩,⟨Z1480,Z5315,Z1480,Z1480⟩,⟨Z2397,Z5992,Z2397,Z2397⟩,⟨(R u118 Z3208 118),Z6761,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z934,(R Z4544 u96 96),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5430 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),Z6146,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3378,(R Z6994 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z7237,(R u65 Z127 65)⟩,⟨(R u118 Z1109 118),(R (R Z5128 u36 36) u100 100),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2095,(R Z5659 u96 96),Z2095,Z2095⟩,⟨Z2859,(R Z6362 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z478,Z4144,(R Z7519 u88 88),Z478⟩,⟨Z1305,(R Z5229 u90 90),Z1305,Z1305⟩,⟨Z2300,(R Z5800 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6554,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z716,(R (R Z4330 u36 36) u100 100),Z7756,Z716⟩,⟨Z1504,(R Z5335 u90 90),Z1504,Z1504⟩,⟨(R Z2475 u44 44),(R Z6036 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),Z6873,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z970,(R Z4600 u102 102),Z970,Z970⟩,⟨(R Z1786 u36 36),(R (R Z5472 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6186,Z2645,Z2645⟩,⟨Z3495,(R Z7033 u70 70),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7094 u88 88),(R u65 Z22 65)⟩,⟨Z990,Z4696,Z990,Z990⟩,⟨(R Z1920 u102 102),(R Z5531 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2695,Z6236,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z7320,(R u65 Z232 65)⟩,⟨Z1184,(R (R Z5155 u36 36) u100 100),Z1184,Z1184⟩,⟨Z2153,(R (R Z5724 u96 96) u102 102),Z2153,Z2153⟩,⟨(R u49 Z2932 49),Z6420,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4206,Z7567,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1388,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1388,Z1388⟩,⟨Z2352,Z5852,Z2352,Z2352⟩,⟨Z3115,Z6628,Z3115,Z3115⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z4432 u36 36) u100 100),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5368 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6080 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6935 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7157,(R u1 Z39 1)⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨Z1990,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1990,Z1990⟩,⟨(R u113 Z2745 113),Z6278,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3858,(R Z7399 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1256,Z5193,Z1256,Z1256⟩,⟨(R u108 Z2175 108),(R (R Z5761 u36 36) u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2986,Z6464,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z622 15),(R Z4258 u90 90),Z7667,(R u15 Z622 15)⟩,⟨(R u76 Z1428 76),Z5285,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2368,Z5964,Z2368,Z2368⟩,⟨(R u127 Z3165 127),(R Z6727 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z887,Z4500,Z887,Z887⟩,⟨Z1628,(R Z5388 u102 102),Z1628,Z1628⟩,⟨(R u49 Z2549 49),Z6120,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6975 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3682,(R Z7204 u88 88),(R u1 Z90 1)⟩,⟨Z1077,(R Z5102 u90 90),Z1077,Z1077⟩,⟨Z2044,(R Z5607 u96 96),Z2044,Z2044⟩,⟨(R u63 Z2815 63),Z6316,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7490 u88 88),(R u65 Z434 65)⟩,⟨Z1293,(R (R Z5212 u36 36) u100 100),Z1293,Z1293⟩,⟨Z2241,(R (R Z5785 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3019 63),Z6518,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z688,Z4294,Z7722,Z688⟩,⟨Z1490,Z5319,Z1490,Z1490⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨(R u118 Z3217 118),Z6776,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z940,(R (R (R Z4554 u36 36) u100 100) u102 102),Z940,Z940⟩,⟨(R Z1734 u36 36),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2597 49),Z6158,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z7000 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z7244,Z141⟩,⟨Z1129,Z5135,Z1129,Z1129⟩,⟨Z2108,(R Z5676 u102 102),Z2108,Z2108⟩,⟨Z2878,(R Z6372 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z483 u12 12),Z4160,(R Z7525 u88 88),(R Z483 u12 12)⟩,⟨Z1311,(R Z5236 u96 96),Z1311,Z1311⟩,⟨Z2312,(R Z5807 u102 102),Z2312,Z2312⟩,⟨Z3082,Z6566,Z3082,Z3082⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4348,Z7767,(R (R Z721 u70 70) u80 80)⟩,⟨Z1508,(R (R Z5342 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u108 Z2491 108),(R (R Z6046 u70 70) u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3251 127),(R Z6890 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z974,(R Z4620 u102 102),Z974,Z974⟩,⟨(R Z1813 u100 100),(R Z5479 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,Z6194,Z2656,Z2656⟩,⟨Z3505,Z7042,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7062,(R u1 Z5 1)⟩,⟨Z979,Z4640,Z979,Z979⟩,⟨Z1873,Z5508,Z1873,Z1873⟩,⟨(R Z2670 u36 36),Z6204,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3758,Z7254,(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1142,(R Z5141 u96 96),Z1142,Z1142⟩,⟨Z2131,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2131,Z2131⟩,⟨(R u118 Z2886 118),(R Z6398 u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4176,(R Z7535 u88 88),(R u76 Z496 76)⟩,⟨Z1345,Z5245,Z1345,Z1345⟩,⟨Z2329,(R Z5812 u102 102),Z2329,Z2329⟩,⟨(R Z3096 u44 44),Z6586,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z731 15),Z4368,Z7800,(R u15 Z731 15)⟩,⟨Z1514,Z5348,Z1514,Z1514⟩,⟨(R u49 Z2510 49),(R Z6056 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6907 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z7111,(R u65 Z27 65)⟩,⟨Z1005,Z4716,Z1005,Z1005⟩,⟨Z1928,(R (R Z5537 u90 90) u96 96),Z1928,Z1928⟩,⟨Z2700,Z6246,Z2700,Z2700⟩⟩,⟨⟨(R Z244 u70 70),Z3823,Z7339,(R Z244 u70 70)⟩,⟨Z1193,(R Z5161 u102 102),Z1193,Z1193⟩,⟨(R u108 Z2163 108),(R Z5748 u96 96),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4218 u102 102),Z7642,(R u76 Z593 76)⟩,⟨Z1394,(R (R Z5273 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2357,Z5890,Z2357,Z2357⟩,⟨(R u63 Z3128 63),Z6670,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4452,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5373 u36 36) u100 100) u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6098 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z6948 u70 70) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7171,(R u1 Z44 1)⟩,⟨Z1046,(R Z5077 u96 96),Z1046,Z1046⟩,⟨Z2007,(R (R Z5558 u90 90) u102 102),Z2007,Z2007⟩,⟨(R u118 Z2792 118),Z6292,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u72 Z386 72),Z3866,Z7411,(R u72 Z386 72)⟩,⟨Z1277,(R (R Z5198 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2180,(R (R Z5769 u36 36) u100 100),Z2180,Z2180⟩,⟨Z2992,Z6482,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z648 79),(R Z4270 u96 96),Z7677,(R u79 Z648 79)⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨Z2381,(R Z5976 u88 88),Z2381,Z2381⟩,⟨Z3189,Z6744,Z3189,Z3189⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4518 u96 96) u102 102),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5413,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6130,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,(R Z6984 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,Z7215,(R u1 Z102 1)⟩,⟨Z1084,(R Z5107 u90 90),Z1084,Z1084⟩,⟨(R u72 Z2065 72),(R Z5620 u102 102),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u127 Z2840 127),Z6348,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4126,(R Z7509 u88 88),(R u65 Z447 65)⟩,⟨Z1298,(R Z5222 u90 90),Z1298,Z1298⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5791 u102 102),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,Z4306,Z7744,Z694⟩,⟨Z1496,(R Z5328 u90 90),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6018,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3223 118),(R Z6802 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z952,(R (R Z4572 u36 36) u100 100),Z952,Z952⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5463 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6172,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R Z7015 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R Z7083 u88 88),(R u1 Z9 1)⟩,⟨Z983,Z4660,Z983,Z983⟩,⟨Z1887,(R Z5514 u90 90),Z1887,Z1887⟩,⟨Z2678,Z6218,Z2678,Z2678⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3762,Z7277,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1168,(R Z5147 u96 96),Z1168,Z1168⟩,⟨Z2136,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2136,Z2136⟩,⟨(R u118 Z2897 118),Z6406,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z510 u90 90),Z4188,(R Z7545 u88 88),(R Z510 u90 90)⟩,⟨Z1366,Z5254,Z1366,Z1366⟩,⟨Z2344,Z5833,Z2344,Z2344⟩,⟨Z3106,Z6598,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7814,(R u79 Z749 79)⟩,⟨Z1518,Z5356,Z1518,Z1518⟩,⟨(R u49 Z2518 49),(R Z6064 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z6914 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z7127,(R u65 Z31 65)⟩,⟨Z1012,Z5057,Z1012,Z1012⟩,⟨Z1935,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z1935,Z1935⟩,⟨(R u49 Z2719 49),Z6254,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3831,Z7349,(R Z270 u8 8)⟩,⟨(R Z1203 u8 8),Z5171,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2168,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2168,Z2168⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4238,Z7648,(R u76 Z605 76)⟩,⟨Z1399,(R Z5277 u102 102),Z1399,Z1399⟩,⟨Z2361,Z5922,Z2361,Z2361⟩,⟨(R u127 Z3151 127),Z6700,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4470 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5378 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6106,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R (R Z6953 u70 70) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,Z7181,(R u65 Z65 65)⟩,⟨Z1058,Z5083,Z1058,Z1058⟩,⟨Z2027,(R Z5571 u90 90),Z2027,Z2027⟩,⟨(R u118 Z2801 118),Z6300,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),Z3874,Z7434,(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨(R Z1285 u90 90),Z5204,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,(R (R Z5773 u36 36) u100 100),Z2189,Z2189⟩,⟨Z3012,Z6494,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z659 79),(R Z4278 u102 102),Z7696,(R u79 Z659 79)⟩,⟨Z1471,Z5309,Z1471,Z1471⟩,⟨Z2393,Z5984,Z2393,Z2393⟩,⟨(R Z3201 u54 54),Z6752,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4534 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5420 u90 90) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6138,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3373,(R Z6991 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,Z7228,(R u65 Z117 65)⟩,⟨Z1093,(R Z5112 u90 90),Z1093,Z1093⟩,⟨Z2083,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R Z6356 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,(R Z4136 u90 90),(R Z7514 u88 88),Z455⟩,⟨Z1302,(R (R Z5226 u90 90) u102 102),Z1302,Z1302⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5797 u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3056 127),Z6544,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z703,Z4320,Z7751,Z703⟩,⟨Z1501,(R Z5332 u90 90),Z1501,Z1501⟩,⟨Z2454,(R Z6030 u70 70),Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z6842,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z966,(R (R Z4588 u36 36) u100 100),Z966,Z966⟩,⟨Z1765,(R (R Z5469 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6180 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z7021 u70 70),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z7088 u88 88),(R u65 Z19 65)⟩,⟨Z987,Z4676,Z987,Z987⟩,⟨Z1897,(R Z5525 u90 90),Z1897,Z1897⟩,⟨Z2688,Z6230,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R Z7309 u88 88),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R (R Z5152 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R (R Z5721 u96 96) u102 102),Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z6414,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4198 u90 90),(R Z7556 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1381,(R Z5265 u96 96),Z1381,Z1381⟩,⟨Z2349,Z5845,Z2349,Z2349⟩,⟨Z3112,Z6614,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z753 79),(R Z4408 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1535,(R (R Z5364 u96 96) u102 102),Z1535,Z1535⟩,⟨(R u113 Z2526 113),(R Z6072 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6928 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7134,(R u1 Z36 1)⟩,⟨(R Z1019 u88 88),(R Z5064 u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1977,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1977,Z1977⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6266,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,Z7361,(R u15 Z320 15)⟩,⟨Z1236,Z5177,Z1236,Z1236⟩,⟨Z2172,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2172,Z2172⟩,⟨Z2978,Z6456,Z2978,Z2978⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4248,Z7663,(R (R u76 Z612 76) u80 80)⟩,⟨Z1407,(R Z5282 u102 102),Z1407,Z1407⟩,⟨Z2365,Z5958,Z2365,Z2365⟩,⟨(R u127 Z3162 127),(R Z6714 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z875,Z4482,Z875,Z875⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5383 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6114 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R Z6971 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3668,Z7191,(R Z87 u70 70)⟩,⟨Z1074,Z5090,Z1074,Z1074⟩,⟨Z2032,(R (R Z5599 u96 96) u102 102),Z2032,Z2032⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6310,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u1 Z423 1),Z3880,Z7443,(R u1 Z423 1)⟩,⟨Z1290,(R Z5208 u90 90),Z1290,Z1290⟩,⟨(R Z2212 u44 44),(R (R Z5782 u36 36) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3016 u90 90),Z6504,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z680,Z4286,Z7715,Z680⟩,⟨Z1481,(R Z5316 u96 96),Z1481,Z1481⟩,⟨(R Z2398 u102 102),Z5994,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3211 118),(R Z6765 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z935,(R Z4546 u96 96),Z935,Z935⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨Z2594,Z6148,Z2594,Z2594⟩,⟨Z3380,(R Z6995 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7238,(R u65 Z128 65)⟩,⟨(R u118 Z1111 118),(R Z5129 u102 102),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2096,(R Z5660 u96 96),Z2096,Z2096⟩,⟨Z2865,(R Z6364 u88 88),Z2865,Z2865⟩⟩,⟨⟨(R Z480 u12 12),(R Z4146 u96 96),(R Z7521 u88 88),(R Z480 u12 12)⟩,⟨Z1306,(R Z5230 u90 90),Z1306,Z1306⟩,⟨Z2301,(R Z5801 u102 102),Z2301,Z2301⟩,⟨Z3068,Z6556,Z3068,Z3068⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z4332 u36 36) u100 100),Z7758,(R (R Z718 u70 70) u80 80)⟩,⟨Z1505,(R Z5336 u90 90),Z1505,Z1505⟩,⟨(R Z2477 u44 44),(R Z6038 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6884 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z971,(R Z4604 u102 102),Z971,Z971⟩,⟨(R Z1788 u36 36),(R Z5476 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6188,Z2647,Z2647⟩,⟨Z3496,(R Z7039 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7096,(R u65 Z23 65)⟩,⟨Z998,Z4700,Z998,Z998⟩,⟨(R Z1922 u102 102),(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2696 u100 100),(R Z6238 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7321,(R u65 Z233 65)⟩,⟨Z1186,(R (R Z5156 u36 36) u100 100),Z1186,Z1186⟩,⟨Z2154,(R Z5731 u96 96),Z2154,Z2154⟩,⟨(R u113 Z2940 113),Z6424,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4210 u96 96),Z7577,(R u79 Z550 79)⟩,⟨Z1389,(R (R Z5269 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2353,Z5869,Z2353,Z2353⟩,⟨(R u108 Z3117 108),Z6632,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4436 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5369 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6086 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6936 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7159,(R u1 Z40 1)⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨Z2001,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2001,Z2001⟩,⟨(R u118 Z2781 118),Z6280,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3860,(R Z7400 u88 88),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1259,(R Z5194 u90 90),Z1259,Z1259⟩,⟨(R u108 Z2176 108),(R (R Z5764 u36 36) u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2987,Z6470,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z634 15),(R Z4260 u90 90),Z7669,(R u15 Z634 15)⟩,⟨Z1429,Z5288,Z1429,Z1429⟩,⟨Z2370,Z5966,Z2370,Z2370⟩,⟨(R u127 Z3166 127),Z6731,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z888,Z4502,Z888,Z888⟩,⟨Z1629,Z5399,Z1629,Z1629⟩,⟨(R u49 Z2550 49),Z6122,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z6978 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7208 u88 88),(R u1 Z91 1)⟩,⟨Z1078,(R Z5103 u90 90),Z1078,Z1078⟩,⟨(R Z2051 u36 36),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z2820 63),Z6318,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7501 u88 88),(R u65 Z437 65)⟩,⟨Z1294,(R Z5213 u102 102),Z1294,Z1294⟩,⟨(R u108 Z2271 108),(R (R Z5786 u36 36) u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3023 63),Z6522,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z689,Z4296,Z7727,Z689⟩,⟨Z1491,Z5323,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3218 118),Z6782,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z941,(R (R (R Z4556 u36 36) u100 100) u102 102),Z941,Z941⟩,⟨(R Z1735 u36 36),(R (R Z5455 u96 96) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2598 49),Z6160,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z7009 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3739,Z7245,(R (R Z162 u8 8) u12 12)⟩,⟨Z1130,Z5137,Z1130,Z1130⟩,⟨Z2116,(R Z5679 u102 102),Z2116,Z2116⟩,⟨(R Z2882 u54 54),(R Z6380 u88 88),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z484,Z4164,(R Z7527 u88 88),Z484⟩,⟨Z1314,(R (R Z5237 u36 36) u100 100),Z1314,Z1314⟩,⟨Z2318,(R Z5808 u102 102),Z2318,Z2318⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4352,Z7770,(R (R Z723 u70 70) u80 80)⟩,⟨Z1510,(R Z5343 u102 102),Z1510,Z1510⟩,⟨(R u108 Z2492 108),(R (R Z6048 u70 70) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3252 127),(R Z6902 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z975,Z4624,Z975,Z975⟩,⟨(R Z1814 u100 100),Z5486,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z6196,Z2658,Z2658⟩,⟨Z3517,Z7046,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,Z7064,(R u1 Z6 1)⟩,⟨Z980,Z4648,Z980,Z980⟩,⟨Z1874,(R Z5509 u90 90),Z1874,Z1874⟩,⟨(R Z2671 u36 36),Z6208,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3759,Z7256,(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1153,(R Z5143 u96 96),Z1153,Z1153⟩,⟨Z2133,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2133,Z2133⟩,⟨(R u118 Z2888 118),(R Z6400 u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u76 Z498 76),Z4178,(R Z7539 u88 88),(R u76 Z498 76)⟩,⟨Z1355,(R Z5247 u96 96),Z1355,Z1355⟩,⟨Z2341,(R Z5813 u102 102),Z2341,Z2341⟩,⟨(R Z3097 u44 44),Z6588,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4374 u90 90),Z7802,(R u15 Z741 15)⟩,⟨Z1515,Z5350,Z1515,Z1515⟩,⟨(R u49 Z2511 49),(R Z6058 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z6908 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7112,(R u65 Z28 65)⟩,⟨Z1006,Z4720,Z1006,Z1006⟩,⟨Z1929,(R (R Z5538 u90 90) u96 96),Z1929,Z1929⟩,⟨(R u49 Z2712 49),Z6248,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z267,Z3826,Z7340,Z267⟩,⟨Z1195,(R Z5162 u102 102),Z1195,Z1195⟩,⟨(R u108 Z2164 108),(R Z5749 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2953 113),Z6438,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z599 76),Z4225,Z7644,(R u76 Z599 76)⟩,⟨Z1395,(R (R Z5274 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2358,Z5914,Z2358,Z2358⟩,⟨(R u63 Z3138 63),Z6672,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4456,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1553,(R (R Z5374 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2535 113),(R Z6100 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R (R Z6949 u70 70) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7174 u88 88),(R u1 Z45 1)⟩,⟨Z1048,(R (R Z5078 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2013,(R Z5561 u90 90),Z2013,Z2013⟩,⟨(R u118 Z2794 118),(R Z6294 u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z3868,Z7412,(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨Z1280,(R Z5199 u102 102),Z1280,Z1280⟩,⟨Z2181,(R (R Z5770 u36 36) u100 100),Z2181,Z2181⟩,⟨Z2997,Z6484,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z656 79),(R Z4272 u96 96),Z7682,(R u79 Z656 79)⟩,⟨Z1452,Z5297,Z1452,Z1452⟩,⟨Z2384,Z5978,Z2384,Z2384⟩,⟨Z3196,Z6747,Z3196,Z3196⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4520 u96 96) u102 102),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z6132,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3357,(R Z6985 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,Z7216,(R u1 Z103 1)⟩,⟨Z1087,(R Z5108 u90 90),Z1087,Z1087⟩,⟨(R u72 Z2066 72),(R Z5621 u102 102),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u127 Z2841 127),(R Z6350 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4128,(R Z7511 u88 88),(R u65 Z449 65)⟩,⟨Z1299,(R Z5223 u90 90),Z1299,Z1299⟩,⟨(R u108 Z2280 108),(R Z5792 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3049 127),Z6538,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z695,Z4308,Z7745,Z695⟩,⟨Z1497,(R (R Z5329 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6020,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R Z6803 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z961,(R (R Z4576 u36 36) u100 100),Z961,Z961⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5464 u36 36) u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),Z6174,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7016 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,(R Z7084 u88 88),(R u1 Z12 1)⟩,⟨Z984,Z4664,Z984,Z984⟩,⟨Z1893,(R (R Z5521 u90 90) u96 96),Z1893,Z1893⟩,⟨Z2680,Z6220,Z2680,Z2680⟩⟩,⟨⟨(R u72 Z179 72),Z3763,Z7291,(R u72 Z179 72)⟩,⟨Z1174,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1174,Z1174⟩,⟨Z2141,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2141,Z2141⟩,⟨(R u118 Z2899 118),Z6408,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z512,Z4190,(R Z7549 u88 88),Z512⟩,⟨Z1369,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1369,Z1369⟩,⟨Z2345,Z5835,Z2345,Z2345⟩,⟨(R u108 Z3107 108),Z6600,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4388 u90 90) u102 102),Z7839,(R u79 Z750 79)⟩,⟨Z1519,Z5361,Z1519,Z1519⟩,⟨(R u49 Z2520 49),(R Z6066 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),(R Z6916 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7129,(R u65 Z32 65)⟩,⟨Z1016,(R Z5059 u90 90),Z1016,Z1016⟩,⟨Z1937,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1937,Z1937⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6256,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z272,Z3832,Z7350,Z272⟩,⟨(R Z1205 u8 8),Z5173,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2169,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2169,Z2169⟩,⟨Z2961,Z6450,Z2961,Z2961⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4240,Z7649,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1401,(R Z5278 u102 102),Z1401,Z1401⟩,⟨Z2362,Z5930,Z2362,Z2362⟩,⟨(R u127 Z3152 127),Z6706,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4474 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5379 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z6108,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),(R (R Z6955 u70 70) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7185,(R u65 Z69 65)⟩,⟨Z1070,Z5086,Z1070,Z1070⟩,⟨Z2028,(R Z5580 u90 90),Z2028,Z2028⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6302,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z406,Z3875,Z7435,Z406⟩,⟨(R Z1286 u90 90),Z5205,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2203,(R (R Z5774 u36 36) u100 100),Z2203,Z2203⟩,⟨(R Z3013 u90 90),Z6496,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4280 u102 102),Z7706,(R u79 Z660 79)⟩,⟨Z1478,(R Z5313 u90 90),Z1478,Z1478⟩,⟨(R Z2395 u102 102),Z5988,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3202 u54 54),Z6753,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z917,(R Z4538 u96 96),Z917,Z917⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6140,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z6992 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7231,(R u65 Z118 65)⟩,⟨(R Z1100 u54 54),(R Z5114 u90 90),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2084,(R (R Z5654 u96 96) u102 102),Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R Z6359 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z4140,(R Z7515 u88 88),Z459⟩,⟨Z1303,(R Z5227 u90 90),Z1303,Z1303⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5798 u102 102),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3057 127),Z6546,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z704,Z4324,Z7753,Z704⟩,⟨Z1502,(R Z5333 u90 90),Z1502,Z1502⟩,⟨Z2469,(R Z6032 u70 70),Z2469,Z2469⟩,⟨(R u63 Z3237 63),Z6847,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z967,(R Z4592 u102 102),Z967,Z967⟩,⟨Z1782,(R (R Z5470 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6182,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z7026 u70 70),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R Z7089 u88 88),(R u65 Z20 65)⟩,⟨Z988,Z4680,Z988,Z988⟩,⟨(R Z1918 u102 102),(R Z5528 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2691,Z6232,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z201 1),Z3771,(R Z7313 u88 88),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R (R Z5153 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,(R (R Z5722 u96 96) u102 102),Z2145,Z2145⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4202,(R Z7561 u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1382,(R Z5266 u96 96),Z1382,Z1382⟩,⟨Z2350,Z5848,Z2350,Z2350⟩,⟨(R u108 Z3113 108),Z6616,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4418 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1536,(R Z5365 u96 96),Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R Z6076 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z6932 u70 70) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z7136,(R u1 Z37 1)⟩,⟨(R Z1021 u88 88),Z5066,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1978,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6270,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3848,Z7380,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1247,Z5183,Z1247,Z1247⟩,⟨(R u108 Z2173 108),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2981,Z6458,Z2981,Z2981⟩⟩,⟨⟨Z618,Z4250,Z7664,Z618⟩,⟨Z1409,(R Z5283 u102 102),Z1409,Z1409⟩,⟨Z2366,Z5960,Z2366,Z2366⟩,⟨(R u127 Z3163 127),(R Z6716 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z885,Z4494,Z885,Z885⟩,⟨Z1617,(R Z5385 u102 102),Z1617,Z1617⟩,⟨(R u49 Z2544 49),(R Z6116 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R Z6972 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z7195,Z88⟩,⟨Z1075,(R Z5093 u102 102),Z1075,Z1075⟩,⟨Z2033,(R Z5601 u96 96),Z2033,Z2033⟩,⟨Z2806,Z6312,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3881,Z7471,(R u1 Z424 1)⟩,⟨Z1291,Z5210,Z1291,Z1291⟩,⟨(R Z2214 u44 44),(R (R Z5783 u36 36) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3017 u90 90),Z6508,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z682,Z4288,Z7717,Z682⟩,⟨Z1482,(R (R Z5317 u36 36) u100 100),Z1482,Z1482⟩,⟨(R Z2399 u102 102),Z5996,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u118 Z3212 118),Z6767,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z938,(R Z4550 u96 96),Z938,Z938⟩,⟨Z1729,(R (R Z5444 u36 36) u100 100),Z1729,Z1729⟩,⟨(R u49 Z2595 49),Z6154,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z6997 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7239,(R u65 Z129 65)⟩,⟨(R u118 Z1120 118),Z5133,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2104,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2104,Z2104⟩,⟨Z2866,(R Z6366 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4152 u36 36) u100 100),(R Z7523 u88 88),(R Z481 u12 12)⟩,⟨Z1307,(R Z5231 u90 90),Z1307,Z1307⟩,⟨Z2302,(R Z5802 u102 102),Z2302,Z2302⟩,⟨Z3071,Z6558,Z3071,Z3071⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z4336 u102 102),Z7763,(R (R Z719 u70 70) u80 80)⟩,⟨Z1506,(R Z5339 u90 90),Z1506,Z1506⟩,⟨Z2478,(R Z6040 u70 70),Z2478,Z2478⟩,⟨(R u127 Z3249 127),(R Z6886 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z972,(R Z4608 u102 102),Z972,Z972⟩,⟨(R Z1789 u36 36),(R Z5477 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6190,Z2652,Z2652⟩,⟨Z3498,Z7040,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7106,(R u65 Z24 65)⟩,⟨Z999,Z4708,Z999,Z999⟩,⟨Z1923,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1923,Z1923⟩,⟨(R Z2697 u100 100),(R Z6240 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z7332,(R u65 Z237 65)⟩,⟨Z1187,(R Z5157 u102 102),Z1187,Z1187⟩,⟨Z2155,(R Z5735 u96 96),Z2155,Z2155⟩,⟨(R u113 Z2943 113),Z6426,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4212 u96 96),Z7587,(R u79 Z551 79)⟩,⟨Z1390,(R (R Z5270 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2354,Z5874,Z2354,Z2354⟩,⟨Z3119,Z6652,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z762 15),Z4440,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5370 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6088 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6939 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7162,(R u1 Z41 1)⟩,⟨Z1037,(R Z5074 u90 90),Z1037,Z1037⟩,⟨Z2002,(R (R Z5552 u90 90) u102 102),Z2002,Z2002⟩,⟨(R u118 Z2783 118),Z6282,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R Z7404 u88 88),(R u79 Z340 79)⟩,⟨Z1260,Z5195,Z1260,Z1260⟩,⟨(R u108 Z2177 108),(R (R Z5765 u36 36) u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2989,Z6472,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z645 79),Z4262,Z7670,(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),Z5292,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2377,Z5968,Z2377,Z2377⟩,⟨Z3175,Z6737,Z3175,Z3175⟩⟩,⟨⟨Z889,Z4512,Z889,Z889⟩,⟨Z1630,Z5401,Z1630,Z1630⟩,⟨(R u49 Z2551 49),Z6124,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3335,(R Z6979 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R Z7211 u88 88),(R u1 Z92 1)⟩,⟨Z1079,(R (R Z5104 u90 90) u96 96),Z1079,Z1079⟩,⟨(R (R Z2053 u8 8) u36 36),(R (R Z5610 u36 36) u100 100),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u63 Z2826 63),Z6320,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R Z7502 u88 88),(R u65 Z440 65)⟩,⟨Z1295,Z5214,Z1295,Z1295⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5787 u36 36) u100 100),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3024 63),Z6524,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z690,Z4298,Z7729,Z690⟩,⟨Z1492,Z5324,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6008,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3220 118),(R Z6794 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z948,(R (R Z4560 u36 36) u100 100),Z948,Z948⟩,⟨(R Z1736 u36 36),(R Z5457 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z6166,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7010 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3741,Z7247,(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1133,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1133,Z1133⟩,⟨Z2121,Z5704,Z2121,Z2121⟩,⟨(R Z2883 u54 54),(R Z6388 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R Z485 u12 12),Z4168,(R Z7528 u88 88),(R Z485 u12 12)⟩,⟨Z1341,(R Z5238 u102 102),Z1341,Z1341⟩,⟨Z2319,(R Z5809 u102 102),Z2319,Z2319⟩,⟨(R Z3092 u44 44),Z6570,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z726 15),Z4356,Z7793,(R u15 Z726 15)⟩,⟨Z1511,Z5344,Z1511,Z1511⟩,⟨(R u108 Z2497 108),(R Z6050 u70 70),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3253 127),(R (R Z6903 u70 70) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z976,Z4628,Z976,Z976⟩,⟨(R Z1815 u100 100),Z5491,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,Z6198,Z2665,Z2665⟩,⟨Z3519,Z7052,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3539,Z7067,(R u1 Z7 1)⟩,⟨Z981,Z4652,Z981,Z981⟩,⟨Z1879,(R (R Z5510 u90 90) u96 96),Z1879,Z1879⟩,⟨(R Z2672 u36 36),Z6210,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3760,Z7265,(R u76 (R u72 Z172 72) 76)⟩,⟨Z1154,(R Z5144 u96 96),Z1154,Z1154⟩,⟨Z2134,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2134,Z2134⟩,⟨Z2891,Z6402,Z2891,Z2891⟩⟩,⟨⟨(R u76 Z500 76),Z4180,(R Z7540 u88 88),(R u76 Z500 76)⟩,⟨Z1363,(R (R Z5248 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2342,(R Z5814 u102 102),Z2342,Z2342⟩,⟨(R u108 Z3100 108),Z6590,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4376 u90 90),Z7804,(R u79 Z747 79)⟩,⟨Z1516,(R Z5352 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6060 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z6909 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7115,(R u65 Z29 65)⟩,⟨Z1010,Z4724,Z1010,Z1010⟩,⟨Z1931,(R (R Z5539 u90 90) u96 96),Z1931,Z1931⟩,⟨(R u49 Z2713 49),Z6250,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3829,Z7342,(R Z268 u8 8)⟩,⟨Z1197,(R Z5164 u102 102),Z1197,Z1197⟩,⟨(R u108 Z2165 108),(R Z5750 u96 96),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2955 113),Z6440,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4226,Z7645,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1396,(R (R Z5275 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2359,Z5915,Z2359,Z2359⟩,⟨(R u63 Z3140 63),Z6690,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4464,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5375 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6102,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z6951 u70 70) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7176,(R u65 Z63 65)⟩,⟨Z1051,(R Z5079 u102 102),Z1051,Z1051⟩,⟨Z2024,(R Z5565 u90 90),Z2024,Z2024⟩,⟨(R u118 Z2797 118),(R Z6296 u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),Z3869,Z7423,(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88)⟩,⟨(R Z1282 u90 90),Z5200,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2182,(R (R Z5771 u36 36) u100 100),Z2182,Z2182⟩,⟨Z3002,Z6490,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4274 u36 36) u100 100),Z7689,(R u79 Z657 79)⟩,⟨Z1465,Z5303,Z1465,Z1465⟩,⟨Z2386,Z5980,Z2386,Z2386⟩,⟨(R Z3198 u54 54),Z6748,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z913,(R Z4522 u96 96),Z913,Z913⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6134,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3359,(R Z6986 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,Z7226,(R u1 Z104 1)⟩,⟨Z1088,(R Z5110 u90 90),Z1088,Z1088⟩,⟨(R u72 Z2076 72),(R Z5623 u102 102),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u127 Z2847 127),(R Z6352 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4132,(R Z7512 u88 88),(R u65 Z450 65)⟩,⟨Z1300,(R (R Z5224 u90 90) u96 96),Z1300,Z1300⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5794 u102 102),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3050 127),Z6540,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z696,Z4310,Z7747,Z696⟩,⟨Z1499,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6026,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z6826,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z964,(R (R Z4580 u36 36) u100 100),Z964,Z964⟩,⟨(R Z1762 u100 100),(R (R Z5465 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),Z6176,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z7018 u70 70),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3553,(R Z7085 u88 88),(R u1 Z15 1)⟩,⟨Z985,Z4668,Z985,Z985⟩,⟨Z1894,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1894,Z1894⟩,⟨Z2684,Z6222,Z2684,Z2684⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3764,Z7296,(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1176 u88 88),(R (R Z5149 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,(R (R Z5718 u96 96) u102 102),Z2142,Z2142⟩,⟨(R Z2910 u88 88),Z6410,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z525 15),Z4194,(R Z7551 u88 88),(R u15 Z525 15)⟩,⟨Z1371,(R (R Z5259 u96 96) u102 102),Z1371,Z1371⟩,⟨Z2347,Z5841,Z2347,Z2347⟩,⟨(R u108 Z3109 108),Z6604,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4396 u90 90),Z7841,(R u79 Z751 79)⟩,⟨Z1526,Z5362,Z1526,Z1526⟩,⟨(R u49 Z2524 49),(R Z6068 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6917 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7131,(R u65 Z34 65)⟩,⟨(R Z1017 u88 88),(R Z5062 u96 96),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1939,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1939,Z1939⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6260,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z273 u8 8),Z3842,Z7352,(R Z273 u8 8)⟩,⟨(R Z1207 u8 8),Z5174,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2170,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2170,Z2170⟩,⟨Z2965,Z6452,Z2965,Z2965⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4242,Z7651,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1403,(R Z5280 u102 102),Z1403,Z1403⟩,⟨Z2363,(R Z5954 u70 70),Z2363,Z2363⟩,⟨(R u127 Z3153 127),Z6708,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4476 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5380 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z6110,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R Z6956 u70 70) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R Z7188 u88 88),(R u65 Z70 65)⟩,⟨Z1071,Z5087,Z1071,Z1071⟩,⟨Z2029,(R Z5583 u90 90),Z2029,Z2029⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6304,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,Z7436,(R u1 Z414 1)⟩,⟨Z1287,Z5206,Z1287,Z1287⟩,⟨Z2204,(R (R Z5779 u36 36) u100 100),Z2204,Z2204⟩,⟨(R Z3014 u90 90),Z6498,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z669,Z4282,Z7708,Z669⟩,⟨Z1479,Z5314,Z1479,Z1479⟩,⟨(R Z2396 u102 102),Z5990,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3203 u54 54),Z6757,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z922,(R Z4542 u96 96),Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6144,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3376,(R Z6993 u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7235,(R u65 Z126 65)⟩,⟨Z1107,(R Z5127 u96 96),Z1107,Z1107⟩,⟨Z2086,(R Z5655 u96 96),Z2086,Z2086⟩,⟨Z2855,(R Z6360 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z469,Z4142,(R Z7518 u88 88),Z469⟩,⟨Z1304,(R Z5228 u90 90),Z1304,Z1304⟩,⟨Z2295,(R Z5799 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3062 127),Z6548,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z707,(R Z4328 u96 96),Z7755,Z707⟩,⟨Z1503,(R Z5334 u90 90),Z1503,Z1503⟩,⟨Z2470,(R Z6034 u70 70),Z2470,Z2470⟩,⟨(R u63 Z3238 63),Z6866,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z969,(R Z4596 u102 102),Z969,Z969⟩,⟨Z1783,(R (R Z5471 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6184,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z7031 u70 70),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7091 u88 88),(R u65 Z21 65)⟩,⟨Z989,Z4684,Z989,Z989⟩,⟨(R Z1919 u102 102),(R Z5529 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2694 u100 100),Z6234,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,(R Z7317 u88 88),(R u1 Z213 1)⟩,⟨Z1183,(R (R Z5154 u36 36) u100 100),Z1183,Z1183⟩,⟨Z2146,(R (R Z5723 u96 96) u102 102),Z2146,Z2146⟩,⟨(R u49 Z2929 49),Z6418,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4204,(R Z7563 u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1387,(R Z5267 u96 96),Z1387,Z1387⟩,⟨Z2351,Z5850,Z2351,Z2351⟩,⟨(R u108 Z3114 108),Z6620,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4420 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1546,(R Z5366 u96 96),Z1546,Z1546⟩,⟨(R u113 Z2528 113),(R Z6078 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z6934 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7155,(R u1 Z38 1)⟩,⟨(R Z1022 u88 88),Z5069,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1983,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1983,Z1983⟩,⟨(R u113 Z2743 113),Z6272,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3854,Z7387,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1248,Z5186,Z1248,Z1248⟩,⟨(R u108 Z2174 108),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2984,Z6460,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z621 15),Z4256,Z7666,(R u15 Z621 15)⟩,⟨Z1412,(R Z5284 u102 102),Z1412,Z1412⟩,⟨Z2367,Z5962,Z2367,Z2367⟩,⟨(R u127 Z3164 127),(R Z6720 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z886,Z4498,Z886,Z886⟩,⟨Z1624,(R Z5386 u102 102),Z1624,Z1624⟩,⟨(R u49 Z2545 49),Z6118,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z6974 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R Z7203 u88 88),(R u1 Z89 1)⟩,⟨Z1076,Z5101,Z1076,Z1076⟩,⟨Z2038,(R Z5606 u96 96),Z2038,Z2038⟩,⟨(R u63 Z2814 63),Z6314,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7489 u88 88),(R u1 Z426 1)⟩,⟨Z1292,(R Z5211 u96 96),Z1292,Z1292⟩,⟨(R u108 Z2217 108),(R (R Z5784 u36 36) u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨Z686,Z4290,Z7719,Z686⟩,⟨Z1483,(R Z5318 u102 102),Z1483,Z1483⟩,⟨(R Z2400 u102 102),Z5998,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u118 Z3214 118),Z6772,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z939,(R (R (R Z4553 u36 36) u100 100) u102 102),Z939,Z939⟩,⟨Z1730,Z5452,Z1730,Z1730⟩,⟨(R u49 Z2596 49),Z6156,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R Z6998 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7240,(R u65 Z130 65)⟩,⟨(R (R Z1123 u70 70) u88 88),Z5134,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2107,(R (R Z5670 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2877,(R Z6368 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z482 u12 12),(R Z4156 u102 102),(R Z7524 u88 88),(R Z482 u12 12)⟩,⟨Z1308,(R Z5234 u90 90),Z1308,Z1308⟩,⟨Z2303,(R Z5803 u102 102),Z2303,Z2303⟩,⟨Z3073,Z6560,Z3073,Z3073⟩⟩,⟨⟨(R Z720 u80 80),Z4340,Z7765,(R Z720 u80 80)⟩,⟨Z1507,(R Z5341 u96 96),Z1507,Z1507⟩,⟨(R Z2479 u44 44),(R Z6042 u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z6887 u70 70) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z973,(R Z4612 u102 102),Z973,Z973⟩,⟨(R Z1812 u100 100),(R Z5478 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2654,Z6192,Z2654,Z2654⟩,⟨Z3500,Z7041,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7107,(R u65 Z25 65)⟩,⟨Z1000,Z4710,Z1000,Z1000⟩,⟨Z1925,(R (R Z5534 u90 90) u96 96),Z1925,Z1925⟩,⟨(R Z2698 u100 100),Z6242,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,Z7333,(R u65 Z238 65)⟩,⟨Z1189,(R Z5158 u102 102),Z1189,Z1189⟩,⟨Z2156,(R Z5736 u96 96),Z2156,Z2156⟩,⟨(R u113 Z2946 113),Z6428,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4214 u36 36) u100 100),Z7633,(R u79 Z555 79)⟩,⟨Z1392,(R (R Z5271 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2355,Z5882,Z2355,Z2355⟩,⟨Z3124,Z6660,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z768 15),Z4444,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1550 u96 96),(R Z5371 u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2532 113),(R Z6090 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z6943 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7167,(R u1 Z42 1)⟩,⟨Z1039,Z5075,Z1039,Z1039⟩,⟨Z2003,(R (R Z5554 u90 90) u102 102),Z2003,Z2003⟩,⟨(R u118 Z2788 118),Z6284,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R Z7407 u88 88),(R u79 Z343 79)⟩,⟨Z1273,Z5196,Z1273,Z1273⟩,⟨(R u108 Z2178 108),(R (R Z5766 u36 36) u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2990,Z6478,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z646 79),Z4264,Z7672,(R u79 Z646 79)⟩,⟨(R u76 Z1440 76),Z5294,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2378,Z5970,Z2378,Z2378⟩,⟨Z3177,Z6738,Z3177,Z3177⟩⟩,⟨⟨Z902,(R (R (R Z4514 u36 36) u96 96) u100 100),Z902,Z902⟩,⟨Z1631,Z5408,Z1631,Z1631⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6126,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3351,(R Z6982 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R Z7212 u88 88),(R u1 Z100 1)⟩,⟨Z1081,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1081,Z1081⟩,⟨(R (R Z2056 u8 8) u36 36),(R (R Z5615 u36 36) u100 100),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u127 Z2834 127),Z6328,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3950,(R Z7505 u88 88),(R u65 Z441 65)⟩,⟨Z1296,Z5215,Z1296,Z1296⟩,⟨(R u108 Z2274 108),(R (R Z5788 u36 36) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3025 63),Z6532,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z691,Z4300,Z7741,Z691⟩,⟨Z1494,Z5325,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6014,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3221 118),(R Z6795 u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z950,(R (R Z4564 u36 36) u100 100),Z950,Z950⟩,⟨Z1737,(R Z5461 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2621 113),Z6168,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R Z7012 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3746,Z7249,(R (R Z164 u8 8) u36 36)⟩,⟨Z1135,(R (R Z5139 u96 96) u102 102),Z1135,Z1135⟩,⟨Z2125,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),Z2125,Z2125⟩,⟨Z2884,(R Z6390 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z486 76),Z4172,(R Z7530 u88 88),(R u76 Z486 76)⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨Z2326,(R Z5810 u102 102),Z2326,Z2326⟩,⟨(R Z3094 u44 44),Z6572,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z727 15),Z4360,Z7797,(R u15 Z727 15)⟩,⟨Z1512,Z5346,Z1512,Z1512⟩,⟨(R Z2504 u80 80),(R Z6052 u70 70),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3254 127),(R Z6905 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z977,Z4632,Z977,Z977⟩,⟨Z1817,Z5501,Z1817,Z1817⟩,⟨(R Z2668 u36 36),Z6200,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3525,Z7057,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29010 ok29010)
