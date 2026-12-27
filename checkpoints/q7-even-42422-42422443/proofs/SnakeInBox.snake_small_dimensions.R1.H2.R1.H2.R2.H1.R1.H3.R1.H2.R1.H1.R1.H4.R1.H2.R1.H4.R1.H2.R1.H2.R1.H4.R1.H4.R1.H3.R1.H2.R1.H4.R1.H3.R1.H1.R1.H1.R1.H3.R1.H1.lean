import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 107764488110136) (lf 57349)) (node (lf 10773348927599102173218) (lf 918834390481076278) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99740291233316286277107722) (lf 9298167905236374257692) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 927851482454802504) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907719) (lf 3440987) (lf 9003056050843736145988) (lf 9731907719)) (node (lf 25841409253391) (lf 981896882039767116) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 113257751363624) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 101164197019656) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035172900632860393480) (lf 89619861889040) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 1134986279256391696) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057741) (lf 9297978767246163886132) (lf 68725987057741) (lf 68725987057741)) (node (lf 8255332411) (lf 8707908114877520871436) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 102265520603176) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 1080949679992406044) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1008906380142968886) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 115459861659686) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3473719) (lf 108864805060676) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 102265521111098) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 864790088797028392) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314358860) (lf 8265069198701746569292) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624270987) (lf 3309923) (lf 8707809069770579001418) (lf 13624270987)) (node (lf 1581201) (lf 1008923970718318627) (lf 1581201) (lf 1581201)) (node (lf 5839151175) (lf 7084360467899201519662) (lf 5839151175) (lf 5839151175)) (node (lf 16846315699) (lf 120955406614536) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570224147) (lf 918841536031588368) (lf 5570224147) (lf 5570224147)) (node (lf 828762948696850582) (lf 7896017190651223769104) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 8265042163909842763828) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366109) (lf 7231952429390097743908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489084556) (lf 123156241842216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369609413) (lf 7379508363183486566428) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 8855419042361449857082) (lf 7047274535) (lf 7047274535)) (node (lf 3457287) (lf 107763548586026) (lf 3457287) (lf 3457287)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 115462277578826) (lf 9463472261)) (node (lf 57728185999397) (lf 1008911876090257472) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871693) (lf 1135007169977434152) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1135020364117508174) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 3441009) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213615283) (lf 123156242038880) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120967241) (lf 8043645202929371578414) (lf 8120967241) (lf 8120967241)) (node (lf 16980549861) (lf 97865930522636) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 810737553593761820) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719541) (lf 8043645186436697161744) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 8855401024664405458996) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 8560172045895129923620) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269903) (lf 918829992434565166) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 837755300651417628) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 8855355995265201438784) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 8117396152626348228658) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 134155988795496) (lf 10134560903)) (node (lf 12550758539) (lf 927851487487967304) (lf 12550758539) (lf 12550758539)) (node (lf 12322920480632667160590) (lf 918844280247222312) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 1135039055815180400) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239499) (lf 3506553) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864357) (lf 8264843985735028801552) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139035) (lf 927837188803641390) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781943) (lf 107761535320076) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402568) (lf 1008895937198424092) (lf 101165808402568) (lf 101165808402568)) (node (lf 102816283967642) (lf 8265123208911926280208) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892515) (lf 864791192066850870) (lf 1892515) (lf 1892515)) (node (lf 140754267586798) (lf 8560280132286187012132) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1843361) (lf 963869282075574307) (lf 1843361) (lf 1843361)) (node (lf 12101532526851584983048) (lf 9298059818845317169180) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1080992019110461640) (lf 9298140903429819285568) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522847) (lf 115460666966066) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 9002893914660080746552) (lf 286739)) (node (lf 12148056197) (lf 100066497855542) (lf 12148056197) (lf 12148056197)) (node (lf 129207314784459) (lf 810743593928343592) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234301610) (lf 9298122893429356281928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 3318163) (lf 115462009143366) (lf 13490069641)) (node (lf 1360147563759878158) (lf 112161125761100) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8929206034056095482002) (lf 117655797940264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 120955406614536) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971768328) (lf 123156241842243) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 65424767508503) (lf 7600842263873569800208) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305051) (lf 837768494790950964) (lf 15101305051) (lf 15101305051)) (node (lf 16980599019) (lf 7748380198661611896868) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 107215269134376) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 6715398554930970476572) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 7527136375461634375738) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 120959433146436) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 900827140743299136) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688525) (lf 963869282075574312) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484331) (lf 963882478497087564) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 134154512400466) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 1080981569252753494) (lf 131954281660560) (lf 131954281660560)) (node (lf 7986667543) (lf 7896017207143898185774) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867123) (lf 6125057699778824273932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 981874338628845584) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 810727105817378832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353229) (lf 7600977391653600460852) (lf 16980353229) (lf 16980353229)) (node (lf 14020102025499227553884) (lf 9002839860469435924516) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 120957017759884) (lf 8053391395) (lf 120957017759884) (lf 120957017759884)) (node (lf 47834058006599) (lf 8043591149838238384156) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118569510) (lf 7527172407557188288576) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326217) (lf 115460130095146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 134153975529546) (lf 13221601413)) (node (lf 10920940896786378440740) (lf 1080969471201927232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1062970472097464516) (lf 1008908577555300392) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 1008923972329013334) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061901273753084066) (lf 131952335061104) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 189124053827656) (lf 7527172397661583638574) (lf 189124053827656) (lf 189124053827656)) (node (lf 1135041812513980596) (lf 7453313345080875483148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777044238822162438) (lf 864776894858919964) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565532897460) (lf 9298023783451228373008) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 981883682867068980) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 7748524313849688014884) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 963877534318641198) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 7896071240443822080028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 8043708263219759530048) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293461) (lf 111062620389426) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 8707755023276515573828) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1008916278633300040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776895174) (lf 1008916274136809512) (lf 130855776895174) (lf 130855776895174)) (node (lf 70926084186217) (lf 7231754255613330292744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740197) (lf 810727101253877776) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820241098) (lf 8855446057362144362542) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8121147497) (lf 7453376395475658784780) (lf 8121147497) (lf 8121147497))) (node (node (lf 101165808402568) (lf 89620667629596) (lf 101165808402568) (lf 101165808402568)) (node (lf 1126002723126591642) (lf 1134986279257047056) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 8855337975369133785142) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 93469628776486) (lf 8658067553) (lf 8658067553))) (node (node (lf 303139) (lf 1008905279020367907) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 8265060165114212745244) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 1080969471739166784) (lf 131957033582792) (lf 131957033582792)) (node (lf 3260709) (lf 134152364916786) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 8707773031077955321912) (lf 1204357)) (node (lf 30239724216359) (lf 878307492936286266) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 918829986595848232) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930661) (lf 9298140907827865796680) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3473761) (lf 8707809067571555745862) (lf 5033271307)) (node (lf 11745419407) (lf 963883583041880142) (lf 11745419407) (lf 11745419407)) (node (lf 16443482309) (lf 119854821228584) (lf 16443482309) (lf 16443482309)) (node (lf 111830139851395719213236274) (lf 107761266884616) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805715085) (lf 810737552788455440) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 8855220860888101011472) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14832853197) (lf 7896071253637961613364) (lf 14832853197) (lf 14832853197)) (node (lf 16846315707) (lf 93469494558756) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 112155286855720) (lf 1286173) (lf 1286173)) (node (lf 11953940561512800755778) (lf 7600842270470639566876) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 8855301948771138011194) (lf 15906676901) (lf 15906676901)) (node (lf 3260675) (lf 120957419880486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 111063962566726) (lf 2483101701)) (node (lf 1035927981061849222) (lf 918841539252813888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 98964099989544) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 1008918474770874444) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 15944059559941) (lf 3195245) (lf 129757942218856) (lf 15944059559941)) (node (lf 63225878470707) (lf 1135024766928781398) (lf 63225878470707) (lf 63225878470707)) (node (lf 135254360342726) (lf 9297969756748374245422) (lf 135254360342726) (lf 135254360342726)) (node (lf 13724936103172250681444) (lf 90169349013516) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3557007379) (lf 1080953530431176720) (lf 3557007379) (lf 3557007379)) (node (lf 66524279136309) (lf 8043600150440423374864) (lf 66524279136309) (lf 66524279136309)) (node (lf 9298167940976811278492) (lf 8855355988668131672116) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067245789) (lf 1343524) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 138546786926627) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 9297969746852769595420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 8265042170506912530496) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 134151828045866) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1933420) (lf 1006706695)) (node (lf 32438747488267) (lf 105561169879104) (lf 32438747488267) (lf 32438747488267)) (node (lf 8707854107422429315212) (lf 918839882200645672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 1008926171352268890) (lf 16175194347) (lf 16175194347))) (node (node (lf 13758472325) (lf 3309941) (lf 13758472325) (lf 13758472325)) (node (lf 1482805) (lf 138551552344184) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191374874) (lf 900815591039369262) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 918820090991108124) (lf 1761431) (lf 1761431)) (node (lf 67623924883483) (lf 8855337954478412857360) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892581) (lf 9298167918430513791028) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 7748542328248197529636) (lf 974959) (lf 974959))) (node (node (lf 6509830161) (lf 1080959579020197934) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 864776898415689756) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 9298086860234290741312) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 129754318340146) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 115461874925636) (lf 7305658333200028598407)) (node (lf 11476967565) (lf 1080973874818842696) (lf 11476967565) (lf 11476967565)) (node (lf 1071970524325265550) (lf 927853678659469352) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657395039200723048) (lf 90169080578056) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 101167217918116) (lf 900799095143464976) (lf 101167217918116) (lf 101167217918116)) (node (lf 1126020317460381850) (lf 1135002771931463726) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658034793) (lf 9002920912068589207564) (lf 8658034793) (lf 8658034793))) (node (node (lf 1946378251) (lf 95660598951971) (lf 1946378251) (lf 1946378251)) (node (lf 1441222253865271328) (lf 837755296490520604) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7315726437) (lf 8855355989767643299894) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 7231925408891845099558) (lf 8658034753) (lf 8658034753))) (node (node (lf 1351843) (lf 1080962877555081268) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 927827293198991388) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 7896125307828606435400) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 107764488110136) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 129754720993336) (lf 1204359)) (node (lf 56628540153895) (lf 963877535123947578) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634004080183119200394) (lf 95665565057064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 1080973869785677896) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3162467) (lf 120959835799626) (lf 10403029131)) (node (lf 1071952929991475342) (lf 113260637388878) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16376283332) (lf 1135030259721961512) (lf 16376283332) (lf 16376283332)) (node (lf 16443662515) (lf 8707754990291166740488) (lf 16443662515) (lf 16443662515))) (node (node (lf 188435) (lf 878307490117713936) (lf 188435) (lf 188435)) (node (lf 135802102669491) (lf 6862999522521609830416) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733389981) (lf 864790092555223092) (lf 121510733389981) (lf 121510733389981)) (node (lf 9298289549712696230074) (lf 97867541135396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875817996) (lf 117660831105064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940561512599404548) (lf 783712105122873372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 8043681238323460374586) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 8560280133385698639910) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 127556637229126) (lf 4630618117)) (node (lf 31338833174537) (lf 963877535526600768) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871749) (lf 918834384642424872) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484325) (lf 1135019264605880396) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797112474035109892) (lf 3342701) (lf 8707908158857985982556) (lf 9887797112474035109892)) (node (lf 102816619602099) (lf 119859854639194) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108003719927611542) (lf 8264979110216524578862) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13724936103172250566708) (lf 8560036924712169029644) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 151736094441476) (lf 85764591607836) (lf 151736094441476) (lf 151736094441476)) (node (lf 35737953542185) (lf 7379562399781945344016) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101296800) (lf 927840487338524724) (lf 15101296800) (lf 15101296800)) (node (lf 141304224653533) (lf 129753378816036) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 819750800632234030) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 8264961085922410414108) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 7600977398250670227520) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 129753781469226) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764917767) (lf 3490121) (lf 127558113624156) (lf 4764917767)) (node (lf 10994736881380117200906) (lf 1135012667535679552) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 43435743043599) (lf 1008911876090232872) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 1135026961187274842) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973579) (lf 3408249) (lf 1140973579) (lf 1140973579)) (node (lf 3557187621) (lf 7084252365015470014480) (lf 3557187621) (lf 3557187621)) (node (lf 138003542139091) (lf 8265060175009817395246) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 127552744914956) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 8265060158517142978576) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 7379562420672666271798) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 129753378816036) (lf 2105583) (lf 2105583))) (node (node (lf 12953329821) (lf 819754099167117364) (lf 12953329821) (lf 12953329821)) (node (lf 7047028805) (lf 8043681221830785957916) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 9298122889031309770816) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359007) (lf 9002902918560800620594) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3211609) (lf 134153572876356) (lf 40134926016521)) (node (lf 1941645) (lf 927853686511222860) (lf 1941645) (lf 1941645)) (node (lf 12470512451469747699730) (lf 112158239719464) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194345) (lf 93467615510536) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152566751396) (lf 981863889644093456) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332555816989) (lf 7896026217641687826484) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 129751768203276) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959644171) (lf 98966985670696) (lf 3959644171) (lf 3959644171)) (node (lf 17248559289) (lf 927827290380107804) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 8855401025763917086774) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 107763280150566) (lf 17249050865) (lf 17249050865))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 8855419025868775440412) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 918844283200045128) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 120958627840056) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 8117450199120411656248) (lf 155653)) (node (lf 10773348921001831055364) (lf 981884785264377910) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416455883) (lf 1080949680529866780) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 8043744296414825070664) (lf 16846250187) (lf 16846250187))) (node (node (lf 13490004103) (lf 3473755) (lf 9003074065242245660740) (lf 13490004103)) (node (lf 61026049810471) (lf 1008918477656555596) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309248211) (lf 1135020364117164072) (lf 16309248211) (lf 16309248211)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 89620667195420) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508531) (lf 6641611572038928285712) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555702301) (lf 7084387492795500675124) (lf 53332555702301) (lf 53332555702301)) (node (lf 8255266875) (lf 9003074034455920082956) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698127515) (lf 105557411561507) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 85769960357916) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9298167919530025418806) (lf 6778560549) (lf 6778560549)) (node (lf 17248821441) (lf 120957419880486) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3506487) (lf 111063828348996) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1135009371618508858) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 900818886352863272) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 927853681478058060) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3342691) (lf 9002956974950468698186) (lf 11476885643)) (node (lf 1974465) (lf 1008923975214694486) (lf 1974465) (lf 1974465)) (node (lf 7986667603) (lf 7379508373079091216430) (lf 7986667603) (lf 7986667603)) (node (lf 16309182643) (lf 127552476479496) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 927831143100301328) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277862) (lf 8043591143241168617488) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103322218701) (lf 8855337974269622157364) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658419804) (lf 101166076067876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120957017759898) (lf 123151745310760) (lf 120957017759898) (lf 120957017759898)) (node (lf 13758931077) (lf 7527082315773431414812) (lf 13758931077) (lf 13758931077)) (node (lf 7449927719) (lf 981886981401952314) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 108863060230186) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 120959835799626) (lf 11074084997)) (node (lf 57727112224777) (lf 1008913531800387648) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 864793387331960872) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 8265123247394833252438) (lf 7584211051) (lf 7584211051))) (node (node (lf 13758472331) (lf 3457393) (lf 13758472331) (lf 13758472331)) (node (lf 102816619585683) (lf 123158389522528) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248956272712) (lf 8265006131814288850990) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139104664461493) (lf 97865930522636) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 819744752848519196) (lf 5838659603) (lf 5838659603)) (node (lf 12416639157) (lf 8265006115321614434320) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 9298122882434240004148) (lf 876645) (lf 876645)) (node (lf 1153060609606910172) (lf 8707745998485074772004) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237135) (lf 918841538044854318) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 7379562406379015110684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 918839885153534016) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195157) (lf 8560118010396182773810) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 134156257230956) (lf 11208302727)) (node (lf 15772115115) (lf 963880282359513160) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 927851479636181032) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 6051162634893771505672) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3539321) (lf 3154239495) (lf 3154239495)) (node (lf 7852204085) (lf 8855139796094808195088) (lf 7852204085) (lf 7852204085)) (node (lf 138003407855819) (lf 8265105211006091182126) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 7748515293456293724172) (lf 16577650871) (lf 16577650871))) (node (node (lf 10738647176) (lf 1008892084880957468) (lf 10738647176) (lf 10738647176)) (node (lf 137451504287914) (lf 8855419019271705673744) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990891) (lf 9298023804341949300790) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 8707908128071660404772) (lf 2105473) (lf 2105473))) (node (node (lf 15100813457) (lf 963869282075697204) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147973) (lf 7600977378459460927516) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033582820) (lf 8855446067257749012544) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178789) (lf 120958225186866) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 108863999754296) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 107214598504502) (lf 15369412773) (lf 15369412773)) (node (lf 120410282221707) (lf 837765192095219752) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 8265123239698251857992) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 3375457) (lf 127556637229126) (lf 900799099506311300)) (node (lf 1360147563759845390) (lf 112163273244748) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14832787653) (lf 1135024762163740712) (lf 14832787653) (lf 14832787653)) (node (lf 7852679219) (lf 129751499767816) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 734172510832263184) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 7895990169053459496976) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977997) (lf 7379562419573154644020) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980599003) (lf 8117315080136474017828) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 109955994943523) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 7084333436405832597532) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 7896071256936496496698) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3440955) (lf 127556503011396) (lf 1089541)) (node (lf 819750800901554310) (lf 918839882200645667) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 981883680853491752) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726093) (lf 8265123241897275113548) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 3309929) (lf 127558113624156) (lf 1155085)) (node (lf 1466419) (lf 1080981571400237142) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 8264952088618760306734) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306159669) (lf 90169349013516) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 9297969740255699828752) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 7896125296833490157620) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347548) (lf 107763145932836) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 270363) (lf 10939727912) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 8264952078723155656732) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040927463) (lf 7600959383852160712768) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 120957688315946) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 1720402) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 1080971125838446656) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 990904631520952460) (lf 1080966172666970152) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960495) (lf 9298167937122211463254) (lf 7449960495) (lf 7449960495))) (node (node (lf 13758505101) (lf 3539315) (lf 13758505101) (lf 13758505101)) (node (lf 8929043885775664726162) (lf 131954482544752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 7896107279136445759534) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 101164465455116) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 878307490923020316) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 7527172381168909221904) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 9298140896832749518900) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 8707755005684329529380) (lf 1056879) (lf 1056879))) (node (node (lf 4362346525) (lf 981880387217866798) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 8043645193033766928412) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8265069192104676802624) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 1458226) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 111063828348996) (lf 11208417415)) (node (lf 1400997) (lf 1008916280780783688) (lf 1400997) (lf 1400997)) (node (lf 113813011087502) (lf 1080973869248479272) (lf 113813011087502) (lf 113813011087502)) (node (lf 13577380161132323242088) (lf 8559919828922833928200) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 819734300642836496) (lf 134702591025331) (lf 134702591025331)) (node (lf 990912328639266970) (lf 1008901982096457774) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8121131113) (lf 8707754992490189996044) (lf 8121131113) (lf 8121131113))) (node (node (lf 12349341832) (lf 107212853674012) (lf 12349341832) (lf 12349341832)) (node (lf 1581121) (lf 783712100156768284) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 900819989085880374) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 7453250308979743342630) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 127556839325892) (lf 8855355975473992138780) (lf 127556839325892) (lf 127556839325892)) (node (lf 131957033566408) (lf 9298239982621621616704) (lf 131957033566408) (lf 131957033566408)) (node (lf 3309861) (lf 8707809056576439468082) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 115461069619256) (lf 1335429)) (node (lf 25841275035655) (lf 918836589504331834) (lf 25841275035655) (lf 25841275035655)) (node (lf 129206509461643) (lf 927837185984806952) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722662989) (lf 8855446071655795523656) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885902347) (lf 3490145) (lf 8707908146763358076998) (lf 2885902347)) (node (lf 16040452263) (lf 1008919577168183374) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259268) (lf 1135026961187029032) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 819744752043212816) (lf 10805715081) (lf 10805715081)) (node (lf 11437512781245968597014) (lf 783705508053106704) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16980353243) (lf 8043645206227906461748) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 97867541135396) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378253) (lf 113260637044776) (lf 1946378253) (lf 1946378253)) (node (lf 11953832472922519257092) (lf 7895990175650529263644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 864793391090106426) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1622086) (lf 4630585349)) (node (lf 31338833174565) (lf 927847087293972544) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468941) (lf 1135006070465789992) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980517101) (lf 9298167931624653324364) (lf 16980517101) (lf 16980517101))) (node (node (lf 42333143965709) (lf 3244397) (lf 134155988795496) (lf 42333143965709)) (node (lf 63225878437907) (lf 1008926174237950042) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211594469526) (lf 7527091332868290822190) (lf 118211594469526) (lf 118211594469526)) (node (lf 13724936103172250681396) (lf 8560027917512914272268) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3557007365) (lf 89619862323216) (lf 3557007365) (lf 3557007365)) (node (lf 35737953558569) (lf 8264961079325340647440) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 918833288083767348) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 115459727441956) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 138549404860456) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 7084369465202851627036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 8855337980866691924032) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 7748524317148222898218) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1998964) (lf 1543577607)) (node (lf 58827831894059) (lf 107215269593152) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097415308) (lf 927847081589604392) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 9298167939321234718810) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758603405) (lf 3342709) (lf 13758603405) (lf 13758603405)) (node (lf 31339638579237) (lf 702640709391581200) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191309338) (lf 7600977388355065577518) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8121147447) (lf 1146892) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 918823944650850332) (lf 12282159251) (lf 12282159251)) (node (lf 1414197357163462698) (lf 900799098364952592) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1925349) (lf 1080962874669400116) (lf 1925349) (lf 1925349)) (node (lf 1720445434587955310) (lf 115459727441956) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 6510092321) (lf 95668451344430) (lf 6510092321) (lf 6510092321)) (node (lf 7047028807) (lf 9298023790048298139676) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 8265105220901695832128) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473693) (lf 134152364916786) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3277139) (lf 120959433146436) (lf 1122313)) (node (lf 15906201765) (lf 109962102505544) (lf 15906201765) (lf 15906201765)) (node (lf 1728595) (lf 981896874993221672) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 91268592222216) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296319140) (lf 918813493921382416) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 7084369478396991160372) (lf 1810525) (lf 1810525)) (node (lf 8121032761) (lf 115458116829196) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959660571) (lf 95668450738216) (lf 3959660571) (lf 3959660571)) (node (lf 175930450911264) (lf 864776894657396764) (lf 175930450911264) (lf 175930450911264)) (node (lf 7852597349) (lf 918834387595395126) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 101166210285606) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 1080962874132160564) (lf 1368227) (lf 1368227)) (node (lf 127556839325832) (lf 8265105201110486532124) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960491) (lf 8043699260418551283784) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 108863999754296) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 134152767569976) (lf 1335431)) (node (lf 30239724199943) (lf 981886984287633466) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058123378647646346) (lf 1135002771930857512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 9298239987019668127816) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476770955) (lf 3195235) (lf 127556905664586) (lf 11476770955)) (node (lf 1581231) (lf 113262784872526) (lf 1581231) (lf 1581231)) (node (lf 134155184259268) (lf 131949449314344) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880275) (lf 111059801817096) (lf 16577880275) (lf 16577880275))) (node (node (lf 221203) (lf 900799095143424016) (lf 221203) (lf 221203)) (node (lf 101717107859607) (lf 7084360451406527102992) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 9298023803242437673012) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 7748434241857140441124) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 119857706909736) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758963909) (lf 9297942725255005323292) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 8265042167208377647162) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 97867943788586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3506497) (lf 129755660517446) (lf 303109)) (node (lf 57728185999399) (lf 981890282822516800) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713566560397) (lf 1008906378532012072) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 963883578008715342) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940491) (lf 3285391) (lf 9003074085033454960744) (lf 9731940491)) (node (lf 100617462112403) (lf 1135026963804553306) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510272585) (lf 7379562416274619760686) (lf 6510272585) (lf 6510272585)) (node (lf 16980549875) (lf 93467883945996) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243022086335774724) (lf 89620666974236) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 66524816023605) (lf 7527136352371890192400) (lf 66524816023605) (lf 66524816023605)) (node (lf 140752589652128) (lf 9298086853637220974644) (lf 140752589652128) (lf 140752589652128)) (node (lf 139104664527069) (lf 134151425392676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 837765199141748782) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 819740902141902876) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 7896125303430559924288) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 134151828045866) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 129757136912476) (lf 4765048839)) (node (lf 12550791339) (lf 1135014321366990912) (lf 12550791339) (lf 12550791339)) (node (lf 1504262753983479878) (lf 1080969471201902632) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16040943791) (lf 1080987063925211232) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 3424633) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412517) (lf 7379400270195359711248) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439131) (lf 8855355985369596788782) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880279) (lf 129751768203276) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 963859940924637212) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 8855355968876922372112) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 7527136373262611120182) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 134151425392676) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 837768497676632116) (lf 15100813469) (lf 15100813469)) (node (lf 4899512329) (lf 8265042150715703230492) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205353373736) (lf 8265123235300205346880) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408159) (lf 111062620389426) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 8707809066472044118084) (lf 9740205138888510980100)) (node (lf 15906152589) (lf 963882481382768716) (lf 15906152589) (lf 15906152589)) (node (lf 12470512453668770955282) (lf 1135019264605519912) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16175177961) (lf 97865662087176) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 134152768102564) (lf 1008885487810969616) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725718605901) (lf 8264961099116549947444) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615723) (lf 134149814779916) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 98960543219752) (lf 6107389979) (lf 6107389979)) (node (lf 17248559265) (lf 963856087935942684) (lf 17248559265) (lf 17248559265)) (node (lf 7315693637) (lf 963870383869182006) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 108862791794726) (lf 17249050849) (lf 17249050849))) (node (node (lf 29139809902597) (lf 837769597188259894) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979639883) (lf 981870488727535644) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 9298077857433082495048) (lf 15906726091) (lf 15906726091)) (node (lf 3506473) (lf 127555697705016) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 8560172056890246201400) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129206509478091) (lf 9298239962830412316700) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 8265105225299742343240) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731907717) (lf 3490139) (lf 7748542346939895201862) (lf 9731907717)) (node (lf 1360112928808026126) (lf 1008918479804039244) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14698569875) (lf 1008923970718318632) (lf 14698569875) (lf 14698569875)) (node (lf 7986913395) (lf 107761266884616) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971784716) (lf 10939293736) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772698647) (lf 7379481334988652527632) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057693) (lf 8264979113515059462196) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 91270471270436) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 105564055535656) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 1134992876326158364) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 9298239977124063477814) (lf 15906709733) (lf 15906709733)) (node (lf 1157563658807279808) (lf 127554489745446) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1335443) (lf 3522871) (lf 1605700) (lf 1335443)) (node (lf 100617059360903) (lf 900825483422728227) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 918833285130780712) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 8265105227498765598796) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 3539303) (lf 9003074068540780544074) (lf 13624369291)) (node (lf 1974417) (lf 1008923970718318659) (lf 1974417) (lf 1974417)) (node (lf 5839151127) (lf 7527082325669036064814) (lf 5839151127) (lf 5839151127)) (node (lf 9224480056519836713138) (lf 129751499767816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 8264952072126085890064) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890863261) (lf 900818889574252596) (lf 123709890863261) (lf 123709890863261)) (node (lf 14020102025499227619436) (lf 8117396144929766834212) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 990879889489084556) (lf 123158389325864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 7600869292068403839004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1008908579166224442) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 111062083518506) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 127556905664586) (lf 13221568645)) (node (lf 57728185999369) (lf 1080969471201902627) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 900822184887795752) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 981902374564741206) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940485) (lf 3482023) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 1135030262339436640) (lf 133603213598867) (lf 133603213598867)) (node (lf 189122443133000) (lf 864786794020339758) (lf 189122443133000) (lf 189122443133000)) (node (lf 16980549813) (lf 101164465455116) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659591) (lf 837759151358033948) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 8855301925681393827856) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 8265123228703135580212) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 9002893903664964468772) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 87971266216078) (lf 927837191689322542) (lf 87971266216078) (lf 87971266216078)) (node (lf 8486430125394151096454) (lf 7527136358968959959068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 9298077853035035983936) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 107764085456946) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 7453376426261984362564) (lf 13355786375)) (node (lf 15771984011) (lf 963880284506996808) (lf 15771984011) (lf 15771984011)) (node (lf 113813078204559) (lf 963880277192015912) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 7852171301) (lf 702640714760290320) (lf 7852171301) (lf 7852171301)) (node (lf 120410684874907) (lf 8855401021365870575662) (lf 120410684874907) (lf 120410684874907)) (node (lf 1112522164304265398) (lf 8560172032700990390284) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12349341846) (lf 1008913529384468508) (lf 12349341846) (lf 12349341846)) (node (lf 137451504287898) (lf 981863891657768976) (lf 137451504287898) (lf 137451504287898)) (node (lf 1925315) (lf 7527172402059630149686) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 9003056033251550101540) (lf 8658067577) (lf 8658067577))) (node (node (lf 15101075617) (lf 963877534721294388) (lf 15101075617) (lf 15101075617)) (node (lf 110514274869385) (lf 7896125283639350624284) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 1008911877701107776) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195173) (lf 127555295051826) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 111063023042616) (lf 1106053)) (node (lf 1026919682161262724) (lf 1135007172595253302) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206375243915) (lf 864786790262095912) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930667) (lf 8855419050058031251528) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3408225) (lf 129755660517446) (lf 1138699)) (node (lf 11745452199) (lf 1135019267223158860) (lf 11745452199) (lf 11745452199)) (node (lf 16443482323) (lf 1008926169741606952) (lf 16443482323) (lf 16443482323)) (node (lf 7986896947) (lf 134149546344456) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956873) (lf 89619861667856) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258023) (lf 8043564121643404345360) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 7527136372163099492404) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 6567806592340562624548) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 109955995164712) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 7379481341585722294300) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 8043645209526441345082) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3506491) (lf 129755526299716) (lf 872488965)) (node (lf 1035927981531652258) (lf 918839888039215168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 1008905279020367912) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 9298140910026889052236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559947) (lf 3342697) (lf 129757136912476) (lf 15944059559947)) (node (lf 32439284441139) (lf 117658683899990) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 8855247898978539700270) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867109) (lf 7231862344203410636812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 7527091316375616405520) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 8043699249423435006004) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025498824900700) (lf 108862657576996) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 270359) (lf 8053612584) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 8855247889082935050268) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 7896107289032050409536) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 127554758180906) (lf 3244301) (lf 3244301)))) (node (node (node (lf 882795696314450053) (lf 3162439) (lf 1802332) (lf 882795696314450053)) (node (lf 10920940896786378424328) (lf 105561169854499) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1062962225558880396) (lf 102262634922024) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 1080981566367072342) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246853) (lf 3178869) (lf 10537246853) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 1135039058432458864) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 8265042160611307880494) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147507) (lf 8707691942095406694412) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237127) (lf 900809546141335580) (lf 1237127) (lf 1237127)) (node (lf 32439015923739) (lf 8043681215233716191248) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 8855446060660679245876) (lf 942115) (lf 942115)) (node (lf 1007735) (lf 9002902910864219226148) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 1008901984982138926) (lf 6509830173) (lf 6509830173)) (node (lf 4899528773) (lf 8265006121918684200988) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 8855365002464456196160) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326231) (lf 120958225186866) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 7748542345840383574084) (lf 13355901063)) (node (lf 1400973) (lf 1080973869248479267) (lf 1400973) (lf 1400973)) (node (lf 130855776895118) (lf 109959216431144) (lf 130855776895118) (lf 130855776895118)) (node (lf 1657386792662171752) (lf 6567779555349635563528) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573477) (lf 837748699420753936) (lf 134702322573477) (lf 134702322573477)) (node (lf 1126020867820241050) (lf 9298167915131978907694) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 66528306077753) (lf 111060070252556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 1134996726765027356) (lf 1269787) (lf 1269787)) (node (lf 175926222979104) (lf 810733698323644444) (lf 175926222979104) (lf 175926222979104)) (node (lf 8929278100447367282850) (lf 7600977392753112088630) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 93469628776486) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 1008905279020490804) (lf 352291) (lf 352291)) (node (lf 110514207752328) (lf 918820093944234012) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 1135012667536113728) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 8560280139982768406578) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 120958627840056) (lf 1597573)) (node (lf 56628003282983) (lf 918841538850160698) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478226456770) (lf 981880382318559272) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930637) (lf 1008916275747618888) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 3514795) (lf 9003074066341757288518) (lf 5033517067)) (node (lf 16040452239) (lf 1008919579315667022) (lf 16040452239) (lf 16040452239)) (node (lf 14765670596) (lf 1080987063388209192) (lf 14765670596) (lf 14765670596)) (node (lf 16846332147) (lf 8707745983091911983112) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 837759150552727568) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 9297942718657935556624) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 8265006135112823734324) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 7305712384087305895972) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830093) (lf 113254932701224) (lf 2214830093) (lf 2214830093)) (node (lf 97926681079912863791333380) (lf 8264925057125391384604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 9298023806540972556346) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 129753513033766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3408193) (lf 115462009143366) (lf 106501)) (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 864791188308672552) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177933) (lf 1080976068808933452) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 134156257230956) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 1008926176385433690) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135254360342678) (lf 8264961095818015064110) (lf 135254360342678) (lf 135254360342678)) (node (lf 13724918087124272316468) (lf 91268860657676) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 151734483828740) (lf 107212048367632) (lf 151734483828740) (lf 151734483828740)) (node (lf 66524816023607) (lf 7379535378184181071888) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337444088905760) (lf 9298077846437966217268) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 141304224719085) (lf 120957285662756) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 138546787147816) (lf 188431) (lf 188431)) (node (lf 118211393167559) (lf 7379517370382741323804) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 900825486644019264) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 7748542331546732412970) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 127557442535506) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 1135012667535654947) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1695823) (lf 963875879145439272) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1080983765390327898) (lf 16175194319) (lf 16175194319))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3825639475) (lf 6420169578360718196752) (lf 3825639475) (lf 3825639475)) (node (lf 12765696388194831515674) (lf 7896125293534955274286) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 7986896951) (lf 115458116829196) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 918820090991370268) (lf 14429642899) (lf 14429642899)) (node (lf 1414197357163462682) (lf 9298059812248247402512) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1990885) (lf 9298239976024551850036) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 120957285662756) (lf 2105595) (lf 2105595))) (node (node (lf 1319069) (lf 107214061633582) (lf 1319069) (lf 1319069)) (node (lf 4899528713) (lf 7527172387765978988572) (lf 4899528713) (lf 4899528713)) (node (lf 108807456308923179341512744) (lf 8855401031261475225664) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490077) (lf 107764085456946) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541129293831) (lf 3293523) (lf 127556503011396) (lf 22541129293831)) (node (lf 1351821) (lf 109964249989192) (lf 1351821) (lf 1351821)) (node (lf 63228026216531) (lf 1008918473160097832) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192107241) (lf 91268592222216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 134152768102578) (lf 927820693310341136) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555817037) (lf 7379517383576880857140) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643749955258445950943288) (lf 120955675049996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 95662008287272) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865271328) (lf 900805692213231644) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7047258181) (lf 8265069186607118663734) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 101166210285606) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400995) (lf 98966986227764) (lf 1400995) (lf 1400995)) (node (lf 127556839309448) (lf 963856090218020892) (lf 127556839309448) (lf 127556839309448)) (node (lf 7181262891) (lf 8265060189303468556360) (lf 7181262891) (lf 7181262891)) (node (lf 3375401) (lf 1507384) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 8560280143281303289912) (lf 1597575)) (node (lf 56628540203047) (lf 1008908582051905594) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 819754091852234792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 1135017065582624840) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624254603) (lf 3228003) (lf 129755928952906) (lf 13624254603)) (node (lf 1433745) (lf 1135020366734786638) (lf 1433745) (lf 1433745)) (node (lf 16376365252) (lf 1135039055815114792) (lf 16376365252) (lf 16376365252)) (node (lf 16577880243) (lf 8707773004689676255240) (lf 16577880243) (lf 16577880243))) (node (node (lf 417811) (lf 900799095143686160) (lf 417811) (lf 417811)) (node (lf 135802102669479) (lf 7379508356586416799760) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 7527172400960118521908) (lf 15101305037) (lf 15101305037)) (node (lf 68727732084845) (lf 8560090981101837107236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506840682637) (lf 119852807774248) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369576645) (lf 6715425576528734748700) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 8855337977568157040698) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 97867943788586) (lf 3482023) (lf 3482023)))) (node (node (node (lf 565253) (lf 3522881) (lf 134153707094086) (lf 565253)) (node (lf 57727112241161) (lf 981891934036115520) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629963) (lf 1080963973643681832) (lf 130306960629963) (lf 130306960629963)) (node (lf 16980484301) (lf 1008919574282502222) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787531) (lf 3375473) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945179827) (lf 1080987066810892384) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120967255) (lf 7527136368864564609070) (lf 8120967255) (lf 8120967255)) (node (lf 139104664576181) (lf 93467883945996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 151736094523396) (lf 85766403588124) (lf 151736094523396) (lf 151736094523396)) (node (lf 66524279119913) (lf 7600923328666862616592) (lf 66524279119913) (lf 66524279119913)) (node (lf 140752589652128) (lf 8043744285419708792884) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445872513900345131228) (lf 7453367401470543560740) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 864786796906020910) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 7379535384781250838556) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 8043699256020504772672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 101167015591986) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79187223900077411688054791) (lf 3244363) (lf 134155183489116) (lf 79187223900077411688054791)) (node (lf 11745452171) (lf 918844286085726280) (lf 11745452171) (lf 11745452171)) (node (lf 1504262753983479822) (lf 105561169854504) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16040911055) (lf 9298240000213807661152) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 7852171315) (lf 7526974222785304559632) (lf 7852171315) (lf 7852171315)) (node (lf 138003542139083) (lf 918829989548884014) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880247) (lf 134149814779916) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 963877533110681628) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109979) (lf 918813496874467344) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 8265006136212335362102) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 8707809048879858073636) (lf 2056431) (lf 2056431))) (node (node (lf 1319057) (lf 918833285130780707) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 8855337961075482624028) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8855419045659984740416) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 7748542335944778924082) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152082650513412) (lf 3359067) (lf 8560280149878373056580) (lf 9740205152082650513412)) (node (lf 129753781928076) (lf 963882483530252364) (lf 129753781928076) (lf 129753781928076)) (node (lf 14698602707) (lf 963883575726948392) (lf 14698602707) (lf 14698602707)) (node (lf 17248952557) (lf 97865662087176) (lf 17248952557) (lf 17248952557))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 1080943082922639376) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 8855256909476329340980) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 8707809035685718540300) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 100059182333987) (lf 10537361555) (lf 10537361555)) (node (lf 140750441873568) (lf 981870486713860124) (lf 140750441873568) (lf 140750441873568)) (node (lf 7315693605) (lf 981884782378696758) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 111061815083046) (lf 17249050817) (lf 17249050817))) (node (node (lf 55528894308389) (lf 864791194952532022) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081278475) (lf 9298140883638609985564) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 8265069196502723313736) (lf 15906726059) (lf 15906726059)) (node (lf 3522857) (lf 134152767569976) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155659) (lf 3326251) (lf 8707746009480191049784) (lf 155659)) (node (lf 10773348927598900822020) (lf 1080963977066709046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813212455051) (lf 1134992876326813724) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 8855401035659521736776) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004101) (lf 3539291) (lf 8707773038774536716358) (lf 13490004101)) (node (lf 1360147563759878182) (lf 1080976073842098252) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 16309182611) (lf 1080981565829988392) (lf 16309182611) (lf 16309182611)) (node (lf 8255348851) (lf 1114120) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224996691971784712) (lf 102265520676922) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424767508519) (lf 7527055287578597376016) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718491165) (lf 8855274923874838855732) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599027) (lf 91270471270436) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 105557613084712) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 6641611578635998052380) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 7379562422871689527354) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 129753513033766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3359035) (lf 115461874925636) (lf 1597587)) (node (lf 127005875364007) (lf 900825489529700416) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 927840484519739432) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127639757) (lf 8855401037858544992332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3178857) (lf 129756465823826) (lf 13624500363)) (node (lf 16174817425) (lf 1008923977362178134) (lf 16174817425) (lf 16174817425)) (node (lf 5839052823) (lf 7600869301964008489006) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 134149546344456) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 8855247882485865283600) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218653) (lf 9298059832039456702516) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227619420) (lf 8560118002699601379364) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 120956816408716) (lf 131952334995496) (lf 120956816408716) (lf 120956816408716)) (node (lf 1630279) (lf 7896017197248293535772) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 9298239979323086733370) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 1392682) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 129755928952906) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 1080969474624847936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130305886822541) (lf 918836583665713192) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 8855446079352376918102) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279629) (lf 3506545) (lf 10537279629) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 1135030264486920288) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 189124053745736) (lf 9298023799943902789678) (lf 189124053745736) (lf 189124053745736)) (node (lf 16443547829) (lf 7231952416195958210572) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 864770301345923088) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 8855419039062914973748) (lf 876647) (lf 876647)) (node (lf 1153060609204256988) (lf 108862657576996) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1318945) (lf 963865988708352046) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 7600923335263932383260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 7896134310629814681664) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277077) (lf 108863597101106) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 108864805060676) (lf 11208351879)) (node (lf 102816082649227) (lf 981894683016511560) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532684431) (lf 981894675969933352) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 76974940848136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 11363716797751741530148) (lf 783705503087001616) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 138003407855771) (lf 963865985822670894) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528440393833) (lf 9002893890470824935436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12349259912) (lf 1080953531236483100) (lf 12349259912) (lf 12349259912)) (node (lf 137451504222362) (lf 1008885489422041104) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925283) (lf 8265042165009354391606) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 9003074047650059616292) (lf 8658067569) (lf 8658067569))) (node (node (lf 1335331) (lf 981883685752750132) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 8043699236229295472668) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 9298167925027583557696) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227941) (lf 129754318340146) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 8117477220718175928376) (lf 1138821)) (node (lf 1368103) (lf 864793393975787578) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 900815587817930792) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478797) (lf 981894677983346760) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885787659) (lf 3440993) (lf 134153707094086) (lf 2885787659)) (node (lf 11745452175) (lf 1135019269370642508) (lf 11745452175) (lf 11745452175)) (node (lf 16443400389) (lf 1080983764853276712) (lf 16443400389) (lf 16443400389)) (node (lf 7718199347) (lf 7305793433487435923464) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940489) (lf 783715955024183312) (lf 9731940489) (lf 9731940489)) (node (lf 11437512781245968695334) (lf 8264925050528321617936) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123709890977949) (lf 7600923348458071916596) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 93469494558756) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 112161125400616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 7527055294175667142684) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8265006138411358617658) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 115459861659686) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73733) (lf 3522875) (lf 134153572876356) (lf 73733)) (node (lf 1035923583015338118) (lf 918839882200670272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 1080962874132037672) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 8855446073854818779212) (lf 16175177957) (lf 16175177957))) (node (node (lf 42333143932939) (lf 3178861) (lf 134155183489116) (lf 42333143932939)) (node (lf 32439284424723) (lf 117660831383638) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 810743598491795502) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 7453223273088327909388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 945853788618670227) (lf 1008913528579162128) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772813353) (lf 7896026197850478526480) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053652125) (lf 8265060178308352278580) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067245805) (lf 111061680865316) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 13087211560) (lf 270351) (lf 270351)) (node (lf 56630687883271) (lf 810733702887145500) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 8043681241621995257920) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 129753781469226) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1900648) (lf 1105927)) (node (lf 1400875) (lf 105564055994432) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 900825483422728232) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449731119) (lf 1135024762164019286) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479093893) (lf 3277173) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929061901273685835922) (lf 138549404860536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765561280206010400794) (lf 8855337970971087274030) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8121147495) (lf 107761535320076) (lf 8121147495) (lf 8121147495))) (node (node (lf 1499287) (lf 900827138327379996) (lf 1499287) (lf 1499287)) (node (lf 67623924949035) (lf 8265042144118633463824) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 1008905280631341108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 111061680865316) (lf 1007727) (lf 1007727))) (node (node (lf 4362346513) (lf 1008913530592428078) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 8855301932278463594524) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 927847084408291392) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 127555295051826) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 9002920942854914785348) (lf 13356032135)) (node (lf 1941675) (lf 1080973869248479299) (lf 1941675) (lf 1941675)) (node (lf 130855776862350) (lf 1135017065582231592) (lf 130855776862350) (lf 130855776862350)) (node (lf 1657395039200723052) (lf 7231862342004387381256) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 864770297587630096) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020867820175514) (lf 1080959576134516782) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8121131065) (lf 7748542315054057996300) (lf 8121131065) (lf 8121131065))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 1946378259) (lf 1946378259)) (node (lf 175930450911288) (lf 819740897712603164) (lf 175930450911288) (lf 175930450911288)) (node (lf 1876069) (lf 8265060179407863906358) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 97867675353126) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 1080962874132037667) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 9298077833243826683932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 7600977402648716738632) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 9003056040948131495986) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 127555697705016) (lf 1138823)) (node (lf 30239321546759) (lf 927843788759089210) (lf 30239321546759) (lf 30239321546759)) (node (lf 8043708269824413548682) (lf 1008901980485435432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792429645) (lf 9298167929425630068808) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9597722763) (lf 3539297) (lf 115462277578826) (lf 9597722763)) (node (lf 96218744414351) (lf 1080977171206242382) (lf 96218744414351) (lf 96218744414351)) (node (lf 16376365266) (lf 123153356161064) (lf 16376365266) (lf 16376365266)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 864780748316999696) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 6715425569931664982032) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766861) (lf 8855301945472603127860) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846119099) (lf 7453286336677250744356) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361933) (lf 117658683621416) (lf 6241361933) (lf 6241361933)) (node (lf 11953940559313576148996) (lf 8855220867485170778140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 7527172404258653405242) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 134151559610406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 120959567364166) (lf 2483134469)) (node (lf 57727112241189) (lf 963875884313002048) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849541) (lf 900819985864507432) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 9298239989218691383372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797105876965343236) (lf 3309933) (lf 9003074072938827055186) (lf 9887797105876965343236)) (node (lf 92487031319405306755432466) (lf 1080983768276009050) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135254360244374) (lf 9297978763947629002798) (lf 135254360244374) (lf 135254360244374)) (node (lf 13724936101522781798452) (lf 91268860657676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 151736094523410) (lf 1134996725959720976) (lf 151736094523410) (lf 151736094523410)) (node (lf 66524279136297) (lf 8043618164838932889616) (lf 66524279136297) (lf 66524279136297)) (node (lf 17181712604) (lf 8265069185507607035956) (lf 17181712604) (lf 17181712604)) (node (lf 141304224719069) (lf 127554355527716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1288047087359016974) (lf 810743601377476654) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 127007486189767) (lf 7527091322972686172188) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 9298059838636526469184) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 127554758180906) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 134154512400466) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 1135012670153392192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 61028197556295) (lf 981890277923356712) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 9298239996915272777818) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 6641530507245635469328) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 8043699246124900122670) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986798647) (lf 120955675049996) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 918841536836894748) (lf 12282159239) (lf 12282159239)) (node (lf 1414197357163397146) (lf 7896125277042280857616) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1876163) (lf 1135006070466347060) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 127554355527716) (lf 2105591) (lf 2105591))) (node (node (lf 10805813393) (lf 1135002774548742190) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 7896107269240841109532) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 963875881427320896) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522845) (lf 108863597101106) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541129293829) (lf 3342675) (lf 129755526299716) (lf 22541129293829)) (node (lf 1941669) (lf 1135017070347386952) (lf 1941669) (lf 1941669)) (node (lf 50033618214931) (lf 1080976068271767592) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194349) (lf 93467615510536) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 3383707) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319140) (lf 963849490866176016) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057755) (lf 7527091336166825705524) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 127552744914956) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 98959536488483) (lf 3959644179) (lf 3959644179)) (node (lf 12953526433) (lf 918820090991149084) (lf 12953526433) (lf 12953526433)) (node (lf 7047258149) (lf 8265105215404137693238) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 8117396146029278461990) (lf 8657838145) (lf 8657838145))) (node (node (lf 1466531) (lf 107214464286772) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 8265123215508996046876) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8855355999663247949896) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 115461069619256) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 8707854095871248138296) (lf 1204363)) (node (lf 56628540137479) (lf 1080966176089964602) (lf 56628540137479) (lf 56628540137479)) (node (lf 1679437) (lf 837768490630152232) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 7896134317226884448332) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 3260771) (lf 134153975529546) (lf 11476787339)) (node (lf 1974447) (lf 981902379597906006) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 138546787581992) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 115457848393736) (lf 16846315731) (lf 16846315731))) (node (node (lf 679955) (lf 918823943845543952) (lf 679955) (lf 679955)) (node (lf 135801968418983) (lf 7527082309176361648144) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 7896107282434980642868) (lf 16980386013) (lf 16980386013)) (node (lf 70926889558125) (lf 101166076067876) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87971467575436) (lf 123151745089571) (lf 87971467575436) (lf 87971467575436)) (node (lf 13490495621) (lf 7084360458003596869660) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 8265105217603160948794) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 101166478721066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1654858) (lf 4630814725)) (node (lf 31338833158153) (lf 1008911880586788928) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793849485) (lf 100063611633704) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007368016167116) (lf 9298167932724164952142) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537246859) (lf 3408241) (lf 10537246859) (lf 10537246859)) (node (lf 102816485367955) (lf 1080987068958376032) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120885321) (lf 7896071250339426730030) (lf 8120885321) (lf 8120885321)) (node (lf 16443662517) (lf 6789203536828359393292) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 7896071233846752313360) (lf 66524816023593) (lf 66524816023593)) (node (lf 17181712544) (lf 8265105214304626065460) (lf 17181712544) (lf 17181712544)) (node (lf 1153060609606975724) (lf 107763145932836) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269911) (lf 878307492130979886) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 8855274910680699322396) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 8265060184905422045248) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 101167015591986) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 129757942218856) (lf 9597689991)) (node (lf 15772016811) (lf 918844288233209928) (lf 15772016811) (lf 15772016811)) (node (lf 1504262753983447054) (lf 1135012667535654952) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040911023) (lf 1135030259722158176) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3473785) (lf 5301739535) (lf 5301739535)) (node (lf 3825639461) (lf 8043483056850111528976) (lf 3825639461) (lf 3825639461)) (node (lf 121510733373595) (lf 7896134300734210031662) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458889) (lf 981874339434151964) (lf 12416458889) (lf 12416458889)) (node (lf 138001260044443) (lf 8043744265628499492880) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 8855301946572114755638) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 9002956954059747770404) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 918833285130903604) (lf 1581217) (lf 1581217)) (node (lf 7047028745) (lf 900805695434719260) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388489) (lf 981890279936835648) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 9002920932959310135346) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300036) (lf 3391835) (lf 8707908145663846449220) (lf 9740205152083120300036)) (node (lf 1433647) (lf 981896879892283468) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1008919572671741992) (lf 16309215443) (lf 16309215443)) (node (lf 17248952553) (lf 7231952413996934955016) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 79172890591248) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 819754096281436212) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 8560280119092047478796) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 100066497314856) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 1008892084880736284) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8855446061760190873654) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 1359910) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773132748219717271556) (lf 878307492667850806) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99740291179273090748661770) (lf 1008892086491807772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 8855365006862502707272) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 7453367412465659838520) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p37523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58a40fc8dd103d485603381c4a427096c1b052118302067a907c22b045a00342a8820ca41b1ad41cb920b90922342904c11d23cd481e28e8d4ea40b1f2446846238c4618b42b6520380c601bc1f8520180de16ec1e451ff83ee1c3438382ce81e703cc0778028872f0dfc1cb51fd8abe00748aa51fb829e0c9229dc51f0a7543060c490c0a3f305448ef51f78316039c0e251f58b0a179a3ebc83f0fad47ce38683628ca716c42f346518ca619442b651f1829e0c828f7c88f11b7237446d51ed818e069a8f5c5b10bc53bc621184311de147a63ab875b0e79479e1bf803d027246441cb51e5871a0e1c24c51e382fe02fc0cf51e18ef218cc39f51df8dbe0eec25b51dd987e471c8edc6df096d47660f08164a3af1de489391c50ad947561c586070ad9474e0f0877b0a75201e4188806a3a305848e7c1d5037e068a8e6d1c5238d472e167802904ce47260c48366a38f018c11851c58b7216d43b042b583de0ad20b0c1d502c1470e3868364a24f1de489351c18efa0df2455c59f00ae175c03e88ab0f4f22243d351bf83ba05a28dec14f064d46ee0f985b1045943760ef837c901303743248773227e19c43cdd0dd1011169606e828a84471694346830d0a9e088c3cd88a2a3731c341b351b7830206928dac7650d5e1c9a32fc65f0cb615b28d9c1ed011e09628d8c77f0a7d461e6a98d49230e355a8d7c3dd0aea0e5a8d6c8a90f5546ae3b38726a353054425a50db870617d486d91a0a34f00e41cc51a5837206fc0b151a38d2a1a641b151a183da025412c519f8d2e12521ccc57b07311e26218857b0be20dfc0f6808f00721e22424c889109146760dc81bf02d1466e2cb804b041946662ca86c8a32f047c01d82e521ee465687781388f9322243e451938cfe19e43b0519190961f2e41887caa31f1d743aa85910b161a028c6c55b0aba1c628c5c5530aaa1c6261fc5bb187d2276076846c90031e0c0f2837c8fe31df43a147bb83a21dcc32480dd0696222c44888f7118a1f6440488f50f76230c8c4828b020a041c3378671049e168402a808f005a17c42b88259100a200444488d50f2a22743f8800b0a9e088c0a086d5036e1d4c0b686f706cd462632480dd0511461e3b386fd0c2a13ec39491858cde460e47588ed117d46063b58370a2ff1dcc29a517d84ea3b3a8bdc8a90fc545e6345811d02720ad48bbc8130f8145c63c19170a2eb0a6405080f7083145ce04a825690272394409517183ca14fa8b7d16f0b0215f4841516f9e8615e47a2416b82d641dc2bf90b482d715e42bd907882cf059c0dd816aa2db04b4244516b83da07bc7ce422f83e601bc149822ea2d30c5461f5167813a105a8b2d0d1005205f40e251639066458647b8808a2bf22343e8c8ed0fa144be369912ea2bb1dcc323845f22b719c48acd0dd10c9455e38487070ad945560f9822ea2a7027420c4c3f83e630fa8a1d15120ee450c8355151a2a210942118ef8a2a342742188eeca29f180c20c841500421c3c2b6514d846a3d628a5c5870bc545260d98104a28f1c2c28d8742a28b05d426951438856108c77051418c9219c289fc64904220a2a871c0f721c544f604e841aa2771c3c24184eca27344e483b842f1df144e621684331dc144de77a90ad086241ca89ac1d3226742f4898c5351076224e44a8892a25f0844324828b036a0c4a896c14f03be0d140b4512b8e0a05ec1aa51298e2a449e3288760a24b148429d51238e2e1d820d4c6a3025a0b2a0d3c1a7037206a2886c54f221a187a890c2dd023a04ea88fc577040944762d3805b0761446e05185610abe156c1348185005144663f287a591ce1e9288bc70d0ec1445645987e6a227090c10151118e4210cc30f439186fe0e42887c54f221b22bc4728898840307a4100510b83d200dc10351098bde186a883c37f073144162f8861aa20707540b25101872a43fe30f90fd908a22ce46a88b28fff22bc30d478984b21ffc3c48841073143ee371815b064943e62bf803d073143de2c082e5040d43d6371815b096943ce1c28689023e11ea878c13b21df1fa43e3c8bb0f8d43b60db887f11da1f6a875c0490749439e38584ec8c430e2c873461d8b620c6c03582308a8718842a1861ca1d317bc213861ea1cf181c0538418a1cb1c541b150e38cc211b2870c66108e11d1e86681c48e8b1d143aa87468fe7053c1a181608f371e6c3f948539112214a86fc7530ce223d486ec8f71179216e472885a909b1e2442648a991ca1ffa439c15103891e4e3c988728f1b1e34454484f8f1a213a86dc3ff21b31e5c402485f90b6239445747978f2e217a3f7c8e50fdd435e08490d59122434e46287baa1a305540ac8028a19f055c0a98028a19b05340a58028a1971c2c864c18309d9358606e8106987f01bc1184c35880611b23cfc82711ee23a23cec6490ee603740e88535111622443cf879d10fa1eec46184d3020a10ac337432f865e0cec1968339187d0cbe61a8d61065e317261ac331067a30d2863c1bb037e0692862c17f0306106a7fecffd202210c47ff4ffd8856109480342d79f963fd416b9052840707a410142e185c23ff2169cff51f960b4c79850c39d823aac16d8edc85c30b8479d82d31fa543063aa826106cd0b8616b82e11e253ff678f8fbd05b63ff21c9c37f072542fe01780350076398a85ec1d306e1) (ReplayFast.packedGroup 6 0x4a7a982c1d322614c0e23e91a8a603033c0d0523f8ee648fc91648b18f1a22c297fc3f708b94b5e3ba92d6a5fb1dec291925ea5f706cc96d52f98fda212a97bd1610f694bd638283f909a54bce12f8608a5e3121487352ef81ca117a966c1cb25994bb638b84f0a5d722440d990d302094ba6317856ca5cf031405d8028a5cb11f427852e38dfe05cc2828769039a222c44688270fa222941ab835503321ca43939101011e17c4345811d0166186c45788a910261f7c12b82b50dae193444c52e187ee49ae323926aa5bf037c22f83d70ce14b7606e92db86e649ec08252d98c924b5e94492d5919219ba950c6150ece141c0ba86fd07f21ca495084d2a5a71ca43ebc7d711e54b460bd870506ad1f4e3e98104a59f1aec39e52cd8a0a44c2965c39b09254b260bd84d2a4db49b40b152c787361132962c1bd0386058a961c3b70ad94b060319154a57f48fc29a5149a292066295ec5b122a94aee3b58372a573148c29b52b783b6149c29e52b58efe4a32959c18309dd4ac6323845ca55f16ec1e352ad8a4a076c29c52ab8a3a078c29c52a982ea13fc953c6fd09a54a962798538a547076c2908538a5432164478529f880613ba94ed1150c3d49ce0e69272a53707540d05299880e02a294bc40321c54a561d383eca527147429e529188064a3e0c6871709dd4a3628e85368ce71d7c25b466d8ce61d2c336528b839a14d2944c1cb25094a1e0f2853aa50b1dd41b952838e521d3c337528183c614fa93fc39b08a549f606f8373020e49ee3de883aa19711f486552798eee0dca93bc043041949d631b86c10e7949ce916915f033149c63e08138a2631ddc898526f82ce49b60a78348a4d7037c22e52698b0e179a933c8bb0ce149960cc915f0a690ea632383a908bd232641e88c8a4c71e1c420526189e614da92fc1e30a7949760219234a4b7078c29d525983b614f292bd20d011549563238670a4a714d4928c893118d493e43287b4a49b193c145524b8f961f72924c5b1238d491e3fe88c8a48b041c8d386708fa7434c3e952438dfa1342920c1c302d148fe394923d914a223291dd22d21aa041a91cc1e10a7d44c68988372a46f21243ec4807900e1f7291ac58b0419485e0c18d48a41b017c03081c4a3bb1e543ec51d78b5e47362c285e2a1af435c91651cb836e226a8d7c1050cde469e3df88c8a32f195423751798afe48328bac58523d545ce0ea8162a29f030401451398caa1a0289bc3b5096d449e37e9144a243037c083511f905e225a888c12d0d460b32880c7270af21ca287bc1f323ad436e0fb91ca9ac30dfc880479d89ea1e7247fc1f3242d088e0f5822291570f5c45548fd83e6473247dc1ef22f123e61c5917491ef0cdc89748f583e64772476c02f027123ae2bc911091cf44e489b48e58862469a019c033235d2376384912691ab025486d48cf83d2465a1ccc37f0731232e2fa9172918b00ec87b48c383d2447a44ac38b229d222601e912083ff07a40ff425583da095212cc1ed04b1095e0f68256910b073c6b043b187020ec2110c1eb04410ffe1c183fe840b07a4102420783d2081a15bc1ef056d0e561bf8394907f00f41c94479870a11e21d9c38107651e8641f87a0907b20fc41e482f907e20ba412c83f1049204641f88108ffb20fc3fe47bf907e1efa0dbc895036d1f5644a87d490c72254431486b912a21aa42cc89511091ef644a87bc9063225442c414990620522005c83100151fb641887ec8f6720c43d947a990621ea240bc831102d1e5644487948f6322243d84875911221d202ec8c500b922ee46288c290d32314434480d918a20323fcc8c50ff1215e46e8856914b23b4475487f91da21fa414c8ed1051226647b88988f3323dc3cc487d91ee21f2432c8f710c9209e47b8826903723dc40d48a39176233a43dc8bb10f5217646a885c8f5b23543d6487991ce21e23efc8e50fbd1e1e472878690df2394437475391f61d4a450c8ff0ea5227e47c8752913723f43a9489991ea1d4a348c8cb0d2116a645285a88a9f227c2a747e19136153a3efc8990a9d1f76451854e8fb322842a741b78fbe06da3e6c7dd036d1e863f081b68f331f640db41498f9a052202ec7a100b9002e3cc800a8f2b1e5400547918f22002a3c7c78f00151e2e3c5800a8f0f1e1c0055233839a14d444688ed02e623ac37f8727111623dc41382dd06a948c6229841a88030e0c200447b870a11ea8e3c1f3238d47560fa91d4a45f0d1c86e51698b7645a2916c1d122fd42f63bb90bca34317d48d051678716459a8b6c6a322d944f61c5913ca1f30dfc87c510b8afa442a915c1db2249454e1c59152a23b0e0488e50eb870e43aa865c51b219508360f8820c874b0e1c1d2441d8716107220bc38b082d10561c58414846307cc118422d83e608b2163c1f7058d0b2e0fb82ca89130e34244422b83e608aa1e3c389078d0b3e0fb82ce859307dc16442cd83ee0b32134c1f504d10f261c483c8878b0e241e243c187120f021e1c389078510661c5841888370e2c20d4c358caa30d2862c38b218948061c49200a33707c48cd41a983ee06a230ec1f30c3948a62c386c8a44f047415a9177027548960a78162a447035c08a422f8b7608ba3edc7db036d488609d921fa3220e5a90ec11f23cd486e2c385e32433157436447f791ba1fda90bc15123ba)) (q (ReplayFast.packedGroup 6 0x4bf60a89136a53f0704277529388fa43d2943c17706a9496e05b92238f66212a90bc25900aa481e3ca8804a30f1e34421514d83b64c4a38ac71504c60d9a6abce891f0608d479a4d5383c646c26a7c70b253d34ce20185390a6e06e43aa84ee9a4b0e6c2254d1990b205d437e81b7094a134267fce8b195f45347c34c3183ca1e0c94949f7a2c20a1a4fac14f02c9149629289f5018e0a8414e82a51a3232bc6188d5313ee4adc6a781d319fe2ebe27991ec93ef14941528d53053a32bc32489f5018e075c6ab8baf1a9e27dc69991870306143c0d249f7975e27dc6a74baf8a4a0a946a98c31053a32bc1508d1913ea031c0eb81d3266e33fa4facd251a6627d45d78525054234640e591b71a9e140c89851b78ef6496a692cbaf0a4a27d497e8d4f039a032c150938b1a3133fe32487770a4a14d489a888b1122458445d914103ba173c11d8d250516022491149f5975e355c4fa8cfe9a9309849be4cff9a66355c29282a1053a0a9468c8caf1aa61dac30a92d893eb27d45d789f71a9e2ca6282904c93eb2ebc4fa81cd240d27d65d789f52642481a4fbd2ab0a4927d644b883d2576346415085248f3b3a8c73882371ce91d1e29487f08a4b2ca494385251a32073c3ce80ab01a634cc4fb8d57256e353c3bb87471aa60a7c4fa8caf0a6a4354994474793ee355c3ce8b29250e149468c81cf019a02ac05f92b71a9e1d1c0698d3304ea30c467f84f51a9234e60c18d0983aa068a67fc777039e44d486b823f1ea927de3ce80ab1652149468c81cf13ee354c14f8caf01ba4d3a4fbd2870f3a034c69982790c2a41423cecb290a4a34640e7928713ee4adc6a78777265e34cc3ce8d53053e27d46188caf0a6a44d4448832b0666434c67f8885029e01cc0b0479d96524a1c4fb932f1a6634e490b879d1a1207548db5217a56e353c0ea92168f3b2ca494389f7265e34cc69c92b71a9e1e746a4931783064a6a69cd2b71a9e13cc28d922d1a92222c8b0879d1a12060498b91b88f3b48b4445887d0e0a05ec97a879d09a634e49c08caea65f14bc0d3531b90fe22324fbd2871aae27dc6a9931b224b076c3bf9124a637355c59485251a32073c943933b1a9d4c660ea819e93ef149468c8b29039e4a1c98c8d4f03b64ab469989f72422342298cc5251a322ca40e7933b250d14969438b2905460a6c6a98c31195e149405580d304f234cc98c8d57256e1df46a7936503a21dcc9a95319965203743b3861527064ddc0e88cff1a9e0d144004525853632bc61882a31aa64a1c0ec8b290a4a355c95b8d4f03a21dcc98e922d09e6485c9ac8d328a4b0a8c6a9829b195e2ca406e8c31250e07649aa87671a9e20043c1853d0a4a34cc30a9377068a33fa943cb29175e07249438d19270e355c99780ab04f24c646a98779053e32bc99490d311224c6c6a7932d8a3e14da98dc777263614d298cd32f04f24e1c6ab8baf271234cc9968d4f0ef64c6428f904ca7230dcc9c7c1990faa20ea9c4d287270e4cbc9c88d571a322ebc9c4938f1a9d4e263ba80ab1652072496d913101be13e49c48d38a72b037c082532f96522ebc9ca937f1a654cb65948baf01664a1c68c81c90eee4cbc281932d1aa54e569c38d57250e34645948baf03924e3c9c58d4ea72714a422953918cca0aa29c7c77b25714e2e769819722614e1e9438d19175e4e2c0559386a71b1dfc29b538b9652072495d883b0faa1ef49948105229232bc06f850709fe34e46999389a52e35229c3cb2903924aec41d88932642353c76980b31a661474991c19720994a1e5d782a30536354c6188caf270e355c3be9323250e353a991cb2903921dcc997931d1a664c8c916538796520a6c6578c310546354c5d781c90ece4c7499091711a9d4e1697c8396a707185499852b78ef64ada9c0c3f721c54dfe0598ed2a6fb0b0c014469d8d3a1b929bdc58b0bcd4c6627984fd26314de612d91b8a62b05cc98a53778c9244fc3cd866ea6eb05f40bf8028a42f13cc27a9216a6e7060c0d253718b9e01e433691a702114dbe43f8866a6db22f4337536b8f0614f29b4c5cf00f249129b3c18123714d9628084f51aae451c6a4536383aa4d868d2819ea6bf05f40d1535d82f61c143ce535b8eae1d6c3a1535981a6069a9abc26904f94d566a98b29195e0aa43b981d103b24cdc6189353a63a48b29a8c77b0e1a1d0a9a7c76b25b527de3ba86150dfe4c3c27984fb242d27d628084f51aae35243bc8633228d1d1e68c877713ee27d4279819b033a14d444890d3020a035c3a3534d8db61d829a5c3f92693193c22e53478e220d949a2c69d0ec1175e2eb878d0fc94cee99d9130a6871e5c3ec5341807202e299fc60504d14cf638a8366a677075499b533988fa13b43ad84b4a66f13cc27b9217a42e069299ac1e50a754cce3c387e3040d14ee3bd853aa663037432491aea65b14d4448829f26594cbe28180b3039248b444688910fa2434c8a4532d995e434c994532b83924b8c990532981ba0412993c5230a794c963af8298a64718f498d53218a0a4c7e3b48534a63b224445d90d31116458406e86492282169411e8106a63713cc27c93198e861c2c6a4531784b6093c8c48caea62b1bfc1ab53138efe14f2988c76b261f0dcc986c7292617229441a530987360fd261acc35080603d407884eb090a00a2983c70b0306) (q (ReplayFast.packedGroup 6 0x5456091868f102d544e30685d2aa23461c1ca48eb86fe23ac87e88e4aa1f0b44106550d8f6651baa85c0ab04f954268c38396a22715dc88955078aee080a911d223072954165ef84f91c294e1e9c3845caa0750c49118398aa031e4c3c854ff9a5e2e8c27c8d2ca9fb211c1c954fb884a441aa7cc563091152cea59884aa9ef029c303841ca9eb1a64166540f807e503c88354f3827253c690286b6a9df0734a72d4e50a6953b68c88134908721e442154eb8eea191c0e794e9a4ce0dd23a3c63d0e8d539e3b9922d29cb4944338489f8e0a227c9d554e38eea0dba933d2671071515e985872680ff515c03f54e1897e1304642516d871a45b22c8c59124ed537e2fd8414a9bb01941e153918ed21cb297dc507016607243b392fb2721536e38b818d06cd4c3e3b586fd261d524e2bd9492a55f01bc95751178ef2445a8bbc11d0d160b7409c9177056d53668c385d4a9af16c4a5e54d5851a4552a46c09108525232414c82906a9534e2a5847aa9a316bc1e247af8f8e1ebaa67d0f12215533643a8814a9971d7c34054c98e1613a2a63d0f1040d53162fd8418a9871ac430a85d2a983181c20d54bf812210ac05b54b9812217bca5c43ff8bde0ffaa5ec315046152ee386873ea97310ac1ff54b7862a0b2aa5ac87729671f2c09c5195a32a442aa58c43107291b0e361873ea95f02940538366a7ab1b8c9ea54ad87820f2403283f49cd300dc0188e68a95709840c48360a9531ddc29a54a78b0600fc10354a580764652a51d2bb0f3220caa50c1cb2721527e091868f08f5527641e88e2a8a310fca284817856e205c3ee549b8ee20dd29a7c0dd039e4d3aa4cc7870f8148de90388ca8fdf168491b42218fde0882a4bc55d0aaa179aa4ac011003e0352a49d10721fa186aa48c4f10a61523e15285e4a35f18548d75455823e04e2220c44128a923ae2f888eaa91b1334200548ba22a186aa38c3d728e1522606582a8a90f02441ff54858b3e17523d8c8050f6250c2a41c20525f20e52a40c56304d151fe35382f4a8fb17d440391a0815f02bc3c3547b8ab618faa3cc6ed0a4951de2b186c8a8eb1e1c3d580b48c1f183c3ef5473807e4e14102547180ae01f2a37c08f016d51b63c685d4a8d700fc9c28202a8d30f5c02b946780625162a32c607014e09a2a31c7eb28c31e9c03e545f8be21f7aa2ed449240a23b2a24c57305ba5122461c79310a1175e2bb85d71185516e07281b6a8b301f4a2bc7a50fca080a877c11d05b243baa24c68b289151562fd913ca8a7005c06a541fa20e507c42540b981221fac3d880b8a8a3135c89e544f80ca0f1aa26c0950bea1002a25c2d1040d512637586b4a88f04b435182cea88b17ec31f544387d2510602283a4a87f07fca1ec7ad016d111e22383a4a8772044450471f8e3e472aa1bc68b023a50dc15a881528731f2409c5437866e50d609c92050d6950ce34c82c8a863023c05c542f8be246ca3d6c7ad0fcd50b63758524a1df04e487788c2a85716bc1e354298d1e048c23c542782721f1c3f48206a84b1a2c35a54238b021a2ca10c6b511a6507e3f68206a83b010ca0dc59504195066031822aa82f192433754158dfe2262a09c77525b7073c96d5411807e0e44a07d2f904054d163509344a81b1b4c1568331061d502e37f8728a813406c1728f22a80f00ec0ff5405816607240cc54038b2643aa92fc77f24bd500635d86c10cbd4ffe3bf9238a69303949a453fd8f26153a9fdc15102c54e860d98106a64313dc37e8769039a4e8499053f98142025c22653f78192075c0d253f580fa446410243ef8b7e0fba074c18d0e2e13b2073c0e701d200a29f9c085010200a2993c77b264d4fc693d8374a7df05cc37f8354a7db148c9f6536b83ca4daa9f6c77b0c7a1d0a9f5c6e106514fa63b484f70a694f9e27a83f921314f960e89394a7c71b640a38312a7c314140cc53df8a0e4b4a44fc829113d4f7691e872ca7b7433c01482bb06494f663698312a4ab173492a53d7a7ae4f6425e8e0f09ee38729eccbd70a0a38229ebc4c10976391427b8e4ea7ab056c25c53d38dfa4afa9e8c17d033d049e095812703894f3e242853097fb140428184f517f9368637f86fd1b414f363b586fd09f64c3a9e5c18106cd4f260ea914f02c54f1e33080f708dd4a660789298a72f051c9cb53c586ae4f0e4148834a4f3074c93c53838e0a4b22983c517260d4b0e1cd85290e16100c6a7927509d211240e084830c4e4b0c235536d83921d9c05993828bd722649b645e98bd215442f5514983921ef43ea9148a77f02cc9df53c181be4efe0e49321277b435408253bb83024de29dcc25b06cd208e0a386d9036e208c18853b788fa12d29dac58d0d914ece0e69320a7631bf439453afa75e2ffc2838e30a75f14142808beca75b21a444853ab855a44aa9d4c2ad06a94e9e413912aa74b056c25b53a382a212da9d0d23d0e4d4e7e41288a0a73b037c06e8ce0a57f1da495f538ba71611f43ad84eca7370e341c584eaa73306040d1514f8a5606fc0a6814b25364c048a753978db20c429c5c47d09d612d420590d0a713102c0c584eea6a7100c9a953878f4221b29bec2cd06494d960c381c4a6ab493c08353538eaa1d6499dc4ef266f07042364da38dfe1bf46d147d78fae0662989c51125214b4e0b986ff25a60662919c5052465) (ReplayFast.packedGroup 6 0x1b0c32843d1a0f2423c1e88ea6ac0f0ae4b038364ab4b569429f564b837214f2b24c75d0eb21cfaa8fc5112a3d57863af95e12aa5591e23e8530ac8b444424a56438026008406a5453801a514a967c75d0eb24b3ab20c7651bcd574e01b95d2ac7f1af415e82f29fdb3d8416c8fecac7b0984054563ba9ea444424c563981465892b1bc509227958d627c8dbc879316cc1e456338c2a4f4ab18c48509e158be34c82caac5b03b4235562b8ede1dc46f156298c2a370ab13d16d092d58963008268ac4716cc1e0562197a613e46f055db8d7a4782ae7d5db2b9d580e34c9602ac3f15f403f56198eba1d64289874294eb29d4532d6192c3e12f45324a7594ea2b0ab0fc4c12c3158763b887751c31332e26084bd1995586e25d8bf494eb2abc25d8a74ac332a9c25f8a6a9b5b130425e8dacac2f0b5c29256158b0a578a6bbc6d31aed38ae28384ff1c55552e360954aac271b4467c561183964e3caf7560f8d324662b06c099012e0712b05c00d001e03e2b04c0690789322664b84bb19114296ac490a49c9b381c72684bb1c31381e26084bd1c0d581e0df8324ac0b125424e86970d91580eaec8498ac03056caec8328abff144427455fd8372470a3cfc79f281557ee28084f71a5957e627f8dbcabef52b41f555f590d620eaaf7c1cb06e1575e1a195d68cc715742b18662a1ef1d743af865121ee07d40fb95ee82af0c94191815722a957beaf78328abe720b41aa55f188fe12d2a8ac1ef2a2957be0df8368abdb120c20184e8abd714ac0d355e983e607dc19155e7a82a1bfc4748726abcb16ac2f155e38b561782af0c3b52b95554e32e9552abbf0b041b255ddabb615b20acc4b5096205641e255db871a0e2425855d983ee0e34351856cabaf0af48fd55d58e0a05ec26855d38afa080aae8c6a30931573e86884b6ab9b11fc8d455cb88fe12c2ae4c0f90389571e0e68ad8ab8b145c277513383a644ca97ad2f52b874dbc9a555c1a02e402c1e79000a567146c95955bf803e006407c55bd857243eaaddc15b06514f763b786af0a0a4f749d955b58ede326a7f7cfef2b6a3d92adcd55f1eb60b7478c55b780ca11aaadac2dd05ca3c72ad9c1b909d956c60df83288f171e943c551338a0644ca7ecc8a511b13c567ec8f14ab5f143427755ad903e0c4aad5c59f0bad46ce01f91069ffb0e74363859880ff00c403f4ecd87a641a2764c8a923653b1e7fe8ecd1d8e108c76455a982b60c9aad3c8a92ae9435601f8204844308843f14101a1aa0402ad2c1bb096d568e0e59180ab4321fc41a559f8a564a6aacec1750fae4ec274cd59d1d320f3474a559d87b60f54834559b8076080a361c75d0eb21b0aaccc48d21e9565e172941ea4671da49195595866e357aac9cc5b066a30f27a6c06b04613c567a682dd1e2956468888328ab1f3cfc1ed8e709c4f38d425e8e26ab1b01bc8aa44938a2211f4249558b879a3d1aa68c42b08b942960ae84b69cdf00bc7374f3d824e1222757c3e700ca5342756ceaf1e7a10ac7564eaf8862108c7574f03a10642942128f02ab1301941e255878d16047415b558582520b2aa6cd4d90729560e08e953aab0315542a88315297a0064167557f82fa04baa8ac3852a29533e01b94cea32b00dc8ca547d870651f2a1bc2e3286d35862bd8d60aab7073caad53d389ee4f4a877c03b21dd4f860e693e0a29f06ec8a752d98eea4b6296ec1cf25b923ee16e88faaafb04a4aac555183a25542aa0c4f92a8155ee01b8202aa5b00eca9654fb807253ea9a5c0e526954bd60bd92f4a60314ac98052758a5249d2994c1cf265144c60e89130a41f07c490755778b0655da734c03f1cd14fb638693ecaaf3147429c52bb83964aea6a7c5171a9d23961bf88e480670dfc01948cb83da232a462c1e9118948be3be922eaaef00fc1ca4f8d8b3e16847c6541f8b06507aabac08f0be2095aab9c4d708354e9637193a4aae316ac2d68760a9ab16c4a6a54438b12510aab7c58921d548fe282923eaacb1454ab2556d8da60c42ab5c25b29b555a6287914caacf14d49d6845eaacb11f486455638abe155c2f043c380da0f0aab0c5b30789557603481c4aab70db48b185a49d1f3a3caad955d07ae41d2aadd55b1d213a3eab0955b1d1d5586aae9066aabf0b641728fe89fb30b641728fd89fdf0b641728feeaabb0f741e8908aaab73a8c1e78e96aab34d141665557aaae410e21684232085555e81484272045555667580dd16cd4b7e32380df107620e43de886b11764b7c08355538cb215b2699c50b1a65554606e93bd245944d63bb9134aa9f037c323845eaa9b029426f841aa83f00fca0f554b8eb21d7439e554983ba47dc9b293f2aa8f13d4916554583b20df2aa1c64729cd55060ba953caa7f07449f4553d839a0662a9dc68b056954e62509428aa6f0bac1655535823a0b648f35533868a0592a98c697091154be34c86c8a1e300ec8788204aa5b0b7c10254d38b2a0bbc106548d8b2a0bbc023820c899b1334a69948caa5713fc5f95529a7fa11e2a93c1e9118a45ec465485390a61faa889c0312225549618a8348aa470bbca0e55218082043c045551f89121262a8ec31505960064a5e551b85de466aa8cc7a50f85545e2ca82ed24ed518e0189462a8b30154a2c53f580aa4fd2223c58f0092111a86bc1d121ad517e0f6857128bd)))) (q (q (ReplayFast.packedGroup 6 0x156c2a985e6ae6f4d1416454218b025082b9ac69f0d361d8225cc6db0ec21a7c25c573385ca43c2b98c5b104613f667ec91b48d2b1a543498760abdb1c3caf6572f8e1a0da2926c0e52499576e31495daae5b191c3375725839e5c92b95c1cf01be1dd43239244ae5313cc89a5727876a44dc0e1846eae4b4fc40835723876a4f1a3cdc5cd0eda03748a0879b227d5c86010841aaa0710c4a81571f8c9203749b456238782588cb8ec5b70ec106868d281a0ae3717347f757198b9630bab8bc1f305315c560e79284a64b4c941945531893a54c424a57138c925a3ab88c1cf06e54b7e0e7877525be0dcab47c76d2d1d04f63279349027a0a2aa1dc64f28760a2ab33d3f1020956463239284aa8b1a64167540d8116017c032846e80d30f041e3806908d94e7e032808aa5ab18f43a2518f8c0610525b2c3472a8920760d681ab10392d8e41b8833103e209cb33831092571c2c4958b64961b14b43a2492b8e1624ac5a082a316192d862ee85df22ad2c36385892b16822c345b14b3783fa4432598c15b274a43d4ac69590961b1db43858b0d0c921c3459b86f7245e2c8c5af834515f22cc410886d3273e50325afc1df23812d362968adf8d8a1d12495c92b06d60aa2495c70b125224ac3ae87550d022d945af91570bba2d3456f84c125a92b7e385875d0eaa1a045b2877115f20cfc2df8b0d0e622b7c1b782ab2e2220dc3fb82f505f207e4124821106862cc25afc70b0eba1d543408b6515f20cfc2c3918f15be0aac17c971095bf1c2c3868b37125224ac37b877106de20dc419881f104e0d540d881732ada2b7c59892b716c214b43a28587097a455c5af85af27495c463858b23125624a43868b370eb60aac1568b312e22455c2ef8b65169a053c194958d096e12fc5af57118b625c3e0a78328a5ab14dc5b0413d90d6203a09bc77525aa0dba001c13d000604daa77c77329dd11760d9845cae1b163c221863eadef0e24b7b570b8ee61da46f55709979a5c1e6f384ff1bb55c1664c84ff16fd5a5e2e7866ca39309848e44f638b063d8ab20c60b2d2d58ae3b79640abe31b6caf8560f85da583ab0ac76d2c5556be38595ae8ceb19d4b0a55cb8db6572a977c64f25dd575e36e95d6a5671c2c95955cd8db65732ad4c6e32b5156362dd958c902f07bc40b5703823e50e29c5d39b27155c062979358986b4e6c61a56fd8d8a0bea61ccc392e025bf46e1570186660cfc6b956fd866e356ab62d6c52dfa0cdc19f8d58adff14a4362849c98cb322463256fd9ad60ccc6da56fb8b9a1744b7cce131c1a13e45ee56f78b6615b27bad0171eea08dc79156f5a0323b2c2189000ade743f41c84f939f2608cc7ab4f0b847609047854f779eee407411b8f24ade3092cb77c7f7106d5bb62ff8414add708dc77b56e99f0e3ce4b73c23720bd5806b0090f4a117422c83383d320e955860329560adcb05740e2508b879a0f6484556e3876a4e92b70cf7f1e6208dc82756df8b66118cac456dd80c65ab2b6dc1bf09d95b662108eecadaf0294272818ea907160c01f9482adab3acc75556d3a0c23e2411b8f3aada33cfcb67cf8b046e41d2b5dd6bb2d9b0ccc19f8d80ad97374c25f8de4ad930774b418162ad8f09dc17d45b58b6a08b2403c5f5100e232a929c77324a619bab62cc4f18da0cd461b4eb99d725a32b61cc4f226a31a261ccc7918a20cd461c56c18b165792b5fc4311ac15af6628913518e94a1675c9284ad77379419b8d5cad73316461d8335192d44660e981cd16e53ae646496889d673cac2128f2e9cd73acc11a8eb880b7016c8ee4e659cca08dc7354ea99d6608f475441ffa23207fa9c2d4a70b0600fc9c256b78afe3d92b5ad4a725f255da401c8a310055ace17d831505f15ac62bb90ba9ec715ec2ba8f62ad5f15dc2be858320fd5ab62da9154ad573d642118f4e8baf08dc2eb56a98a2e063ab52c6890d6d36b66d88dad1b69539619f8da8a9c31dcca724c6598da31a425e8c649913538464456a3ad4a5a9cb518e70ad4f08e411f8f06ad4b3dd479182351d011e76b4e879cad4708cc73a56a18ba2173c71a569dad3a08f4b4fc2431e0d5a767ab82351f255a6e743904f07ba4092a1fc08f287d5a662bd91e6840b15f410256978af645ba933c77524ce4a22b4ad3ad26915a4e0b994a09b3305d40b98d98ad231c14269568f8b9619c2b46c77506e935de3688d76a823160ca08568b8da60c3ab44c7750cdd4946928866cad0f1dd433556858eea19ac4649284ad0706ec0e18114ad030e241c383ecacff032c226567d825a1262b3dc6fd02ea13fc2685679859e0be288fd3b3223e4c52b3bd3b70a6158c60c39630aceb1634a975673884a4032ac2c3672b0a0d8a471c8e3107a57baaeed5cd2bb959c62808534acdf06fc0e180a92199207640e956cacdb18041349639013e0712b35c6d306620ab44508825105e59a6ab6966783620d52b32c5130e7949960e89264acc720d4452940aa47b48f48da52658166140c932482987f23bb240ec82910395986284936aacbf1854a05479f8f3e4c52b2ec6bd05f122b63e588acac831dc4b20565b901a2082b2cc04101a957e6afc8dc4acaf1d949695655a02e1bac80d56538bee18fab28c4f71795593e7de82d91e3d593631e87f0abb718e42b651338eee44ca080c1010a691b0e3ae95db0c66) (q (ReplayFast.packedGroup 6 0x1ac619b8cf28c1f460c335459f829e3d322a7d21f0005153637195ba8a931ec4a1743b184d60a62057c431015e3f521d7c017001e022a1a9c60309ba106a198c55d0aaa1782173c4dd231d0026250859f07021bac344854f001200141d88851109a213c45188a70fc2544c35840af883e0b9c00780af06620d4c1d285891fc90d4e7f283e31fad0cc61d783cb0ae216fc21980af06a600d47f18fd709220f947f48e7d0dd60cc4bd743af883e10cc173800f06a600d440e83a50b263fa478c95b90dd61a24a1043538a923f82057c41f0a9a122c42a80af075e20741a98fe10796047c2a7c6890b3e15e425086eb08f221c4437878d119a530a1a9c41f1fc20d4c7f294431cf90ebe42a85790a9a122c1c082e70856107c78d8f17023e1a242508353014e11e47368f0d0f26510c0f685f10a9e167c78e40af90aa1534245838103d20b9446287e30fd221bc4518fe1023e1a24057860f075e11e2307c5790d12183cb5248558a9a12447f4454d88663f8a173c43305ce15262458fe286a7047c1c2803500ae0f5425083530a9a15241d888550f961ea40058135015a01ea1a9c11f006a015c25084792f6621da173c35305ce00d42158433083e3f8c7ed8fe10922181c08f8fe91f3a45ac2bc8689011e5ed478c881d299e3f5c1f18fe50dd60cc2a67c38500ae12848cac00b10ee11e21a9c2e70aa617b42158433083e3f8c248848b1cfa3f6c7f08fe9288651041f28607070a047c2bc86891fca3f5c8b584a10b3e54a2173c42b0866107cbd884331fc6124408f80350856107c8ca8f191fb63fa420d84cb05ce21dc3e5835286630cc4a1a51958922047caaf9194815f047c1c2803503d20b9446294cf015e1f8abdac2e523295ebe78c97af1fc95ece3e587a9026a02cc03d57b19fc63f6cab98fe0af5f15c401a911304861fac03f87c90f4e02cc03e800502693f4e16c8fd2af5b070c0de808702c55eae93d8102a66307240599330af531abc39657a782e60662bd2c4ff2b394c6e0e684f922fe4c6c26857a3aa4e3eda8cfd19f0d9154ee24881a2834b034c0d2421f902607ac345811d0fbe1e1c10f953aaa1f162ca8757a18886510a97fc83b10d6191c06f92ff01be20ec41c87bd11760414b9680ab2f3f182c227579da68a0b3a8d7c767235d5e6e2aa863eaf331274ab98498a86b1a2408f9434830f061c24284ea835f0a448aa4103820606bc08446ad8d5a184439157978ed605d427f94a0af2b037ca09579389ea0fe49e2535581be4d54aa753c58a6a4c6c2695187a51205cc9e24033a30e00caaefc7112bbd5e4638687f0acbf1d9cb2f5251a4a248b2bc7c1830a36451c13c81a4af1b0cfc85e52f78422037432485a525ee041abc5c75d0eb25e26ab8914aaf075e0c77d5787946228b401457858b9a092a15ac12305695e0e83c843121695e0683a843121615c5e2fd841aace73b2cb399000ad6f07d40f8827ca17715ec2ba857f217559ae2ba96b68f5b10c47ac40b5806e081c3d680b4acd3161431f8b638ab6154c2f14a418abe155c2f149638ac215642f149498ace156431f45658aca155c31f48ad83ea5c5a43cd3a52b1a56a2415c2bb064120962c485af07c6179a410d375033d20760258597074920662be948b2ba51ebe2d085d48d23053c3b091bd06520d0c1ae957c8b3b576c39f44c58f5e04e202dc1eb00b50d4e09c833185a2466a173c68908f508862c79444836310ec02480d482f3061c09741778442080a02ec331055a1b4c37f87650d5e2d8cb34881d1032235c474918105ce1bd43938725007607a42b884f3115a20ac9f7835506a606cc0d8816d02ee05e42f8956d2cd6208441286670b3a5e042e88243046e04d43e087c50f8622cc43c861b0a0213144a487df0f0e1a44250805c929325244b18a4103b2068a4a4d36b1292449452457818076080c3f587c9026922b635786ff0eca0ab4198966911d21c94305872709e61b4c46b86f50ae216fc40c82e700762d8c40e918105a20bf440f830f2ada08dc2d0813f028259ac3208667115a5e049b5834923b122b628284c1026a22b42ea5781992a31643c08680903b0cc4156881cacd3206c4139668aeff075c06381a4aefb1a5c8d4577b8a1a439a9c4c51727115d8e0c59762ae9b0104ba6577982a245ca3ebc7d70e4d5dde28e973eaeeb1c9c985949aaee7163431f577188061122bb7c18d0e2e0d92bb6c8f3107a0dcaa4ed49d0de95dae32e83bf08dd5da621f913caeab0e2c2c69754ae4f1d643ab9726aecf1d642345765876a4bf43af8468aec7061c01455ff881257fabb0c6552bc55d7e25984b103861d7c237530da61a0dc2b90d7210ad94cb63bd932caebb0edc32e846ea53f11a4235875d253d4bb60c692ecaeb7182c226564b8ef61434b2595ae8e1f1c3c389856caeb3195423640ed81da11bababc5ad0db615b2baac5fb0ad95d4e32a940caea31424b9f574f808a0f949cf50e9915e43a2261c3971086130a12ac5f104a91ffe2f787feae9b0274014574b812e02742365749808a0fa404551398efe44e2049c8a9012609640bb8786856b1a3c15a57478a5e4b5209ec0e502795d1693b85512581201e0f68806ae87010c031808aae83519423652e98c4a4ba2a60c0a729815cee037973aae7f078429c573d8efe195429e81bd08dd5cee2dd83c4ae73) (ReplayFast.packedGroup 6 0x13cc1c5838d004e10045538a9f25da144c50c8ab10dfe4fbc3b4854b904e23a48f286a70e4d100601384a50802129a23dd06d09424192200c4bb071a219c048845b007210941c9884110b621bc200854b2096047c23d445b870e0e241c6845a894b0e1c1c4838d156a14445428867094e109422dd02709424082013cac308b605d44c484f3004e12945488389071644c4b168926894b26240ba845b094a009a43fc0892d01129643f84bb070e0e241c584a501ae11ac53093c31249129e1c4838d1da2128476a44a58eee07340ba837307120e3441d8833036e129c252903490ff13cc89848239a3221fa013c1cd07120e2c1f7801d155e275454d802703be24d406e88232ece0df2411c32b068a208c50547db8166554222dc98909e6116c2948ac3260a0fbc00e8aaf05460a8449a80df039a05d44ea8acb25c62b4432786fd0fb6129498d53c381120fb2153caab054e249a525c777039a14d444691e5114a1a9c92f487f90764aea3edc1b70fb6226c43f8a4a88b72624279845b1585219e1c4838b071a40c4250904088b72a2c0e6817508b64ef44338aae88b70fe40e681750eee14d4445887d155e219422d53bd87de275222dc4d3099e1d3c250845a90cf0fe49a5864f01ca219c9c3887f094a133a999c3f9224d4bd61c3838d0d9212628fec34506d60fbc8fe91f0a4bf1bf43b58726a28b0a8c55544a7894e1e6286ad3c327dd29e62c190d494b706041b04a5383d200dc04893329487160ca074a3d870e0e3424a4a39a63a1eea51ac0310afa522c1014a298bde108c30d4a118aae005410649c38b06080a4dfc6490c8e20a64e197c914f118c63ad873e8a1f13d497a401d803a2842013c389071658b200ec01d0a1e46dc52d401d87de0aa42878a5b003a0054013802310525e1c31883870716246629484489053497c48c8a351486074441484f307de26fc5148a3d2696219444585350ede294a514c50f145128d6414850f0a3e296a414c41f0a1e296c8a28a3d254228e451a882914854e6e06e81d10209497e9508a34a1db02ac0824a4b8946134251cc38b25424f9c51a450f8a1e28465088a42946303744a5c1d10fa74ef429a450f8fa6252c95685210fa6252c2878a3d146213ec38d914d1496159430a90ac8fa71f4c50897771485284652984bd131228e24ffc89b094612a487684d08fa71c6c4ff856527aa4a8451a939b0fa62464284925e8fa70e341c5871b13fe15949508a3527364bb450883ef137e03945188507039202cc3e953d58e3627fc2b2838907165f1c52181cd0ed228c428383ef137e0e2c1c68a350a6a222c44688650fa222949a59349147a4bb450897a70856502a9cdca3d1462141c1f789bf07f2570c89349ff946206440118387002a0e2c4ff8a4b22860a9406a52a187120e2cbe349ff87de26fc1c4838b26da24644ff962d146927fe1f789bf0c921d9c283838b071a4a8451e92ed1422597c474941513fe294a1f7c29d07dd4dbe3b69244a6d3434c4488534a48b037c32385cd24894c9e18e82309d5307449294e6b9d52090c73552e3a5c62b0c3b98acaa5c71db43b78abea49f07648e043ef85360fba8a2c38b071a532274ed3b324664b8a74ad2b126de45123e9c7d301665e9a4ffc389071a1b4c36889ff27aa28e2514c51314b50fbe14f83ee905328c448c8023002a0e2c95b964b1296035451e80b31051143e287939a93130e241c683f182a212ca1f7c9892f9228d452586471232037c1c38389264e0fc452d8767249e54fc5218e951d3a041c9b487bd1452231c1f786709d3b0724956894a9d2b292c52d8767070e0e2c2b28a310c2a3a5474e972d084a231c3de8102a49f4c9c927891887e34c9c525891907e228f4be7924f80f25a0451443f1a64e24641c38389249e01e45148a4107e1493e52597c9146a191c06f924ea64f007400a97cb0115493ebe88a43256e0784993894b146207241fc8107249e4ac2be8c1d10ee6041c3de88c70ce2173452957cf87160e34959870b129613a427985170a1a28c452197cd8166435abe5c387071229041f557c98cc25f22a9fc0df03a2041c8698891245a54fc9d984f3147a4e6c4a557c987120e2c07b8470af8f1954234539b83064e6a9e9c1d327a5438607b90e0af8b53d4888812921cd5f0e30a9252af83107ca0f57bfa83e4002bdecf3905ca418abddc7390e661d823d8c1730f615ee62db86e3289d5ede1a291f0af670d14ad4563d831258f2bd8cb7524663112bd7cc4500ba31bab57c4f518554afe28281cd257d5a96271849aa71714449c545f78bee17e43b055c9ac1a5722a35c58328d558061dd86e32c0156ee31d862b0ad9557e8269025085e3b4aa94c7350e721272a89d799087a12723cfc7690a0a1e7aa3bc55328ed533e2a6812d21e9530e2408494a977145c873547385be229aa36c09f014218227a1d6af1ec63d0c2b88f40a85f1f942a3946ca4b702940e2521f890212628c7c1550969460e3be94ba9fc71e343d74fdbaf023bda7ebc8e50072496a794c4d70a613c7629884d709313c5eb1885309e1b0e241dd95cd0ad939f66df84bd1b7539b679386eb1e5133ce62c83351875231621e9444914f160ca3948778e765dca1e4c655079121c612d829890ab05d498d4851839a13e429a484f9e6208fc74347e18a06494a3d8c7052635))) (q (ReplayFast.packedGroup 6 0x4a8454a85290a5614443278ac712ca2ad43b286fd0392346444d4023870e262415384f3039e008c54292a1152a14a4295851101be2b1c4b288231569008e4c482a709e612f454585290a561444568896b14962ae200ec38713120e34153401590fe0e1c0138023002a107c06a82a30a5a0074b40807307160e1c4c482a7004e02ac2798389071b2494497438b8eee1dac5634389839e040c8698891107214d41ba89a5067e2b0a1c3c027070e354c01180150a3a10021c3c989054e0e241c3841f2f96558c28f8565071612fc5658ad10c2a3ba476683cd21250e2e1c397cb0a3e009c1c680ab09e629c453b894f0c2a0e2c971438daf960e32200c52101a90e364c482a70a122ae425f8a668717072c3ba959c870f14842008989054e009c25f851d0046005406a887f14bd0a9e1c3801d054e152c0138023002a14a42ab42a78a9615a41c3801d004e02ac3e380fb054e032c5538ab10ed225740e684f307160e3453e85310c2a4bb49698a188f8f0e1c00e8569154e0fbc4e48027015613cc4939551228915a61c392e28aaf0a8406a454b8a42009c1c383ef1392007405584f3154e152c53a8b65068e1e040b38aab01125544493454b8ad2155c29692f4870f009c05584f3070e147c28491e50a422abc5588a9f0d4e25743b881750dfa072c3eb4387954e2abc4cc833f2e51009e01383870a6626242a584bd14ca1f1c4ae88291562284436291e490531c6c52047c7870e152c25e89890a6613cc296896e8a9726241c38533004e152c53a89af23ca0bb41778167011224d43e3882890cf07540cf8843837e0592414c1d100e600749de82a323fa2b2c97b8a0a8f8f0e1c335c4f32609152e508802688f7132422dc84307250e1e22d847b150a009c1c3838b04ee1132253c5cd21bd11ee22d898910ce2a9a22dc5210a3e147422d898912ba29f44f2937f124d116e284851d0a3e009c279854b08b6219c2538a8f150200e40ba847b003a1dac4ea8a8b0f8e12fca7e447b83c2155c00a878306fa0d1c10643a9868e0df2013c02710ce0ea441483870716113433d8920875311ec0138387071219ac1d483eb093e29d2490c02708f6127c1c3838907d629d2335c47b004e2afc25e8aca8abf093c13e43a988f624842af89cf0b7e20a4013838707120e2c22689bf2c5a2a5407283a9118e19aa1d4c389071658b454a838710d60ea49e18a6a8cd7182c4ab866b0ece14a456349bf8c1616fc49780dd09e619b4294852b0a22231c5638965156a072468c455f88f624844ab85bf004e5f241f78a950eea157c49780df0ce25cac463807310d65a041d48a6a8abf03ac2ab855f03ba045404485e492af191c3248a952f92273a490c5bf1052009c279838707162484492975b24a1249625e8934924321fc492482988f6009c54284bd151511ee28f80271dde2a449ff856508f62a3c43f8921150e26fc3b3850915021bf441484f30a42255c0e481751a3227fa414c0df01ba20a223dc38707120e345308eb308f610ac76f8ee294c30e241c68ee914c2109477e84a11dd53bbe013931b1dde12fc2004eef8a3a297a76fc4a11dbd11ee1c3838907160e3423d4eb38862108c7594ee9870e0e241c6907b094241a2766c38707120f647664eb387120e2c1c68ee909423bba013c989004d253e290894e95234ffc1c3855f07120e2c22691cd07d529065538ab10eca0e2c1c68a4125da144450c8a7d02e649948364a418322290429849e594fa0e1c1c58a90804f2abc0138ab10a3e41943b78aa6804f3acc00e802705564e9c53e93d50e362abc2b48557070e0e2c4f286c90d5e430c817842520914f561a382f09d673acc53e93a78a3a290453a4eb3a74e2574557877120ca2ac401384f31d662a7c2849305154d3ace3b882ab1d66568c195833b05e22792759c6fd02ea072c1c3838b107620d43ea88a503324ec4393811d2f6a3aca832d3a712ba147c2948aa714ea419453e53a789e614b4290896f8a2a2ac454f86fd12dd28560c081d9033d25be5588aa70ed215a42ab8a14804f13cc2b485571312009c4b7895d0a5a2ac42908515154e2a7c3b486fd142b2abc53a81d5033e47940df91a50d4e1b240b2808906560d1c493801d03a25dd24b7c02710ce28544b7852b0a5a2a3a4b7c9570a5225ba50ac0270a96219c50a8965097a25aa50ac4f303aa14ac28a8a85150247940cf87690dfa1a9c0c08727142a4e9c4744a6187120e2c1c68a608a971474290851f0a95298685084a1210d152e5308956894b0d1c4004027804e152c253845b0072219c25f839310961f2c25284f30a3a147c2848a8f15021d940ba89d4a637147c20f8a61870e0e2c9ff8a60a5c745c400e44a5804e152c252886790ce129c212845a894b12f42528175097e13cc5428529158e1d94253845b00720e4c42587cb13ab1bf42b4855723ca1a9c364872705a223c409c8859023e13422a5c027131227545328aa70ede152c53e8a41870e0e241c583eb089a18d4520454b954e0644279838b071a107c8328ab10a624bb450c93ef0dfe152a832d06520db21fc49350658a262a7c81ac17524c927564ea851f156127561c3838b0e36147453e89d5124e2a466a98a618aca450a4ead37f0a3a29f2013c989004e2aba492c5570abe523a013c02710ce129c22d84250803147454540279312) (q (ReplayFast.packedGroup 6 0x5e5496f959125fe4484aa78671086601cc1d385bf07e629720edc8ad03b626824e8c34d06170d3c185830d239522b6013829f1159273e75b96eb1d612736365832893971daca05930f143a1e2c559493382e64992498c42708663bb2456c027053a22b2491c1f103e633fa456c8ad12c6248c0f881f31eea07c40f98f92924707c40f985bf1eea08ec1208f06915b0cac498802703b625cc0f881f30536258cb4e89cb115a24b4491872d126522b63ba8973039e5c944e480d7153222b42e686410aad272e0ed802712e6245c5198a3f0ee607449228a4e9393037cb924931804e0a6c49849c787360faa4e2c1d3250924d627981a69263076c013897303e207cc4988a97157a291c06f8f311efe08d4119893493835a1c46494e2937f074c92949bb839e5a320edc9bb03ea07cc0138759053206f4abc81da937b0cfc2e6855693774a340ed493f8a1610720edc027053e24fc0ed49b99cd63994731493f8ab2159c996863e83b70a74b5b96430a42076c0d181c1127d26de0e18298934b073cac8497381ee1984456493f915a1d6492c452786521d5c29b43a987f23a52084c6472d11009e08489cd27fe009a084c109127e009c1d489bd03e207d43bb852713ae27243bc8633137609f4055969309e613e43a1870b1395149e1d489bd0eee042449f81cb03ee07d4282852713761e2c1b189cb0dee5e5c98880ab0c165ada293c3a9137a042449f81cb0a4e02acb494109804e25cc4e6810909e645324b9c10909e6009c47989c10a0213d44eb89cb0ef218cc487c70b0e8523ce06986352d6d042652d89bb004e0ea44de82a5121e073c89289cd0a4e02ac1d489bd039e1ddc29a889121a607c40f9913502125a9c4b94527804e0ea44de96b70c1618cc4eb83718dfe4c42013c1f703e2009c4798371127e269429382f9136d149e4dc83a9137a26fc2939135139926fe0fb81f120ba3cd416d8fcc937307dc0f889c4934b23cc1b8893f134a4adc4e649a5804e23cc1b8893f2e8e270427a89cb2196271c25e89d286e3009c0fb81f105f223cc1d489bd039627443ba89b713720dc441d8893265a27348bf88f3136e4cb44e689b909e6140c27c89c11396009c479870b0c7a1cf44e883a9137a26fc4b948f3804e0ea44de89d7134a24fc0e588f3136e297c4198827139e272c3c589bb27de284616e89fe939f0ea44de81cb14be20d445284ff0dfa46d44e949a5804e07dc0f889a5138b0cac50889b98752292c4de49a593ae274447989b7075226f4a718a4114b626ec37f83a9137a1dd441a88a5139e1c92479ca0b004f27444d28a6b13ae1a9c1d489bd0eea009c49f8a5b1376290437f872511e620f4a7181f703e20cac1784027934a275c35383a9137a009c4e589c514c1009e1d489bd13a226944eb86a70eea1e2c4dd86ff1372009a4e2c8f3107a4aea4dcc78b13761bfc1d489bd03961dd42828507139a270469989c513a6191c53889b90da60cd444c8833230129c61d489bd03ee07cc2a689c70da2226441995a3065647c2535c56b0ab21b22530c4ff24bd297e1d489bd03ee07cc8c0832b065a47c44dc4a5b83ee07d452d4a4b867225ca4d2ca5f127e274452583a9137a07dc0f881f523e629844d2827d0c7a1cec39a89c114ce14f44e64a678a064c1252fca5f14c1299631e80d32d6d29861d482a894bf07c40fa80c704fa1cec8f64a4b93a2292c4e68a5f03aa24fa52fc1f703ea06e4b9789bb075226f43ba817303ba243c898926509f24a244e089cb10761c2c6a795c510d64b844e24a4b8752078c1544a4183e207d4305861504fa034c4e04a3d83ee15642b08fcf1fa219ec2f14a1986460c843ab81bb06f90ea60fb81f307525edc4dc43a9875225cc4e98337054627444b185cd1ff50ea61a389b707520a8c4e843a9875226ec4e982ad12e607dc33285cd12c63f3a508c2f3136d282e0fb81f105f12756385964c875307dc0fa89d506c206e41b18755075127560fb81f50ad615644db91f313ae275436489ff83ee07c47e98f3a93cb3e2479d82351d1927564db89cf8d5e274a3c5c18d0f1527260fb81f523e526fe385875913a61cb44e289af88064cea4d2c7750156032c14e89c1127e26ec4d28173294246dc28389d6934b27044e6893f1376140cb4949998cb60a624b7c7712e491cb62e6896e8e571cb43a4872a93132bfc57b84bd15f525be0e986470aad25ae70b8bdb09fe382a4b2d2af2f7246f24abc03d12ad25764c789a70c2a26ca4abd4ed072d253e69091351a152536022808a90ff1daca2b836e905321fc41483cd1d2d24d63bb9724925f035402093fa924f0d8438c49258a521d12490c90b127601e44a6405b8b4e016a43fce9110530f541ed906690474c8c76947c7839a072c0e48b428f1707dc0fa871706d115a60e581c9122d159628287288aaf1dd4a74454b8b0a18fa24dc367059d11de2d3811f00b511763ae8740880305d4a5143ef8e1a47821d5cf031de241bc2158ee6871b555c823902d0842416a1c5c78b00f90e261d5847723b90e1e294849a854f43b42284027a8ae4aea011c86b10b20fe422e92a6803b0d841b181b90eaa0df200aca3d13120e1c53a97cb002a21fc4c482a7004e02ac00e802307de0e2425e8a8b0a5214ac568896b25424f0454d4389870e262415384f3150a2b0c4e786d101ba) (ReplayFast.packedGroup 6 0x9f4055930512c2031c25644618dfe4c1450e4223a7ee0aa20b8c0b713b2009c0f384d3044611840d9817302e205bc5078981120e287495d8505106620d48b088a513261d3c37d828b05120844109825913f620144e987950266276a4c9c76b03ee07c44c9872688c3276405b84d30446118441d88f1257628fc50587d1111a4eca505c1f103ea283c51f86ff0ed24f844ff856488c3224c4ec80b709a6088c23093b3147d11863ea81f703e207d495d8835114a118450e850527c202ac13e860b2722264e35382f913b60b945088f1288c34aec41a88a5004e1bfc3b581f103ea1e2c282850715061184392860b04fa02ac06584ada69e24b2230c78b0a0a11844f586af158111863538a0a8447134c4ec80b703224ffc52082231292298430584ad09fe118450d8a0f143e34cc0e59591142d12b60f8855903e615847c18f35046e178c82c446182e6182c01381f703e613fc4c98a4714761d9c6998a3301ca5cb445e916108c244fc52d4461804e03943b3864908c2071cabc446190ca50543cc84ad08c1264e27f81730dfe182c013876b03964aec41d8833106a20e441388a511764fbc98a8725150a0a0c4c996891a662ada542c41f03e207cc7828f7d05b610e4a0f8f78932721ac3b5802703ee07cc108828305025a245038a970a9a516c2308aa9095a5052111c027120a26144c089a70ed6072c95d86ff02e619248c3878b107620cc41a82530a0e13fc4359161104e22944c7899b27de34cc53089930c160394a2d8461249a5a14392941500b215cc1114a41a7fe27642798a410dfe2a143c58984950b13cc0c889d9004e07c42ac81f303ea25242858a610c1623145438f7d1e5e3e945238a3b050608dc540c7670c1d2986013827f03e207d4a44827c929307c42ac81f30ac207d4530894914bf09f408785e30f39290627989d9004e07c40f98a0f143e26040e58649251220ec42c91271436142c50989490c2a3e1c79c82372d091dfe3bf92610f1525060f881f303ea09f433d86350f3a263a3c5d2bb106a22943b5817303e207d4a0589ff2941134e05b8a2309a6276452b878b260a2b123c5c4d30f1624fc152817313b2295c0f885590ace07d456687752512528441d80ab10b209f431f8d332d222aea49fc02713b209fc9ff82a88f1700842b38527158a40fc826893f0831149e4ec930514ad134e0b989d914ae072c27984d3141a149c56284f90a062aec54689410f162a724a0c403207d149e0fb81f30a7206ec293478b804e039432781f703e64d249c3886d027e20f452f832089a7276452b81cb1366009c0f9821106663df41b6883322c2493454e84d312822aec27c878a9283100c54685030f17078456244d389e61e2c55d8403151a140c269478b89e613e4269c539158902de4ec81f703ea1e2c1b1836114821bdc3aa816d037206044a08a571366283455d896d0666072c05b8a81150a134a540c887107a42f4b468ac523622b3205bc027128226cc5208a0d0422276452b833303ee07d41b0818112da05b41a581f1016e09f40558a80950b13cc27c853d15892a060e581f103e607d41b68f691e0a3e1c41d91a10afa1f5445490e9033102de1a589411366290450681f703ea0d840c0896d07ee009c10889d903e207cc13c8f691e0a3ad48d091ad0ab2159c01b80b70c7e2a3415280b3126d02de013827f03e607d420f8635055203eca3780b701223daa4a0c9d9004e2a044a0821115092a060fb81f506c206041b186f714821e2c0f889fd14062a044a1494183e607c478281f71ede276454282d912812a160fb81f506c206041b186f70f1607c44c2899b12762a060e584ff2f2e27fc988494193b21e2c0fb81f506c61bdc1b0818103e206e43aa8a81128e25044af8333150a21fc35382f8950b13cc27b853d12c12a0600a81f303e23c140fa8f6903ee0d840e083630eba1bdc3c5834b13b215ac2ac85670ac22a047c38a851f062a1c51d8a8b145a5c847be83f908da28ca545c43d08863df47bc91a122f6529a543c1cb26212a160fb81f506c206e41b187550f162a12540c1f703ea0d840dc83630eaa1e2c5408a8589e6141427f853d15652a060f889d90f1607dc0fa83610c1609f4055816d150228ec3b594a0950307c44ec81f703ea0d8c1b0860b04fa02ac0e0875d004e5e5c54087cf22c221f4926912714660fdc2364a81815605b40cc8569021e46924ecc2a113b129d61568f6e948307dc0f981f506c60d843ad95b08c1f183c9d84a0981a607649b941a589e613dc280899b131e060c0d249ff8c16542a4ecc2a30ad615645208a7d12c61b244ec89b3135625e435789fe93b315642b586c903ee07c44ec8a09159e5c6c56649d993b22442504c02703e207ccb6986af05ca29d450449d9804e27c4292879b13b129f60fb81f32f6d29de0f881f303ea3da411a8f0e94eb08447824a7184a6088a535c63f04f929860f885590ace07d431f964304f9297e195836c94bb0ccc8f88a0494b727f42a68a36949717343384a4183ee07c49ea49d78a522b7a4e9c34303ee07cc8f848ad92f20ccc4ec41db87361142013c8ad004e076c14e890c93a307dc0f981f51f963e9c4e88f7e83b7076c4568027053626120edc1db03a222b401389730eee275c982927913a6264a4ebc29f134d274e41c88bb107621ac3de84f30c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc7b485590ac2004c11184d30acb08dc2f18fac8a4f0b6ca1144d39276299c4c7422383ae0252009c1f503e23c3c0fb8f9b012a1c6c33282a50c6609f47d796430afa107c2a188b7117221243f6801305b20802009c1f503e23c3c0f98f690036004c53b82371cee3eb40459749079655dc7d041e38c921f820d2c1f703ea02548f98a1d03ee07d404a91f3128a0694507802704fe0aa40fb81f5012a47cc4c08027122a03744a281cd03e218cc13e80ab03c620ec3de8a7701fd078ebc68a20834b07dc0fa809523e6283c01382a5143e26040d28a1303af18f453041a58c920734281917f29de44d4445823b13ed05c641c88bb10761ef401381f103ea5a244ff9328821349e4b88892c816f0d545388356812b02dc4ec802703ae02540848985136626041528a610dfe269c30592d9136627644c28935134206940e99310821302540eb8171016e276411184d3054a009c530860b0212283c52386490ece078c27f91852761078e07d841f1476078c51f8505039a1e7c969944d006a543443041e383c6142c29c410994c2182c20f81090a4e078c2b28a1f254a1e2a2b2d2bb106a2294419882703961dac01381e70c925a142e385c30b9a28843c584ff07061bfc9f793150e4a1a2c2fa93432899149e95d8835114a20cc41381cb0ed60e0c01381e7143a2af44e586ff27de4c54324968509fe1c9434585f5289a171c2e1934282134aec41c88bb106a22943b5841f03ea159428286fd0dfe287c50d810911aa14447d544d393b2088c04a81d7004e295c1528a61159a182c96c4223812a075c111896d08c314ac8f6422383ae0254065817107ee02dc4ec82a514c2182c23086fb1326088c5078a1b143a1bf40e987952621088e37d82a514c2182c2ac8561044616fca478d2509e6149c3b5966309a5149e0138a471476192454042238dfe1bec1528a610c16149c1118569175e4c42111c027148e28fc51d8a270c921d9c11185cf0c1d15a6013876b03a6134c55e8a69107219242e788bb2d0d149e0f981f101121e72230c9d9054a29843058027128e259c49a8649138a258204ac1d702e20fdc4ec802704fe07c40fa82a911e618d413e80ab012a251c4b6890b0ed603740e7837310761ef407f892127fe25a44b093e5097a2564bb2895a812b02dc013827f13b20aa40eb88f308c207c40fa863504fa02ac332841f02e215a404a893701ba149c3bf80ff14ee241ca26885f0a851dfe4ec8a5703ee07c4869883906da0cac19c82f113f1149e04a802704fe276415493ff158a13e4293409593b202dc013827f0552075c479846103e207d431a827d015605c41fb8095122e1dfc03c8a2727fe293c51f93c1097a28ccbb28a368eff009c48b80dd141e05cc2b481f104fe07d4154863504fa02ac07f87b70fa22294bd38a0b09e64e3204ac9d90ad202dc013827f0552075c479846103e207d431a827d0156107c0b892bb2f2e20ec3de877f122a037407f8a770bea0254a2690d904b11dfe95d8833104e20ec3de979713b215a41c1802703ce1e2c3bf93ef262a141404a944d125a047442e80dd01fe01dc03a878e88c327644c289b3130224ec3c5877f0a0a26820ebc171016e276401381d708c226144d989811336263c3b584fb0f1624ec491890d039e4f3421592dc924707c42ac856703ea0a940638a6a88c31184013827f13b20aa4491893f02e1248e4ec8027151a28b448f876b2e224b7441d80ab0f7a2504039888488c30a9423041d782e227640f885590ace07d40eb898514ae28b44a482a5148e18fc30a827d021e248a4a4c9d9145a2614013827f055224fe0f881f31efe3cc411b8235209e3a1c33d944320a2108c81241d78ab2159c0eb863f08c22574828446193b2009c13f82a903e207d42ac85670c7e09f4063894883af0a940f881f508c209f4b21956903ad118605b8171054a118433d893e939b060c28a929a927f07c479881f3095b413c11b8f7e88c307c40fa89b31302263c486876b2e2220d4452846104fa182ca0584291da51186486802701564b720ebc1f103ea0a9413e80ab2c86075c2308ac483af02ac013876b095a4c1428092dd123d05c60b8893f03ad264e0f885590ace07d406382a5132524fe49f893583e215642b381f5054a24d4063899384fa4ab431f4935854a24ec95589488f2b288c27b8a1a8df7060c28c977e83af05c405b89d903ae295c4a38a0f147e1bec111c02704fe13cc27b8501147628b40c188f304451bee4ec8a570ed21bfc4c2802704fe07c40f981f50df609f4305940b11e221649648a3b030614547c18f352efe08dc154867b20b11bee01380ab018e28c448b41d782e202dc0eb8a2312da2b149829279106626cc27986fb0156069a37dc777004e07dc0f981f508c2431c75a8ebb1d820844141834f141a273444c44618eee009c06392dd126d075e0b8876b09a620d4452846103ae02ac37d80d3018e1e54256c4ad004d241e0f881f3195d1e5627984f70a0234e453f46fb8156009c4b0850112a6032c9a7890a83af05c43b584d3106a229423088391176009c0f881f504fa182c0eb89610a02254c31a941712cd075e3b584d3106a229449a8460834b009c13f893b134214040d2898f03ae23cc15444d383ee07cc1b79279065629744d044618ed605c405b802703e207d423087290c16) (ReplayFast.packedGroup 6 0x25e4269c79b0a4905c60d58013012a009c0fb81f3055a4eac7b7882d0422224c4c7954702e10d460098095021207643be978f249e06ac01381f703e6266c1a3821114ea279a1a7c1ab00260254084924f004e07dc0f9890d068e29f44888913069b084453a41e38026299404a41d78da217aa0d5c1f703ea02548f981d7122a06ac1518a0f1302073c0f190d3144220e419f949a835707d40fb809523e60d34055802703ae245406e8a1f282606aa1a6c1f703ea02548f981d7122a009c0f8827d0c1618cc50f86492e2a06ae0d58a0e83af07dc0fa809523e6004c0eb81f703ea02548f982a1141e004c5d793048617005404a81f103ea004c063827d0c7a15ac2ac85670ac24314b90851b2efd0ac632a8013012a14b40ea933703450a0e296935a85030cac0fb81f105e222b2111c1cf0f6a434c8b088390b4a1d2c1ba40e181c22a0a0f1c1f5012a009c0f8863304fa02ac99441d7a56e28720d5c02703ee07d404a91f3122a287c4c08a7d13f61e6c51041a5940628049ae92b7140905c695b89a081c34cb404a4013804e09fc009817101c20aa20b8c171002702548db801282e30254009877b03e207d4319827d2572590a084c02701c709fc15440e1812a4cd4009c1f703ea02548f981f102e2069400989fb128603844fe877701c61de4319827d01565a4c27984f90e861c2c50140e393fa025453381d7140103860fb81f5012a47cc4fd894302e6088c01382a10546244c503877312fe4c7429a885124ca13cc50189d51401004e0d28223002607dc0fa809523e6009c0f881f30356251408480e1141e0a841518915143e260497b82112d3e2022070c1f703ea02548f9802701c208444c040e183ee07d404a91f3004e299c0f18a1301ba038c0708564821307dc0fa809523e625140d28013004e07c40f9874b0c92193c1418a1f142e0a8c31982a5141e09f408480ab2c8620ec20f87d511aa55047be8403143506ae0f981ab1efd078e93c9163051506ae009802704a6069411180950e3607dc0f881e705060a0410e81e31e260c2c158877724f220cc1a681ab02e60d4420f863d120622647e886d50afa44321a6d2791066209c013821d042202541aa8701069a18f4269434d8eee07dc0f88f13012a1c6c0f381f504fa3f44055857d12762414b49850322190c2e013821104460a8c4d3877313a10ac601382111309078e013821105020a0c1a6830b0eee078c15189848447074c0e881cd128e0a8448541e38ede1dcc56441a582e22814009802703ee07d404a91f3143a09444b081a503c6094c484871b03e2079c0f98279134208447b78f051f0e0ac415782ad0afa27ac1118e73021e590c496922f083e28fc88683330c9a556a111c57d004e08440f382430062081c3f187e70f0e1f7c45980e300ae193436b8619227e20442d441e3804e07cc75a82111341069604a802703e207d4055827d0c1618f43198a83157a02cc324892d05424b5c51f4171802607d401381f114fa078c51f8961039605c449682a5157a19243ba9289107620f40d280ab04fa182c4d096850b9a2b020d2c1f703e6153455181cb03ea02548f98a1d02e6009c56086d111420d3c7b78ec1050209e40d2417183c629f451f896104462a0c0fa80950026009c0f881f301f602ccb218eb504fa0a0c3198abd02e24a22111c1f7039607d404a91f3143a05cc01381f10c7a09f405580cb125a03740d2883b2e221dc456041a5812a07dc0f987d5036e066409f81a483c729f40fb81f5012a47cc0f881e302da15a40d5863d04fa02ac065927910761ef41118945121605ec9f2895f1a9e2562111c16d03ee07d404a91f302e605d448a8a1b27ca353c50b41ab83ee07d404a91f30356284c0b98952835707dc0fa809523e615a43bb81b303e206ac07d964325b64c1413e80b3086618cc1114569941e05cc4a341ab8356004c01381f703e207cc2b48173069a251c4858f131ede0a941418967127608cc11b85568ad307dc0fa809523e625145338a0e83c707cc013801303c60a047bf456583e607c478281f71ede025438d81e703ea107c31e827d1f0e032c2f8857d1202187c08e803b11661e3a0f1ca7d03ee07d404a91f303e2078c4a28a0f0eee299c509863d04fa02ac2b494a08447074c307802683c729f40fb81f3012a009c13f81f103ea088c0f182a90c6609f405596430ad215942e381cd0f3204fc194852926b5171e0fb81f30a9a256c25e89688acb1f3c419953d0ac915a604a81f703e613cc9ad970e83c729f40fb81f30a9a025401382a50ad2182c31e81e303a64c142e385030c1f259c32492848b8f29ec25e8a8883c7009c4a38a47145a07340f14569854a07c42ac81f30ac207d452f4565a4f2251a111c095130a088c15281d709a5088e4c28777223224ec04a802704fe07dc0f881f303ea0aa493c8633107609f40db80ab027e5a4c0d2c32909e64d6a009c0130546004c04a8027034a24ec4d089a7054219243b9890d2312203c8b08893117a48b4428866f09e6266c305870b0fe106960f8855903e615840fa8f110aca3db2009c013147e293c0fa8027130a07cc0d289fd04223da20d2c1f703e6153425e8a368027069401381f103e607d47b48f0f044625844d08173039608cc11b836d106620e441388bb00260d5c55e87492281088e0fa81f11e1e)) (q (ReplayFast.packedGroup 6 0x2a460a781c481d7077407581c4951f092cb7790bc951b03b4a0645fda3aa17f42264a8b88fa57fa544c47d0a2203a2543c58907d2179a542d593067e5652541c1e1150305440b24a7f81e60a6253ec06b242929ee2c1953494f30b74ac14a7785ca4e1253ac58105b200eca12943711a61fb4a964a7383120712538c75f0b6e22741e24a6b8afa0802534c32f183a149419a8c2094cb060c28d929a94c75cd479e4a6198c631846078c69188a143c6334a5f83e61cbc39a8627238a15b24d0cbfd134129762ae869b14b74b041944a578aea0e5a527c0632579291e108813c80130f4c37585730942002471447ff8fbe1ffa520d10b006e50f251fcd21097a347a51ec7e50f1a521251dc5af07d928de1f685af0bc528ce146827c946315542f14a2d8aea4872513c4452add288e22290ea944300c411a93f4940715fc5014a1fa3d60ca24f3c11d13cd287695e8a1b853e47aa50bd16d0931284e018823528b128462189410941f0f6ca354a0d80c6535a505c03100aa08d403e4a078aea53ea461c3d311852816901823094070b7490444cd90b621bc266495d92ba141427b8ba8907f00f4a59883e940321bca9c48c38942276c461942893ff19ec2f449fd8b6217924fdc67b239927e6152894c93ef13dc5be454f807a153a4f8c299055127ae11b941093cf00f409d91910725276e250911c93b313044eac4bd1c11274e2e585cf1705274687c803d2965272e53c858325f246ca4e2c0530715175e01d85d6894f1b443b684a6938758d45e249b3846e31924d3cc7b09ee31ca4d0c99b17de13dc5f3499b89f21414716499792be34d24c9c95d1aa1263e193832906860b324c2c4dd2d49135627a917e8947128c26a4981814625fe0af96e492f3140489a496dab1a4e924b4c39b1c2d259ea6d82ce8db71b6c0aa84b292c3161ca97495fabf634bc27d8d4492bb2eac27f8d4486e3073c1b8495b8ed65a4a4acc501260925263b38615282d251ea319112928b034cacf494383aa210c94d49418ee619c249fc0dd1205241e27f8906927706f429f493783a203743b9864910da219440887bf111622f48c4828b020e041429a94170ce2015401684330be215c41ef823d0c3e518445b47db8a061f6a49ac47d0965038e33280e2925b07840b149298c1e058a491c06d2ab924863b9928a923f02cc8a44917a4de45ca220c4410836180c3a1491583aa46740cf4913859a0b82488c31d0dc9243607a802892170d0c4fa46fba6a61bea484c5151a71241e0ba92432b42568a482c175039a4f12481c1d124751b6e25893a50db60b2a000c001000a04e2480c29f28c9008e27d86470045176e284853d03764eda2ecc5012f8515062ed85410bb116ce2d9971c91e7121c34c812e802b0054add48d5802a576a456c0152e99167600a859c8e1f00543874861802a5d5a42fc0152ec5208600a882090bb00549ba482b802a2d8240bc01525d11f8600a966e8d87005436147cf802a35223cfc0152bc11e5600a95528f1f005487b478b802a55223bfc01528011d2e00a93f281cf0054073472d802a4f6a395c0152791197e00a865e8e4b00548a746fb802a4b0a36bc01525cd188e00a86228ca3005432846d5802a436a34fc01522c919be00a91568c9b0054867460f802a43322e3c01521a100a600a80288adb00542b645a9ab464c2c3954569887a537a2b3c69f09b212222b2c03b284d149e01d85268ab315645398a69097a298a2acc559098212ec5564559958212fc55143518a0a539a1a7c7570a7d0d3608e868b102d0cb60449440861b14ac93f430b80720e4a070c55501c10ac60e7837485031dacb884251867e1cb2110c4fb2665084e385966483cf00fc4e141e38e1657120ebc5832cd506c604e81b08357054c41541a5887208820b8c7772e1504de28895ec81e7005413f802701e50426a8f849c8203074408040e18aba580a05ac5111869025601b943e804b07b4a3e4013802a15ac2b0855903c6159c04a80250ef2004c31991472e4202d41588024816b078c0128013012a009c0f880210ace07d420c92b3054a18cc151827d015602d40848137123e038451641378356009c28784f5260a28ca084c027147624a4070c77725b902d604a80130ace078c01084192566038408480b5256e2aca084c013012a4adc54940b587f240fa012c171021206ac0098095004e07dc0f881f303ea02d4063830b04fa4acc3058025130a269c4bf899b0c921dd42a68705132e075c4d5402583e63dfc0f88f31004e084c0098109018e07c40fa827d0c16025418592b3016a05c407d81ab032215ac0fb802503ce07cc1198237026e15342448963147a41547d68ed9070a048c128803728e904de01389fd140e19244e040b58356009c0d28251021203ec009819103ee07c40f98561018e04dc1088f6f1e0a3ad415680b50aee16047c2914b1f1104de0098109018e07c40fa827d0c160bf40b88027130a269c3248137065a0a020d2c171021206ac0098095004e07dc0f981f51ed23e6c108830d05fe26144d394e3061619243ba883325662264382899a82e30a84084c171012a004c084924f0356009c0fb81f3134e0d1c4f881a5069a281a0d2ca7d021105c60848a7d012a004c084802703c60d3c0ec877d2f1e06ac0d28013012a04243be81e3069e0d445b2802702e2) (q (ReplayFast.packedGroup 6 0x248c1e34d1994fa08aa3f9c1bd0fe5339e36e8760995f3c5c0144c35868647ea60ed1c504612fd618e87608db706a436d4bd98bf22ebe388856c96cb4d3436f856c96c314145d14ad1877616f2567c05d1c2911462948450878b16cc1e246dd8dc21b742b64acd8c061d821b4c76106d24d143724ac9813e03e2559d65515331bcc3779060899b13347694a95a9e204ea53ace8714ea413a266d04d207e13348254a7587ae40ca529c46d2e763a3a523c621228528061c08383206127e6009877910561cfa4ecc5b9264d0c7e9a2831f0bee15b243ac23110ba19340e2485b838206f40d1481398ba12f462a419d833a066c0e247ff857e00a23ebc11f2e651e4e35f82fa8f230b142b6473d85ca414a019c5770066521238fc57529b11a3e0af815d2c191a2642e81c48d0f05d437e87d68d0b017cadb45658382070c0974479881a02a223bc66f0e790d7e15f960d00510ade3079102838f21740d14123a94a501a08dc85f09d902462ad826880b70b7c1718f5a804b44ec20e401b93f2018c03080190036005c0278eaf2886107c1f4858906be1244bd0848b088a14442958437023606e40c7805b233609ac168802505d20592012c34b06c64394388856d0b36024485390a91fc215e4345802507021c7c7da85f10699009684280251f65024609180911f8e40c42f795150af240f2048c1c701223fa42bc8689004a3e720e3c0911f91048e81d8fe701231a3c09182b7102a21d4a9c405b86963abc34381c708ee11e402d85650122421a2b2c57d023e159223ccf4908f2424223bc34b070211dc3428f5d1e123d7c7a88f1b0b4e1c7e2bc85ef06991a1623c90a1216e3bf47f58581023a294a23cc03b0afa081c3f187e7102622cc23c90a32b0e3f7223cc57d148e442223bc05b023e00ec23b84a1213a15f410387e310de54e423c86891fbd11de02d803b023e0e04048857d040e294c3f18a011d85016e7a7805b0121071e3428f15038e11da343c35904f91a167a782e5209111de82b868505ca11da342c2e51ea1071e82982e5038d024677c8385012242547a58581023e294a048c091070a12840e390b503d200dc08f86892329046e4fc920d02be0d7ca218437088a122cbd0849102363bb484e909f212e40342bc86ef05c6116601a9434823727e408d920c88af4d1416541c79eb2016e02d8f4682370e0c2c483e913f2018c0af8a8728860d7c222848b092200640278eaf13b2046c84790a91df6128408f8091006a1e1c3c887c10f2604e4a9c847905a23fa434182ca823727e4031944307d20d7c0e3811303be16240af8a8713b20e0c757844509165e84248805f0032013c20f87ff1f1e404c85390891de60b8c37785ef0af2169c048803514ea0aa4332861b115e22d442d87df0f0e228ca5c86850d0e046408d86b908b2115c38f4a7592d20a7c14c825b0bca09ac2ae8f53059e29d2543d1bd0b5a179a3ffc3e902be510c1af84452f4227e4031804f083e276454a87ff0b362a1a54ac3831df24064171811f012200d4a4c94548fff27643ff8a478cca17a24ecc1e903d607b4783826b1ed90d7e4fc808106bd25a633c95e289cf180c20e435f8b120fa44fc8ab30cfe19e44b4815f06be125c75780611532006402285e7292e16b4244925709ce1d821afceaf13f20fa44b4815f156619e433f806300be006400b8589008a534c2f385ad053e0d7c4ec8691152127662c485e70b36525c247867b13b10d7eb9c8abf04d20d7c92b49d9aa6e45ac7d38f31209641447e59033070a1a3ca9c857d0be24ff24b4ca9507d227e42c485e70b5a2acc33c973f00c23abca218a47222e2a6456489d91c9612fc4b44ac99c3a393c25d8e5e948f27e41f48ab3053e525c03185890bce16b48de8019059e2a5433d973f00c23abca218ac915322b3417886c504ea113c1fb8a4713b2387425d8e4e959b0fa492e82d3159728fc2924ac9ae7e0b5c3a282f50a4a35442608d26952b2acc151829f28862a540698942952b2acc33f83e90b12179cab889f900c616b48de97390cf6005ca218a951592113c13a8f311fea3dfc11982fb14d12b2620e84e3092d2a5675789f900c22a641f480630b12179c2d691bd2e72525c55986790cfe19ecb9f8019002e013ca21848f02ca06e4564912309d60b3c13483f7087645ac6328a9520163b2c7df90131f3e0e0401a808f023a5404a9c4a95ad8a2aa425d84c117ea38ec54a8ce695931c6c20e844f04ea3cc47fa96c518ca08cc7c893d715512b1eb788374951f0ccc1088a8e948f32646768d83148e38fa111c22311092b160ef816495870d7c13447ff8bde0e0c2bc86890ffd2b06385818e957f55c42f344cd823e065c01a84cd0f8204ea520c09114812af60d495b895774444947916c80b7047c1c185ef1eb63ac47838091006a1a242bc805a898b00d426294be88ef0e0c7ad8eb11eb23d4c78386890af2024401a85ef08ed28fe51f84c1097e34fa55cca63092d2ade42f840b01512ad668884bb1a152ace1f485e894eb3f2c7fa8a7520a52ac608681c4955f0b7c16c8fbe955b3d540cb8eb09557102c2754aa9ad9a5b2a4fcc3e90bd20fa44fc4aa78a0a13dc5ec4aa3824e00a254fc189153b06140144a9b8b120fa4bb0804515192a668ed8a86952f029420d4a95ad2a4eca111c3330422088a549c1bd2481) (ReplayFast.packedGroup 6 0x5c62920d2412d4231dc2e58c78a59f136c24452c98bfe106a43bc8770e7651da961c77513914ae679f87ad1d614ab61138014a0f70904a084acd8efa41ea331c6630d2917fe2ff8acc9dc351dcbb944299dc210a483552a5a3423cda83acf2300b65efa77bd0751dee426a950d4dd289e197444e529b88d611a49e381bd038659b2241c483093119ce2a8947a897319cc25c4be18a062f822a5d24f0a9548262e892091bd14a2e9048c5aa4df1d3c9884ef7884a3bda657c85f09de02a46575261ab1a0faa92cc76d266149561ac9481059d479612f91e48dc31b84960524f8ab6154c2f2524daba20422352c46f0ebe1d74352879494631574518524b83ea04b4a2382610051274e4e98c030ba22e02922c79508dd49066308df90b9a37da91dc75b0eba16f290ac58f08725102904c5cf0b9631728fec1c926dd4796113856ca3bb158cbcd51b7893a12642848488a36717345ae51ad8b9a2f028d0c2d91f9d465624c82f9025a259c24448078d16201a52fc1bb033d18de31b8a5e920b13e4482498f829e263a200c1cb080120860098820816b004c05a4a5d8d4629724cdc5031335464634c89669cbb00e4a8140e18ac60382160c71105812a2e3b68e5c8e271c4c5454a9b9536006a8c2c6992a6d2aae0c58aaa92c30bac4b04fdf8d423f7a8c0c0130ad907b62fd9512812707b404949bf8c8e26fa8bdc76d24a94596b0093a48d5b1db435651638a0653ba8abc7652f51201e1c1880696631b8c59841a183aa06823e7c1f70f9d1cb6af4872ca29f438cac645d78b42175a8a6c62f0026205c32885bca28b32f462882111ab544ee87d82272bb1291e20f8a468f2300a40c28790a26707548f182b68b4f06442d396991e29169e8168fa11ef240847e2902f03da000c1c085a70d1615e49255129a9b645b2893d44704c657627b8c2d91ee132ee0098cbaa233511c24c4e7d9cfa370a4c0c09f1301442e1a191bc80b7016ca044f939f26113287bc44d083a43b62888452856b527ca6682b4a13337142828bc49dcf3b9c0f98320a0e7426477a842520e53a5e74b85e6a1d343a4876833b067231e2876cc51067a370a874cc250672343286dc53109b6126269fcd3f1bcd186687e8618a01f108c807479180261e441b350d9a0765b0a160c2c106c543465ba8c692266313a5d9cbd1066e2eca6cbcd1d1bf2365c6fd805d1ac92ed65da8ba0a19f30ec64c8c2d192e01746244bb5976a2f7a866c1cb2185431e2838bf2a1871dac98650b78eca1abc37a4acf959e385a3c8c2630f220d9284bc5630c0a3be43b04ebb8b8e12d26acd097235132ee3288eba948310ac5204bbd989e32ec1088d58976b2ef45f0805d176942a60518268a147125409395308acf159c24e44d989b21262316c5010a062f4a311c62d0ef2188c337934c96cb2d943b040eb8b3e077453e80eb22a942863bc8742a13b3dfc79882351d0d425e3ad8b64a12b029420b50939cca0b3a848ca7d22a9423e2ef856c804b00942b650899e3a1272716c1831c59421e0c4887286730ce419f8524a10b1c34778507b8e161d82837c75d0e8538b63b081811c5941b68288ed308624092809d0131e3e3c1411d8f36a027404c12082331f09398e3ad8e62a0d306143a543d59d0e0f5481943cda0660f348125065952202943a550498af65bcc30d440d82aa572c014840d0ad9347eaa58d1ea08f47141164d1fa59e19424c2c5b31a3d180e3b09735130a180a4b6c96d0a9938463aa875d0d012a9e8158e85047a3de24b5c96b154e2f8427c8e109fa73f4c3a5503b98de31a42828b74a0273dcc11b8ffa9d133cd4744824320b140362ae8fd309c200a40c2918c8c9b06fc054864c9fd713d42818b7c983f140460f4fdf86ba04a41674fdd86ce061422b83629fa7062c0c487189f7f193401481c502520ca27dac85f152d3ece072943a986b0be490882ce8ba715d4a8885d285730ae461a4eb38ee25a4a6bdc4fd09f237d2613cc8d09fa2dfa60fc50716fd143e6128c1f184e30b4604850f18552aa655484c1097635ec1998dd6897312e48ed856c82ab05547594ad18dbe2b42358c58f28810cbe19786b0866b2e0c5b7833516e53ebe3ab94ca9f3b049c24c4f69847a3da27c9c41d09be114a7c7c0a510be10727b5c43b2add3806631833f1c01180e30187189ebf183c0b24f5dab163cfa7a8c05700aa3dea7a5c01300513d266fc94e518c13cf600d882515352a3e6308cc91b5237d45478d649e371a2c7ad415b8dc6056c19382e90a993c56831902d14063f42784cf871d1608f482f4a698a9a5cec9d246b194d2149419f86b09e0737d46fd8bd50a0a3bf66fa93051b51159e2b384989df316b43724ef18ef21cfa777c695268a0be2775cba10a0634826f8cdf11bf212f46fa4ee98b420f6438f4ee78dba0c92771c6dd23f53b7e0e181bd02c93b3636e83289d7718242b64eb3890212ca241c4830a613abe1cd84989d2f194c9f54e958b6229f443a4e5d8ede1d9472e4e8d8afe160cb208f669b1b05d46c64e738d2a5cd424c4e6b8b5e476a732c761175f44a45d74e638c122182727cea507b641da71dc75b1c7538fe28296509c77182436e4e2d8bee1c62704c75b0c11359e31b86270db9354e34a93b49a93101c2364d3f9a2a1abc6f24acf9b36359c5678d209a4b35a402e8e189a3f)))) (q (q (ReplayFast.packedGroup 6 0x107c0d4834702be09dc168826f04f20cac17c967d01c217d48ca8c3512ce0ebc2f488ff2e2e4ceca8947ef835209dc16890731e6117d6009826f04ee09e417c8499093a0384a239195186a259c29888d5237206fc8ef41a983520a6c1a441a98fde16342fa801304ee0aa4a0c837910ee581424a86290e5e06a4a8c94cd2ae216cc1f595531e62468478789b31ee13c3eb70946a9d5730bc6168ae918121f6c5b64a07994a33dc58f8c250f3634c24f5c49d093219ccb3493cf21b614c41f58029038a11f407894ac8fdf09dca8545f58c7618f420f826f04ee09e4b02843d204e59d490c93b52436471c34195cd13d63cbc7958f131d563c147878f370706281c2ba81ef0bea1fba4f5c9eb26ea30a24f5c9eb2341409e31e863b0c56581421e85110a5613cc039826f04ee0cac24c8abd08e606a4813837905365064aa980870106552caa4920913f5554e67a8d231846348458e8ca325a62022aa5c5250c5618ec20f801304ee0fac7868c292da25b4cb5a86eb1e6d5526009836306c240345ec502785524e1c871817126e540867bc902120563f144619026aa7f00ec01e8f2a93d70b647e289eb1edd2af655e8498952f1d6c3af8b648bf717ec54b553da78e30fca4c5537a93230fc8704a8fa4822a3aa9ad4db288d44fe6c08ceb2aaa44faa85d0251e624c2c9c2548ba49230fc1f55347814e0d6c134500fa01e186a560c22d238a1c34116822b1a32471400b801915812ece2f7948a866b2ecc19a518d96e602cc5774bb397660cfc1998bba9247463400b801912453e962f885ef1f49103e20786dc9c4b38c425f8e24a22b1c144824a6ba68e542c5354915a22a2452038c60f00e1523e36e91bca22b033405f860f02c129ae9a3948e819f150c88a8a6a8183033c060860eaa5b02ccb2b54e586b65392211d025207e108c82854af886200e4a49501f8be2524a808c0a10835403e87e83948d87004c3bc86c28c9b070c326500781420712802d3450d2a0bd2213c44d295e3e4c1b344218842109c216900e8843401c80f8421202139960098e650eb64f2a186c0d306193c8627f8e5093ef14144fb47ffa3921ffc1b14e7fa00a39fc1218f20aa3f0a7cac655198d761b042b6518f859e511c8c755158b4a08e408350d1a1a23182a89cc69189e2dd47ff8c66a00731d46288b7718e63ffe27c9134884f400c2138ffeaa23583406a51e1802619bc8f0550d81663acaa45c57d2916081aa81d50301a9542e131856c988f30946238b7718f648cc63a5503813a09943045501808e48d230cc57b0c320e5aa7ecdb1067e3852a5cd4b9189e308c19d8c6ca9f74fd44b59134a9f3325c62c833b18593b2e2198ecaa9e3004c732875b19764d141b144c78032131aa76c49126d553a65788c4f18c6269463554e58c0a1c62848d1c521210f06b9d83c0a9b34b641654ff1a8d63fc2a66c15116ca12e43af977d2ded1e060ef878106f9532e0a893a523b608c2a5fc5f1103130a66148525097a30b2a5cc3391b6a0cf46854479805211e42b654b388de03d495e54a5aae215b2a51c58923d5527e36e8326878356a41e083c30b6e0c9aa4cc66101ee0a62a47d33d0ad9522633d9142a9031d842d986e4898f005c0c78a7c86471b74191445b88b6131a0abc157237551f6000807aa8f7047441f547583820a62900d2d9059d248e0c789228d7356341f646b3a88e125a2a2c6b90a8a1aca8a7d14f2401518ea8c8002a8c35cb48ac954ea8b7405c74082431e45490e27b93e91206222c0d9887d248551661cd9392a8af29f495e4f4da1ea30fc25884b30b723d322f2c5af0bc951560948366a89b4b64166543f81d206a4bb7543da64e5b4299dd33b2da950ee3ca8468a86f5ad47ab54358932135c24e5429ad1a0dd4b0a8e5aa84f1734126542385b23f12a07c7bd22414b8608492e0a813114c22684dd09cd50061498328a7fb36d42e68db2a7ef41f4a0f8f60a31b46341e353f597b6382c4838e16a7e74094a0f93eb87b23d5a9f3c2c1031d4e4684593909483417c8228ed914823cda973d2e71f7d4f8616c8fcaa7b75b9c7ca530b8e7a3cc2839d6b5204910a6839930b08514f3646a865f0b791b0e31986c30d01175e79885d71efd3e468558f91046e3d529e4c75d0531431e8638e4aa7873e7408453bd90be42529d8d63d0051271e2df89c6a757241c6464f1b9e363c629d3c55b238e26629c8c0951e610f261e48680a6eb5ad4b685373a6ea4dcc89a80df1a1d4e1e5d58d451a2a241c6a844cf90fa133a9bad3732e4a34544818d16a6e72c6c89a8b24a6a7038416752e7803e4b9c0e24095ad6a02529a6c1c106cd4d26b6a9343a70a409204ad6d11f420254767533ba70a5b4299bc7590531279e7558f131e56279c79a53358076081a999c2bd2cb946368c685b2a64f4e14758842f1ea94c8e39a872f19cd4c6ebb987850bed4c36a6090e2a61710bcb6c44cf82ea133a97cc3b7080a15b252fc1bf14bd4bd6480827ca59f1274967849893af18f44eb52ed90be13c271dc75f1c7548662a89218a44300f49104ad195a219ba974c75b2ac94a2e61b97af18d948268c695709f8748249454f279e4e0b647e149e7832e279a973c329031253d2971c5ff08294b8624c849d2f32135ca7c52ddac5e4b66094812503894b4e29292d31846173469152d38ba2) (q (ReplayFast.packedGroup 6 0x40361a28a530c76475c036809504de09dc305960509e65a6c154832b129e30d680695252b71294e8a08347012a09e4b64827704f202548a0804d068601b433991cd23ba475c009826f2a261634bb982eb26365d54b2985f90dca4fecbbc91a5186a06f49728a530a6210a47815513868612748ca84992ef2591a8a0c06d0ce647348ee91d7012a09bc13b8279276a4504a89837705420a6c1a2822d2a520b24a6d92110a6154a63ce95b90a4a554c2608c2caa27450403691d7012a09dc1a4814f22e60d24298929323ba4ed49f5d30b1595450603691dd276a1272810c04d27e53a262f4896b1d1130d600993d50fc245040b14a8ba7a230d2486ca8b0ed21dcc73040f181e224322b4c6930d7e1a649f5869488c7118c2b44a659d4e08d47cb406da65a475c03687350e5e004c3149519238a1cec31e809504ee09e453280130c5201b4a8c87350e5e0254bc485b31d1d2996bc4879d204231a463084f50a06319c5328b74a3af02548eb54cda16641e41ee8ea69eab51ac7aa406da65a01b29bac46f01e25c5a036c06d068e01b414d82a1012a475c2f4827726ea3a3c1a28abd2aa54dd604a806d093a1ccc1bc91d70bd2004c2d988d52b9a4dd4632406d812a09e4b64809523ae17a4009826f04ee0cac15494ad00da3a3c24e85130a5a1ccc39c95130f3a0a4c8e28e7311a901b6009849d0e661ce42d983c52c46235403695f0a95b52649e38c3f044e0c6c95795f111a911763ac845ca25344a48885491a5b25e72613cfeb184d50063ac85bca7e71f840b153eb85520a4c9f3d70f0691198e14d8662a79319243238c12a723471446a4cf599ea1e6c6114a97952e12d29bac01304ee18e431487330e724dd2806d4992019475e1fa91d707d94dde2d697ba9d233cfc7c582351d214dd6117879c8b8f02a42e3422f987e08bc67341778b4205da9b9d57123994cee35093caa6634094a358f3086bb07141ae944ca543075c2c08577210146be9a18f3095a31d745684a3ba39a28ec2f45141837a27c2852d4990551426e53f82a8a04f090c7434e899d12408679a946b205140363ce94e8943f1b7450f4fdfaa6e0aa238cc7192d193f4e87a83489e27054425a8a8f8eae2a5a539c5cd0cd9296e2e6914093d7257c6a848778596052c0b1434f845a34647ef91c4822704acb6b409584de09dc13c860b012a044c2c6815f265a0d3c246851d118a19cc8a5887705a20d0c25282eb238e14fc3ab91a914b60224950908b13d65b549c2902094b70aa4a9b95f72b12422c4f5933b29d127aeb708c60869f02540af853883db0ddc1bc853e82270254137827702ba057c9968499093a147433991dd02260d0c252919505f212040f6810d14e507b68e3815f055252640f6834f214907b604380830daa03cc9e44113812a09bc13b8279151e296c0f68113069107b624e851d265a152c33985090a42126403983af055207b41a48f132b72149496990e31dee27aa789d525063245b4a4c90a491933c4c4644f2f964e2eb46aa8d07039254b2789cb17225e2c0a787c0b30205356658f8d35184a34c46528cf70ece03749bb4a8f84ee0f2ca854a5d8c8e46ba52dd171012927ae58f8c251a6234a48fe8ba291932ba49988c088e3323243364095802609bc13b80950686044c38c83cb068a0ebc0ae82a914b616344f54a5b83da0aa413f83cb0bd24c2c65792d321665e8c84d41138686004c14e8113021a05743c58a5d0b1a2a3c39d94772a5e486436e8a5a951f16348cf90a32a521fbc9d24a5d95223e7424c874b14ba062459892ce8e3302541a180130e3216340ae8345055227ae49394772a5e1e146a986dd2801249e2c686290efe4c8a38cc49d09e602541a282a9068601cc13b832b0e320ebc98581ed1a46348429290e30eda4dca38cc49d012a0d140af815d002609e4043808310421c644ec8293044e5eec3c289eb1ce6005238cc49d0932249c4f586390c52144c38c49278c7618ac2888719a2ca1b748b68328835340e411b8f7a812b004c13b8095079605740af81a9068e17a438c810d010229cc845858d0d8a1afc3c28927288a29c498d4927838a0204042862b002a5bdc2db85b3151e403424a4719812a0f2c0d485e9068e09bc154871905d6163436286bf0f0a422c009865f00ca30fca4c82992b1253741e281c10ab6356423e89268e3306a404a83cb068e0aa41d785e904ee0b44137849d05f212640f6967d01c2259c8b6908b2a6e12bcac495610aa2156cbdd87190c7d32be9f58f3e951f07140938fd30ec106a604a81a906920f2c00983790bd2422c3f79219276a5734a2747ef8d761cbc2d988d4835326cc0d44719883e4fca0d4c0950796127413b8abd075e07b41a48095079609e414d85e90a4a4b4c0d48ef7140d06a631e852b151613046168cab17562c946a681c92e3d0256039801304de09dc13c81a901f60a741508113021a50640ae8089010a02044108caf05a217a453982eb0b1a1b1435f80952ee65114b298a8f0bf2439444e933b0fdd02563c2801304de09dc13c841f0c56005404a95490a221c642d99390812b02544f34a7380260be4b3e80e1059e29cc3a54caf835226ce15083488fdf32bc53045f5a7ce12220d4c1a904de09e40af834705521fbc20f85f50b1a1b14bb99445274e17e421481c1091a067ca4845f58fde) (ReplayFast.packedGroup 6 0x8bc0b380831ef6016c11781670c7218a417d85250e72127479e8ab28e73004c39c8733137230749b9832f1ee93dee0b3807305f6016c6128c2d15d230bc5b68f1f8a065f3275ec25b28ea46e2755d1eb16c6523a51bca3707e938ce0e895c697b33fc478f427b97b20d9a139d171265a59a40f091dd06ba059c719835d265a004c17d820b04f609cca228a069c6716440b281c3029e33e6a6c82e115732acc2924a07a3b2059c04387e09373053c36e8ce705260c9a04ac277012912e696c82c6812b0d741a2835d1c660a6c13c81df0efa18a4009806d0b1e4c2c04a815127f60f9425c40959582163c04a8f3d2bca4dcc962870b0e662ae204ac60b0a4a475c5038eab012a01cc25e8ba719f235046548b21039a4bda04ac095137138ce1a3835c9c5738ac71943c5877612c21aec22f078a09e41ae43c5878a5ddc11743c5878a19cc8e68ebd17513c5e818904520823f244618f7c835306a47964ebd845e01b475e84432e7d3af6154834300da0f140d2822f04de09dc13c858f0c7e19cc8ee96691d7a4cf40df81c1274e24b275ec34300263af43f0892d238e118a75ec0112cf1259eafc8bc491fb4f349268bd2878b4cb4117c06d04f208bc1e2858f034e297c221944122e50f16117827726160f142f488fc878b01b41e281a504ee0be4117826f04f2004c2c7878512ce125c09686a31d7a0e8c00a82a901e6197c53f96b304524ec4a234ebd85f21e142c7863f28823af4a2391a52679259e0d284432e1a14c48ee85f91d7a58c44b343c580da08bc2c7863d288209dc17c826f078a125c1a191a52372511a1e2c22f0bd201b42c7863d074a0034a20862904de09dc009848b0e721ccc15494ad078a4ccc60e8f130f3a319277dc95d1a8508be036839b045d1b5698586d49d630edc32e84688d673af4164422f8d6608bc33991cd175309dc75846b3845e1e14036858f0c7e09dc17c8ebd175219cc8e685f923ba09bc00986b30bee1b941cf84970ffe12bc04183f29ddb17e48728ebd1fb92ea6117806d088619cc8e682771d6208bc03684432e1a17e48ee858f2ca61e140d2826f04ee09e417c8ba91d7a07545454ebd863217da5d4cba906321d825d4cf17228108be11782a895772ea4a7f46d59e623a1c8298f7b1efd117648f883a845f1b541a4822f002609bc22e86290c7a09dc036858f1d7a3d0447c91651576125a75ec34929460c54adc88fc8dab08bc137827700da0be422e83430daa0a640e095768dab528c61f83f3073e125c03194470d4604b438686d4845f09dc39c873326e608bc758d30b11fb558c292422f80da09dc39c873326e618a431e826f04f2163c1958e890a26122c1a1822f11fa118eab18ed32dc246bc63c422f80263c4c13f83f3258a08bc14c84630f3a555c4c4900301663ac475e8eed2a4e3beaac1cd2f097a34aa5d4c4f50a062ea2abbd1b90d6555a6236846b0cba0f1aab2c85b01a92536031894caac7413c3759052aac3007c0978485083555760e08fb508d544fe89f8e5aaab742bc37590aaaaaf2dfc5c184bd16f5555656b8503164903d6871958d01e952de3ca846ca79b13f42838de0a66718a436e96b326664f32950d0c10051493627d8bca9f0300d401d8eb0852f0a5c1154f7b8b0228827a6cf7b09423e027a2d67d24993d067a683489e5f52dc2ae94bc95932eb46aa85071e5d075e95081d71e8a15cc7a04aa3802626045648aa2aaa703c4237554b85ca40baa7bc1f529ee352601480f11a911a762db869c9bf3508c7954def9bea37dc6fc8da918c209446f755498026525445647ef8e6a1fba729c6d32c25131e263915490c321849d14e339c6613f4729529ba8ca4a6aa9bc2c70d420d9aa96c4bd1a8138be39797888f23004ca3280a70f21389e7138e2e80e301c40144095897a0252a31d46300f954a663797b118d1544e82982dd1f953c867908e5ea4b3327c64b85051705311e7558c46a4072b445b251d78a4a32ac5d58d4d1a5e496459251af970602cc57f514192ce14c2897c0bf019a00a284cc0bf019a426235ec72f0e6a1af49c8509983aa24a2810c243282118b631690989e9b1b749f340f588d611a407a96ac9d1314b40d34a53838206f40cf4a3bacfa0ca2516d4db2956106a464cb6d01662ba2349c66d118222f440f91610d262db45ce912f170d1a4e3b680b3119102565d380b3164101b604a8a3b2d3601b21aec521034d04de18b831906ba1d82036c095147609dc04a813700da09e43498c350b1a0b441758923145a5114462841f14a6279a516ce89091a28b261ad3b52eee4772349c137012a09bc13b82790c161a4c1fa91712d923d3461a82a89e9b4b4c4914a2d94a63cac5168f3292233d344884e8994a65b544f34a53a70a294c8778fc494a74e141218e8492473cdc9c2902a8d270b448d74569a26a3082225c22b2376480a09bd1d70bd20254b4d813705a209dc8d74137a3ae17a4529862b0c7601b404a801304de09dc13c8569201a3a2490c93b50d26468caee834906ee0de4331813712463a3c225843d20413a2652991d70bd215a4806806d012a09dc8a0837705420de414d969b0c16554c7448b7518de31b49ee8c689d13554ca89879c8897112c2018e88aa270d3cadc5141a3ae17a42b48348a01b14ac9ac4569812a09e4b64806d201a4ed41a287850ad1))) (q (ReplayFast.packedGroup 6 0x38ec1a44a9da2460c64bb749fba05e0b747e24603ab0614921e4c3f507d601941e444659c7e5882206c40d012a004c24e849927fe0d0c232826d05f20384b3e9447232a0fbc8fc86030bbe19fc33c8a6b29e2399421f90da8c07166470883f51976120e04188ac88cb0a7c24c840d0686025417c827d08ca17742ef912688cb02542cc83f507d6449c0af8083010e0edc551440d812a004c1058209093a126423285dd23c24ffc1a1826b04ea19fc33c89fb0906103424084871df217fc2b6440d8932127479494350026180c1f38083081a39cc2444603893246941f68a6b1ce6180c257810889071134241853109b232ea232c499093a0ba41048665012a0f2c00983f507d61b0c13a8065053e09ac26693ff13f6057c0ae8a9d1e52044c0e293f908ca03e254ed1431e2a3e9451dd049204927ee9b181d517f91b6e9d286da82a71d842b38153147527ae294849c93cf399c11e8eb4887b10f4292495f92be27aa231d3af08c638e24dcc083125126865ac84bd16ad266e55d8baa932f1d5ca00495f932e257c27a8d4a863f307c18f8b84924f123409747ff933626845f48c0109f62fda07fc1cf27e203fa266c36129562a72231d3af180e140c72f443d964a12f459043c58a02141c5d5431f8a06326215ec31f1dc5025615e80950c6a3bd204ac2bd04ee09e41378013087a0a6c151837900da163c04a839f091e12441e282d106820bac35f86c52cd25dcc33994450bee08b437285c72e9e1e7456443c5887a0af4151806d012a12449b58279034e123c1bc827700263b8431485fd1c5e54641e288232dc2555a04ac43d0546025221ec2bd04ee09e4009843d0b1a118c14f86250cf64ffc3ff82d10d7e0d0c2b68927073e123c24889b902be020c0ae974f283245343ad811b0bf613324dcc1a723f20fccac6879d1046555a493c2bd087a118c33d87ff06860bac16883cb07ea522c33d827704f2249c99896d1287a4e144f349278cf609dc246933112465b442ba9385243a3cca3ffc4630cee18cc33e8d530879118e21e82bd04f209bc009806d05520e7c24784630d8a249c1a444638b1a47743399653288a3b843f082eb0686159448891c7125a4c6a21ec2bd04ee09e4137801306ba18bc14f86250cf610f43ff89b92b1a5d3c8d2931908c526e6009826f04ee0af41ae862f0c4a19ec21e82790ffe0e7c1a1829f07e6057c04194191042118a3ffc2f906860fac0708f0d232910f615e835d0cf62ea215ec27704de004c21e89b90c6a059c1788793010e020c15e82a903be0df40b2890b0eaa052c3ff42bd82ce0e6c31d8edf057a197ca458298937310f413b827904de004c17d82f10f261b144dc829f0c4a0a8c33d93ff102e47e45ec89fa866b208c19a4bd985f6124443388232aae281e7fa8f31140b090482749fb85f6163417882d10796004c1f5958d076e523c4fd93491872311a4fdc41929be007c8c849b982ce021c2c680132ee619ccb299445140e1f840b281bd03be0aa43c293a7063e0a624dbd45b136e3a8c1208e70936f091411f8f568b5759ccb6a82411ded0af631d862b136e0af4956443d84f209bc00989b90c7a18ec2d581df0736059cb028165010e10f43f045ab937218d413b826f00260aa45028f2113f645d42d58edf0531281631d862b0c6a18f41e5921b2cea48641cd8ee3140a0cbc8098bd88acb0a642b28a7e937341944dc82a316be3b824dcd065137219f431986771aa526e6832858d00260aa477086290e5e1cd44dc832f1fe9419613b80950cf62ae2822c0a124892b264118ac88b8f171c2595041979a13d45e54f359e6a0b647e6503185864a822fec6bb0e5e1cd49c843cf8ac617f2019c3cf0065401e54795dc9c57514caa4499b933638aa35ec1f30d793fc60519254852f019c14b43c58dbe0f127f0c607268d2436299890c928f08f44a34389870a0e2205bc74d016d28e63b98a389d2b07cc74a487583e621d210fc2dd043d398e3af8e628c03180484b4fdd83ba41922fec55b0bf91a1e27f868686bf07dc1af4033848600ca18fc1f7063d110604e8440869b0b741a6459d802616727e4d13b2b513df6b5d96b8838f020c0e34f7b8c8619143ef4f75992213e464b4f2185f62ae21dcc6610772352272cce5917fe301c27b8bfa936f0af436e83270cbe26da1dcc3b92aa5171e0df81c30b8d3bd61cd806c9cb33c8428284f91cb13bb6165945505913b160d1817d030612226accff9032e3b12623cf232d6a4002326c64d0649307698694988d270b2c1648129237117ee2fd90072e2d025604a869300da0d7413c81d914be45cc1cf8bfd81062082564cf310076501c3f587c90276047c08e8fe08d271a4c04a46b38c923aa2349c01304f2075448a91e327a209ce043822f810600a204acc1d04ee09bc117829b04e63dd42c7809523ba18fcb298f7b06f23bb435995b9188e0a6c292860b23ae0cac1cf858f0c7e0de42fb8377034a4774339827904de004c1a287e127e61b946ac83e5126a2b245fe85310b9a1a4c77a4f7b812a59a460e82771573016c55c4095845e09cc04a8b5e9eeb3dd4036827904de08bc139801303be059c0b2808721121f827bac06d16be08ba60ed6c7068e08ba3ffc7ff059d1ce67ad938520f108be13b8273045e016c39c8273045e0bec2929669045e2aca39cc2a904e6) (q (ReplayFast.packedGroup 6 0x5a4087816901121f3c40e80cb019202f417d40cb82d202243e794410aaa154440e82a50196020406480bd03ba043414e915511c614fc3ab91bd19f1238e044881d019202f40ee816502a21e2a3e7c16907421f3c93b808503e2020406480bd03ba043413582f502ca054430787e1156e10dcb1347cf819202f417d80c903ba05940a880bd02d20224955878b80b62b2a2f2c5e51eed1b5e5ac8c688d9b5374ac486df235105a636681dd019205a40a6814b00261b5a366c1dd01921006b41816881cb039420040c98d9a043c3668085010203240ee88208d9b032406396c88c6f15dc2b985711ecd15665d885031aa1128e68b91351a991186718917b1c410cd66139002865b2aec4cd94fe85830b042b641899f864ff20bcc5d10b9a384a064c1dd01924b144e140e7aa6e21da064c32b054a057404480c909e6122c065801301ce165c8cd881d068e275c28e87850c6e0a946328115209d039e04480c902ba02f4073834305f20624358810d021e07740bc4189817a0be41a1815d03ba110c222810d02f309f414e80eb838a4b647f840e785420224064848b017a07747e980e70a764faa073c0bd054a022406580c909163f4c0098085010205740ee80fb0692043c0868a9104a603aca2086b10aa615547da80e681d702f415284430a3a1e140ee827d053a59b4565957d2b71039ea2695b925a62902065c58908c10326042815d017a077424b80c90686004c075848101ce1d2c0bc80cb05f105e6843944681d702f424b80eb05f202f424b81dd0196043409340cb811220740658013010a0774073874b038a029413b844e81930a8400980bd092e0574195834902f20cd40644179811202140ee848101ce1d2c4398fdd0312444459890e314d1032605e8497002603248cd808901d656e4b9f817906590cd60ee853b1e7a466c05e8497011203ac1968acb01d602241528fef0ab2128c0648ac8865b3cf48cd82a5159631947f681159802128a075c1f722da03260ee848523ee1d2a05ec593092204540b3832d017a03244a140bd854a164c08a81670112118419692ab03ba05940a780850922123c009860f017a03ac36282a10d9a0cd47fc40eb82ce02140ee81650026183c55592ab029e05440a58089054a5074b1780eb16be0cbc5658f271ff22b2425145e59ec208cc7cc40eb83ba05940a5814f2c5e059ca0e92ab02a206fc0448085243203ac3668c650bca2b2c7858fec8d9b05442ac86cf1556183a2f2cf251f8240747bb90ee88c3179454d411589222a8c08a86cd022a2a8c2c98461288115ae9f08f3084a706248344179932625ac25d8efa822b1244b9f856b00260a94551834705d6094c248848f0b261e1408a944102ba18dc0bc86cf209905e624781788c6f46a41f88a71152d05e60ee91f702f21d2a08ac013154607749628637022915ae12985930d925734551849103ba15ac95594ed288249b22b5d51b054a164c90c85e10d9215aca3b952f0d4e077415083491e82053c075816303821e2c5658c650d9e3fb42518e4d0b9e173470e8b5726422f7a367c96b1cb24f5c25f8e4b2a56390a129c49123da094a366c1a10192500a31bc1dd2806012405e892884a726cc3e781dd0a761b145518491091e0a942f4951b04a60a841a48fd3029e058c04080850ab22b2c2518bd91fd9128e6328d4b0b9a2fda129c2a5154626cc3e781dd0a761aec3628491091e164c15083491fa6053c0b19441010202142ac8c651a96301c5ec855906920cac12986371ace4f9a129cc65159615640a7871b0d4e0774065810d038a113c7ee818501960a946a5841f00e6043414e81c5089e05b41fb82531bca39247288da519d6538c3ba87050c9220ec419889910b2128a129d61504a61b4425f86f517b6238c6d842539ba62a945508e4317e6367c67194e30e0a461c1298649106e20cc44c89c10fee1b343678b370499352e7098e47097e396a603d6fb17ef173c70a4a718dbe5624032840514e126ce0ee853b1546124424785930e16439c27481bf038246943c594410ac2100cac483f10ab11f3e0ee853b0d8a2a8c248848f13660e8c150859303ba0a943e7815d24ee020479e8fd317ee2b2c1958ac91fda3194600ce4d0b9a173c89a8db497ef0d240fb8bd9862a0c6408692e696b3319c27c8b7495932d6426084bd15912f5e27c8c8e96b32d5ca8284f92c352d5e70784bb1c892b265eb84f91c0526ce2c981dd28824b148d289b29337266c27e8d449547022454ed2c503ba270e0b1814b029a004c36b811493672a444d947cfa58a07748d28a9106911e4629989c30a06410235ccde31bca173462c45a7992a31d430a8c98881b070c09780f0877b13fc2828c8c82a7054c20682a30692487c04a8013053e2cc44b693a5077a47e435c808707ce169c3e78e1126991ae61fa91a50bbe19fc33c8a6a8b4f021c0af908700510f2652786b882a70a7c20682a30692126424e80950796004c1e485dd0bbe19fc33c8e73153a15b42f68aa30106021c527815f24ba0f9c0a995b90eb61e44564827d115a2d5c08b85a696af1d6c009826d2a0610fc5644aa389320d241e4867f0cf239cc2ef829f07960fb4ac681532a1648d4135800f00224b8456443c9853e053c7d783f507d60f2404180872b1a0ca481891108f232a8c3c897c6953b45b454e91109593) (ReplayFast.packedGroup 6 0x47141164c858eae0c6422b43f987f249ac8ac917a8abf02ac2af4c07a1165624b4d4c01a6ea537a258ca8f0961001600290f084cf007c007826714fd0b5616a947a85c70b8c4e8494780aa251a5fbc08107ce4e7a0ffc1ff141528f6031952087af15dc121911307ae28f25fac577147a566a5f9c577048651a2045c08101152f6631a806c8a9f0f6c2a74b6184560d0cba2444388861ac25acc43b21d522c62b885d5116244125abc6ff257d11c6bd589ba838f1c2497940c7838e11c404a80c71d11071e0098b0d0b263a2406980cd092243ac8e781d5038e45ca557c26d26cd108614f8268850734bc5578d3083b33a2413c828308423a24586858700262d8c51895e50bc647ac34885ad0b5e033400980bf2b9e0764762849483b3031c0de81d913e309b44f84b4d85223a52557d543163d2a96135909a8d231cdc3988695294911c62238e8888433cf429691cf22e50a0eb808421053e18cc2968adf1d12540414144218a5a19543198779228e004c3a28743034e161c33784410b5e216c2384283a6b2004c3bc86330e8620ac3a28587154a004c3bc86330e8620ac95b914726b64b8c3a285870cde16bc32985db222e0a0c9d1882914c233fc74890431be10a0e3198b4d0036293c15186330ef20a942108349155e07540a791e301f20714141869088431084557c52d0bb5108629686810ef2451c15182a500261d149ad87430b0e445c46e882b0ca6059c4cd83af201a523ca7a841b065e10847919001155e507a340c7790d0102e601b80b92af52cde1a281df29b10b6e7c48f0505b63dba2f2cf771e161792598c6470c923382564ce6d0de61bbc7b24137826e5362561c5550aa2547255dc0811483010c9cf493b948224ea0a9c2a502a52ac612d953c954b43aca2081a0954718545394aa187f249aa54ec3f7258d2a56345811d15292a6e3b386152e5924ee1da9727127611ba538d247049529a675c883b0f7a21aca68810494830ed43ac875f2b4927d64fa87732b6927d664a876d192d18c63ab863093a710c477942598be209624e1c03924464d024e0d0d5257526ce36282128e531dac39445db8eb241ba1dec5db16fe3264642847d0779176e2ed850509f2322c23e8c928bb72dec5c2847d13ed14f6284847d0bb614f43ad95b29337004400c808a81f3017c07c49678382103247ec8fd12cd0e7e1df9006845b0c74116404d873e0132297c52f0e89264e23e87fe924716241d248e3a1660b947ab48c5888e01b2410c58f00d91a6e6d98bdd1c1a5e5c70d45b7a68a53943b0440f881e38ea257c4af0b6e1a6c372474d82960592370c74d0de90c8619086e123f51b1e0e096392e81187e2be929d2ba516462d983c68ab35aac79f44b99eea2e0a200c241047e3a4a051c0a30ec2181456143cf93a62dd45ef85cd17b903162f880c4878b3a348b743c3a96a43ca1acc1f300de00a213dc74523e65aa20eec01304f502261498bf4810b1a64349408181122a7404081dd010a031c41042c185ba418205dd04f204e3cc2044c089021e02ea130d0bb04c242042bc907e84c315c42b99082822b0d6425c4113a1ca0b02062c5790c3e43f487c40bb811202ec00980c503ba24a2086d69b285620a205ec0bd078a156205ecd3516c234ba053d52d0a4902260898089038604348df4089822607744fa811305420f3c0428013017a077415280a702ca052c0a8860f0b221afc36386c501120454167827705e10456130963d29b62314851408980260f3c042811303ba0a8405381650c1e02f40a581510b221afc47182a5011217a40df826b022a5b1484583c3253230e47ed83d9204904561e780850026044c0ee82a1014e05940a5860f017a05442c886bf11c609ac3f082a5011217a436296f5022a4aac9208ffa822b05940a8899309e604544918400822b05440df81149327428c22984110801238e13e82f104c20b3a2c8c56705ea47249a940a78226077454083cf022607740b2814b014e022405e832f054a16444718abd2c5e593a053c11303ba02f41e78089014e507419792770aaa49742a8944f2b82059424c814b091204248db94351d8e37c2053c27d079e02240428013022602f40ee82a502ca052c3078261014e0b1cb3f91430bd20cbc9208f2711c5248e208853091c717a49699016822b045494c874b8026183a08ac5e90786422cb628114880317a4a6e908b2d8a5bd46f741158bd2045480b43cf82260774200417998d205e470a40e59b6237f46668bdb1c16039470b425385c651e2089d6c902ba044c0ee8ab082275b2405e83cf2a4612640f88089054a094c08988e3255617a403682a50e95238eb6483cf03e202f4a91849904a6044c24e82a500da238c22690da91c70a9405e80890bd2548c4f58089017a0a9413b874ba286490482743cfad920224042808102ba02f40ee82a500da004c13e810d053a0f3c955853b25025cfc3ac85e90a120714a6080a304a6446c854889d22861d2c2a985632b1249047ce86c921160b4449143cfad9204340ae81dd038a0a9405e806d053a0a84b64810d04fa004c04481dd0146094c854874b2c4a51942a9924f079e049c23691430d9a422c6f747cf89be425208ac11518c905a677e8bd51af637ca065cf691ced03260648ee51e0210b477f40c9819241fc21790b8819310cc218907c817b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc49284f30102010c03982e903f207c4195815301060aa426682810f8e091c35c86a5111e222c3fb887d0f6659ecaea8d948f67377462b94271bbd1ae66f386b918b2376cb3d824d0ffa221a352c90d0a69091e14087c71d1a20dc41d88350fee224c42c88a5048e1a946d395d51cad1a963b58da1120e1c9c6478e550dd60932123c2470d4a2be4b3d8b008d4b09342e6913516cd091e3ba922d0d4a091c126820f0b9a52644e48e3c8d4b4eac64c42818f660a045698b81170a2df45bf81cf24850a063d987c5180a2b8c60186a505011f163d9877506de20ec352889317fe48b457247b3979a2b645e78bcb17a60eb492146a5906e20ec3fb8859049a2efc2e695d517f10d360e5949a84af0bbc24e80e384ea001c0af900d0086346479e815d010209dc17482ef05a2038c12b9053209e1bac2b9834d1f8e3b4481b81971c150d3637583d310462f7a12bd7430086022c68c8f3d083e10dc28e848b0a2228042598c651e2e414412b8fe920c240f47c488c320ad095e8258fcb0af2266c1d78257069a442445788b510de228ca9c944920710d362e1904e84af17bc2bc834d0696063c90640e38736001e1058043000e0e9413a80e302be2ff2071c20b0086001c1d28d1905d20bbc0f880e3010602940148257038204ac35293bc84af010c0f8820b000e0e9417780e305d2020c13b80a500520574097848b090a1d14b9f82238ffe4132052c0a1014a25fa071c34704d6010c00380811a320d0c07197c71fbd038e13582e90086001c13a8d191e7a09dc17782230cca0a7c5b0904f1f1a038c8b58a011f4e414c7e590510ae61a2c6d2422381023cf4039832b209e038c5ad95631b8638d49618e2281c74144769842b207d001e13a826b1da609dc111800705d20bbc1688257023a038c816906d13a1038e17782e904ee001c1118257023a0b440718fa1072310c44e840e3823a09dc8368579010200d4168834702721f043e288a9116655d4071910484af00d47e28fd11f3602bc4728e5d11d617c406294931082212c0c88fcd0e36199445487b31e3a55d4a37827f01f638fa111c2e904ee0bbc1688fe903de047476e902f20c63ec401a88e5011e0dfc420884b0f0e1f2c0004007810209dc13a834300860bbc1a38007053e054c8a18073273e0f341114007868e09dc1058275228609ac1a1804305d20bbc1688fdf0552001c9cf899b2e8617a48458a7f1bde1d6477a400784fe450c1e5948b1e2a3e9478283e704c20e4401a8807072e479c4208007023a22a412b8f9a900f3de4815902f1f8a3e8481185a1100d3c161e583eb2bca29fc08b8eff907e40925adcb5b23662bca77ec0811df70f2c9cf908a87233b3c76c8edd1d820e4490594489def04749104ef582be14fa5dfcb71235a2efa68cc06507ca022a18dc31b1a313bce2b5850e9ce300ec0178e709dcb56b440548f7a2c2206c47b428b8c920a2a525c76d14953b8e37188dc8dc31d243704ec78aba575c1184743808a2f6a2fbc56d0cde17dc3a14ec5862a4612758c0a101e2106274ac48b20a93a4e08e868b29e53a461749110925f0544b06892e945b1fac01d82e52e0500860108a2c9af7004c6bd4a298af628a259bc347166d17f60f985fc969718f45a54c858ebe3212719c14b2afd06be03381ae96c3018c5b04abb87ce2aea410c62f10410eb60e980811c650e261d683889473074451c45f5825617d255ec2d115793a3685e94288c9b57a43264e77a9ee5302488c5b912212ade2bd900e94d7004c5354a2d802e2ada497c081125d198e15186628e4b439451641f583ea47920c3c1830a2a004c20181871cee07540098725038939de0de930101e1282628c8a088a47148c96a4e6d8366499248ac0731229040605581009ccf1d9436987529ccb3cb40048f329ca34a2c6114e4b8836411420a4df5956637ca5a5cd27169618cc9208e471b520cac3198df70eea01b40638bd52bde20e445d860b0cd92d2e7238da90c6637dc3ba8b4b17aa072c1b988391176182c920866c9697391c6d492b71bea02045a5913109e609e44a14e4785460a845a5860b1bee392c72882791c8d39464008df50ee607448bf88911176505c14d8cc89c9737dc150860b00da111c14d8cc90c9245c46fb8b4b1bea07449298e4789e6069c4118bd49c8b041c8d38940913b22743ba876b1c6d22766e087671b890efe44e865d08d20efc2d785bb1d62390eb708c64913b197423681bd113a438c8d88e3fa2e20aa271cc03513870e5442587cb1386001c09a48ab848a1bcc4554d658c6a1ac25f0c1d515012f6e031808a844731845a58cc91b52088c6b246758cea141c2808bda8ceb2f8470b45e18b0a19d42f093770ce5196ea29806700d606720e3c65b038d38be8f58b630645388671d91fa9c13382425a4e15879651aa707c0810551349e040809485671c0415992869a3b349c6858d2112b23472705c003240a50924d3c013213108be0ea801326324f4413991a482fb075400981a3034e469404c817d008208ba0c0c18124ae0104908446788ce0faa27dc9a7193213ec63a49a789ea269a701cce1184537ce17a9616826f4d1409b4da58be2443c8824d9f8ab6154499192189af72a7c8dc446588ca5c226b3c2310aba480267cd0a704ee3d4a671d25d02cd338629284c1254630b2116c75b0eae) (ReplayFast.packedGroup 6 0x179c348844f0b5a445c97a490da6b616f42fb490799ce115a1aac17306a923b632a89ae91d70efca2797c6916f3adc2188f94916b025413e48af8ef21c2cab84889a76e11f4b6d488780ca548241fc83f205121be28281cd2766457cbd34815855a3afa403c69323e5200e0e7864701be29a44dd47fda6da4bec60647c5a21630e22dcd1250b711f0eb618c6f18c2140463445b984f20754908931904ee19f433b8633054a02542dc87c32afa354cadc8e028f8709e490882a5012a0a7c31a8625218a294cbac818314c218cc13b867d0cee004c77788171c5a1b7c64445b983aa18cc31a82792632484413b867d0cee19ec152809500260a8c3e18eef102e38b42dc96e08f8755f46a995b91a3a14942e8904e8f6709e40d3418983123f0c62747a58eb62eba3c7c68f2cb11e1e67f8f3928d640b239ac2ab0d4e0be20bbc57702ed1cbe0e481cb0e53020459d471d83aa1a2235cc14f220517d640194248b8f18b46df45838d4e460a0f9c58d03e61a64b3a856d0e5e1cd48e24573808a34622a7d2f9296d13160099132895734346988d2925862c7a0ebc56f0816075a22cc42f032e38e217cc2f9000e0bd2205c00724ed0f7632a93c729650f0e33480db25b5066627f86fd02ea072c41d88350faa21644528199254e134439491b5023e13121d4c4fd07510ec60248391810203521b7d19b04f90bbe04086550cc20aa2174cee106b90a06009826d01a21332124c08113e1091e2be8a20843308d40f8c583007e080c3f5884911c906b639887372389055e2d8815682771dd4af741398db644a203dc0072335015e5478eba808f162c00381f1008d013e1518f40808f486cbc58b630d210096642869912c24614a7a87370e621d843c79788800f0bbc82982d10492001c012804705024092023c02506de09dc17482ef205a0f6c78a402586de092413b82d1004a011c0d6905e808f00941b78249023a0bbc168857911da1f24468956328490096012836f049209dc16890510af2165c02583a507c600bc08e88ed07ba3a4a003c277000e09d476d40078276162c003819106de00bc124811d03de00941688ed3008e01ec1d283e3009e40cc07d81390702015c06a87c1011a1e1a03dc36f049240941ed8a02809f162c017811d00960e941f183cb0272091c3e188150f4a29e403d82fd009e5cc47a8413b86de09241688275035a3b62003c0250762001c40e9024800f15e4124836f005e0b4454a8007072217c41e183f3076215e4390902507960924345836f005e04740f782ef05a2489c09d82fd0f821f244689425187e08643ef838528923a54aad4219805e047409d87c911a21a2c91394491f0a015410c9462878715e4124836f005e047401282d10b160f0c02583a507c62a5409d83dd8e421f04437904d2066122ca9c904a878745f41d8c57906de0b442a7439186de0b441c8857906de00bc124811d004a0b4454a813b0e421f043e4886f11a20ec40258597074a51241e182711f563eb424583e31f5254e47d143c38b2e012c1d28ed71db2122c1f18ed52a723b421d8cecf04e23e821c8c5790a9d0a0608e839084af10ac884424985d23f2a123c02f0f921e9ca3e421fac921a0210ac02f1d250096012839b048d0096177905305de09241b7828104ae15cc10a802505d20b4413a83b10e42087c82643b1805e15cc54a8fca84930924812436f800e3a1a140c00704ee3a2c0178257042a09dc17482d11fa2047409d87c911a2512212bc025209d09261248215083e43e442587cb11120b44012827705de42ec00382e90a9e39ea124c02504ee0bbc85d838f042a001c17482d11fd2533477b4215842a091e81282ef05d2001c012904f1d0e0f747e58a0320a50856012904f0b2e09dc10a9051004a09dc17782d10ae209d4227821f8916412c76990532ac6116210acb59086e208a0d6c11d28b902d682c81971db10096012858b0b5e02d42f34113823e0f0a05ac2ef016a00942d780e58b16178a012c275004902d61cd8152804b044c1cd821505d2095c089826b06c20ec414f82a30cfe1994123804b0b1609dc17782d103e20cac49295eb256a414c012904d0a2210dc24597c71402171c05a821f01ca44d45e18a251b0e4cac6db40e59c2e36c46cd80e51bfa3814666876b27ea1bfc2558fb2816b06b40e880e4804b4ad4279896b092e113c05a840b09c61024ab88024843f4ad4332841f05a20cac8268511086e28041248281043e1c74828421f8ed60db441a88a5262244047d2861b116e1f240018d99043d0a0689a8e1684930d0c5de421fa19a1dac2bc8fa52942186c01a80ad115e087c7e5421585d2095c135836107620a7c15182a50cca091c2df841f04ee0bbc0fc832b05022cd448d8af11672247458289252bd64ad45aa8adb169e1dac37f89c106de1f1c282887f21861a2c41b88330af21fdc4138249262a08546d243b182260e6c2f442818736044a12bc0072349091e00383d4822707c41778277000e162c08983ed292e19441f685e70b5a525c9d192c52326114c226846f09ba139c00f81088227001c1a380810b1647acb6092c501c70ec41544007868e095c003851101c60bbc24c900d02be0574040820b00860ba40f8826b048e022c9cf83af133648340c785f523b6044a123c26b01c60bbc24c847304ae001c288851d201a)) (q (ReplayFast.packedGroup 6 0x233c8254c858a6e164c2c483a1190a02e43a29051209e4134769905308661c846fd8e370b9e31ea642c045054a5d4a29bc045074a321420184370172004c79e857301162a3403080630eb2176c3ca95f10a6e359caf586ce9acf3e446324c85808a2f6a05cc0451a4e485405c8bdb8d0a022a05cc01b1a4e1ac420f8443242a111c0228277209e40fc798857701722f6cb7040b99da6208c05c4c738922208a326ce3b0c992a7e5f3904f1e6240cc7fa8a0705be00ecad5435f8bb6243204fc08302be05740408013153e0afc1af897f0052027c45a4c1d8106057c115829112fe2f146b345d78bae413a5f6c23b18d91e4e040974286cb077c3c0880106ca30743c9816703be02045f64c1d83be2fbe565808102ce2fb642192569597010c0b3479382ce3b7c42185e9008a21cc632908b255e404a1b2c1df10022a0463287931596059c1b281df0102210c5ea805b0086495a3c9c7810bd2077c040874d02ce210c68e92570086404c9ea879328320a3416781df06fa1d54421836686cb077c1be875723f61e042f48b5f0102059c421925706ca010c7289013238e48646fa4beb82ce004c4338041056d2fa6765901897cf3fd4379904e97cb01bca6b4be3958647aa5eac1df1a3a3b7c96e4bc58106021c54f4bb7817643425d1cea107be42aa5c7c66d234e3c3a133c01f04ce0b3256ec3ad0f8e2f3256dcc1d051a54f2500c5cb209d26be01e803b1cdd225644a9095082e5bb4a3681c4922707849fd453d8a1214f2469c151267113a627490c9036113ee27d8c73190a324a466c2c726760b2a085c10b012e559209bc2d1026e016a363c3790f0913ae07494650d8e13aa465c2d112251fa63bd873b0a6d012e025896e840b020410283e9009216241cd82f902ce4b141a3834304da09e456d87e9036252542ee86790cfe53c4bce48a3919a234c45487ed040e3d3c4658f108fd31624a5195e513e115169e3929a840b08147b58589104a26ba102ca27088e1d1400d827515ba414c2c490eb05a241348288f311d0e1c84018820518de1fa44518a010a8a130464c4b77a0a21c848264add84ea3cf484e85890ca5280695a85e8935f5d84234496f800e48d24aac1d11c89254e2269143066521d614996dc906b16ec03788748feb034cab747cb8b1220a2311c81d05f515e639887370ec111de284938c866711dc1998be517da12f46cc447786662f945f68beb097e12f45ea8be9265a2fbc8b88bc52e7e13cc28487cb0dfa2f9a199cbed06662f5423b8bed0c4615e45e243338666188e0a8862303be058a3e5c7f517d21f2c89a47f581022b740e7836b06662f94368876d03c21f2cb468833106a226445286410c92191c5c78be301ee11b4b9f91b5174614244858a0088ef13045f44333978a020456e847700e60ccc5bb8bb72dc62f8c4b7833f17d911de5f68bc508ee1f2e19f8b7688ef1dc40408add039e0dd441d886b08ee0e9c1da87cb17c6553c5f544778ee2020456e81cf06ea20e445d883b112620dc46d857917d205449d1893508ee2fac91684f30ffe1fd44a8c5bf07e51fd6365866d0dea182c4d7433381022b740098073010e2ddc199896f17c64bf41da875f02aa554a311c2a302a2188c68e88f48c472fac5f68b7700e65ecc5db829b066e2e3c47b82110fea5e1223bd3ff17d205440b38163234a0cac0ef8bc5226a2f1419584770ebe1f2c9d14477a7fe47e40a8895309e64ce43ff862308ee1b14a8c8ee306911f2e5f6877101022b740e78375107621ac1d383b517c64bbc14f8b8e88ef1de40a9839d08ed15e69ff8a8317d61dc40408add12a2255419589bb106e20e446d88bb1b4a24ec5ea968f0b961d4432286430cda1bd42bc932d17de1abc35487dd0f96000a6d2c08115ba0cac0f0815117c625bc6cdc07302c525be06f896f17d936669ff8be88937210c24d82f4908706e44214d958026401c2d7886086cb1d541b244df81ea137426f90909a3b077c0a795329a3301cc4db43579116224441390d327420d5a673c909259132162808c8c896b004c328909282b3056425a81c32eb123ce47986c8981b37c471284bb098238a2493c7610e1e4b223d2c92705f10da600987a506d12abe0b3867b0d8a0a944fc899b05ea18c4778910b23fd1cb68e2915483ef14b40d38aaf10b61a640fb872d059a0b24008801917f11cb634c82eb0e59301613c8e8897fb004c328465f84fe009c32f472d83aa4d6c8e7885b27324744b06920100821cb4031832694fb29f41184bf9829e1c725dfc713151d2ef62b58c22826f04dcadc4baf8b0e1a542b6488983be4fea29ec53d0eae1d544444a5787b2295a5bec10f1c55214e01c857b29610ece42983b28f570a6c90744d190ca21f422f874f09a1152677285a48127192406e860d0c225544481922d005a222c8b0882723120a2c2a4943100aa50543d58093016d098e04a826304f922de45b8f8a96cf219c5b0c0cd09892d5604382b6969f004c1958867019a02fc15b49b9801a005c4dc4b35937657d4aa74adb83aa004c8f18928952b42c47ab857d14f300eca634a69839e599a530c8010551289698c817f045d2886020819b24ad2806a60953c833f46940ea89a7033d1a1e0e486868a432f142908dbe93a301040b349af8d4e47a248ec76727bd246ea8d863d0b1217a400986792e72) (q (ReplayFast.packedGroup 6 0x14cc0bd89f501262e0c0e6913124ca49e427984b918f203ec64d92ff05524a5c640417b81262e0c29989ab054a1de457f8633054631743bb8663189a05cc9328c790a52347c93c8659107612e43de870b02f649d43b08c81177e4f9463280ab24fd198e1518c5d0eee18cc1528aff01262e0c38690a10a2614a4648903518f113565e2919c82f7145c4764093832226b40bd8c9f0ed2135464d866305420a6c57f8c1903a219242ec8c791412324427b80931d51198e62e817b193e40344ac8c7889ab0a9457f81d102f6327c26a8c790d0a224486982a318ba198c4d5829f1832245444244d58cc6034c295894282f713540ea817b1922060c28d81a282f740349dd8c4d02f61c14299829f053631740e989f518f21cb4bc993c52702320226ac08103aa135462e970118f21cb498244d598322bfc0e889ad13520a8c3be8c9b2e025e3c63c8c9109aa4d743dd8c4c8e5b140c27a872d1705198e195866318f20a8c62e913509ea1cb64848c908d0b1da4b38466381a60cac1518c5d217a20ec44982a515fe0744acf8e890306327c9f48c908cbb4ad464b4659a60a325a328cc9f170619643288c6d0102326c62e8aff25764b7c97d883b190231e442c8d3319224aa49c082a88ca3196464f8b830cba196464d8c9f18ba2e0c0e592ab0ca231e232ecc9b18ba072c3b58aff25764bec41d8c7910b202543318c912f2e02ac32e46638a1634cc97f8c808cbb2a74954465998ba325c32bd25926091946283861524de4b5a311c29b183111d641388a504fa4fbc8d58007055651fa1c4c475071117ee9ad848d0c61175e6028b0c8b7b1a9c36586f48b2f31d463d84fb0a0a4324199458f8f8a43a22a5cd1f0d01147ea218166874b0d240f0922485d326845ae41a5834a0a9404a82e884c7069c13142e98b1e43ac0d280130c4a16e4199882309164ffc7898c0c834b09dc2c7860b01020254a2083a5001a147c2a58673034a165c15490e30bae08c42de89b706860ba22ebc79d0b7b2bcc63b8c51134a31c22cbc51f0ce6020404a854b0b1e0e94006944104ee0a6c723917122aa1e7463a84c118f1147e2c78081012a0e94006944104f209dc30580c70bd20ccc28f829b22e21df441184f30e661cb43ce924115e631dc9288c748a3f031c1998081012a17a42c7944104f209dc137860b0552147c2fe835d0c46016c92090e9184a3464741451fa932208c3ce84f30a3e31dc6288c75137e31c22a2c01f013629fa29bc6151239149e00484eb821e1e3c7fa810f2cb20ebc27582df079641ca275c10f2cb20ebc04a8e2b0845125e3dd922c890f09f445a91f488ff17ec236d4c104f910a6473944508510c8e2a8855b044e0c8a235d63f11a910ee2ee908e886f096c13e440da70e14d489a888b1a26346c5cf887d2cf50e7639f8f1c86bf19e45d740f181e200a492d846c81db073c07642c58b1655c42f1426390460cca09ed3b904b651d2091c6570caa56fa085d2e9260503b63b5976d24bd02e62959440813f05cc9d4401bab1a16d4237400981da123c0048573013e020405c83f1129a164c02283a500f6006cbbb8e42817303b4248810b034e02e41cd905118e63b4c82684330665042e08780ed0922123c2c98009013e006c05c8045002609b42b9868f02160e6c21d80d3129a266c045815f00be4834091813d0eba13a40c791a30ca2197c154413d84da164c4f88faf1c2216f42748cbb2346063a091c01306f20d1c331835f0d91042e00480ed0922500c0be878e81db0204004857300f6027c00d80ed129a413c985956320660f4c2eb40ed801201ec1e5809f0036004c79890532616558c29385d71f960c5460e40098ae6027c00d80092066413c1e98a9e801315cc0048793013e006c82790331fea2f9c7bf83d317d9002604f801b17ce027c00d80b9008a0e6c2cb82751fea3b4c1358fa72066413c828820d05a21314076882318e6122c82983f1001103b61998bf11706000c215823b0f8204f4ad3409f813e01ec009804501da0f941ce843707360fa405c820d1dbe004c23792450cb2197435f82f92bb24144827903320a60026004904a813f03b41f2839b07d20f2c02280130106027c235846f0cb23ed44bf8a9e813f03b41f2839d073602040228013038203c404f840d0916121c242810b08fe50ea04fc0ed07360f949e380830382070c022801301e23b7c29b83e92dc2011400980f1025a02e407683e907ca3b7c24b8117038606f40e0808107360e7421b81232a2204b4009804507ca0e7421b93c70736020445a8545013e098c16286852876392c24884ea824754ec34282d102463cdc79c8e651e751a169858c288a6f4b0407a822b0ab60c54ab04497817203b41f4913922e20f949e38e0e88ff530445a4437aebe1e7c240955281db004c21b853701da11fc1d085890b2e1d643af80451e42022c087868f0f1e339c342447f808a2d6451187950d0a125c243847f01e255a2076c4370a6e004c46794410aa615cc23480ed227a242471548cf808a111421d868508da11a46a4849709023b7ca27807b077d14de21b859316b21a14a904437808a004c29b8597086e15cc1068a8d0d7e1e5221bc53700f63cf4559881d0b2e02e402280131be6233c21b8bda919f113c24b8405080604b4aec916d01e25daa29bc5370b26321424590531e62) (ReplayFast.packedGroup 6 0x153c92244418a520254bc8438da6d23c3a18fc53525d64992122c6a70c624bf211ec245047a0c4a0dccf592d6a41da098c1c9016614da063c33f0b9a26f41ba8751293900be0178637005e04c420f84f31212031c6028adf0e8a4d6c00981b9010207dc18f93e706920754744935f225e0e3411284410ef20aa218fc4f3180a1d140fb8e8904ea0b4a0dcc02f02624adcb578c2c826300bc951802f083e242427d402f805e103c18f40e9812a1d12017d32d01d211a462c81b909e6309c0408afb01661c2c4d1899f0a42428456f935b192a30b4a7c9303282611c406c80db005e3224098838a8a43024c04a863318d217a45008c9488d306e4074932d09e6309c0408afb01661c2c049877d05461fc413c8c9526e63b6404a85cb02f106e6074932d16fd03a627985331fd6140c0748b75037211f4aab40e981d2024a0dccd27012612f45bd935b235103a62078081083e004c27984c119122becae68469184e307c5bf847d25264c0c4698c99016603a43ab875b0ebe1b7c0dc81c1189252444978c3b11aa1fc44d994f9185a0d2440a4469881e32240a8808109822bec20f83cb09e645cc0ea879f00e6059427d832b08d2040c8698839022a1cb405c446981563a22207c4f32e7d0fe695d95a125510f8e2889770855f169490b8288845f1da473693be82ff0974b0688b4824746a41f883e31f5d02e69518c59254608bc14f8cc30172034c6df80cd015602045a181231b6201e408187b510ca24240bf8dda834707643404123817207540408013019a0abc041885d034613cc11780bf0c1e1c740148123022e0a7cae48073254609d4136827901a637940558b430322040c3db88a507f2384434093cb1bce363c37f904f0b9246d453c8f3087f31ed443e87b90fee01cc14f8cc30b7e19fc2ef85dd07ce29ac2348b4f1b1e0fdc493824b270608446ed840f1ab90abe4d380b8845f4a8c0408b430172034c06680bf1b7e37946f182a904da004c30781d5045e0a4441a81c5278e060c6e583f91bb508be04092a31686378c6f294991b960fe44848dda82ff4d2c6e58655281a3a1a05cd31902fe2fac98c91a5254623bc68a83431aba001c19581a70a5a297c0ea8de52c56379caf581910a4231649088d8f2632060c6ed870502fe08bc6d885d108fe0abc17c8a8b0aaa02e407042af8da613cc35384910dea235c46c881b114a0abc391861714f23ab2477d2a303aa48440d3852d2632060c6ed8d8f02fe13cc433822f065636c462c8de705a21c146f28d3f2c5646d42e888ef11e2236c42c86f5097e57543658dd308e646a2080c0d70202294a476c507271e568a467cb63143d23365bb9052910b09ac17d47c5ae72194ca4796c48f8340ac7bc89471d091eee50b82f88f67004c4dc479f8306234a157c2af028255b2396c1cf293518de31b811503aa478c13a822e8c6f04540be879f0c6e124481246378f3e04540ea91e3045e2d9c0cf80cd0026020c014811701a60d1c3968191261614943d99443152a18dc3758a791eb51ece1e28a791e7d1e7e08a81d523c608bc0668013033e020c014811707961cb43cf93852d323d623cfc1d5022a0f2c5b3819f02fa478c11780cd0026020c0148117071e05741a2819b068e064455e852d11e615bc4ab478f9a022cac658879b1aa904561b281d5054602041a383450bd2067c08a873325a6413a08ac99b119a0b1c08a8a15019a495a399d513283a15aa160c2c11f9d1cb60ea82a3010202543d986fb00da231422193608df7020404a83648d232acc049466383a607445a3465d8ac63be42ff4659880e11322b0c76d14b5043e087878e863706fc18d4021801e00822a2c00f0a890c8e2b083228caf30140fb46518b1647aa311cd271ac9071e31481c6822b070408a4123854a048a297cc0315ca2ffc916888b10fa2f049c18bfa84f714bc13d461f807a23ea03ac9631c5d001603a80048bdf0dac74644cd8ac2367a25cc5870d21125e1e58c0682ef08dc0bb4321829e0c82086c3cb021911d67268d4a88bb004c2664115837204521dcc973077105ee0408c2115d2308c6708c33184a073c3b58b6d06e6141c22e40fba4020be2049c0fb02f6306404985ee82f70a6c07d409388ea2e0c0bd8c9f0126325c07d81e50f064a348d88c7926da326a23bd26f250903ee07d8093192e11d4996865088eb024c9518c9681f703ec5c18093224a325a07dc17b193e03ec63c82a5032246bc62e8093192e5e5c23b8c9082f7024c9968c9681f71974049c0930a6603ec92c8c9f170605ec62684970972326c23a85ef85422bfa23ac6ff02e649cc91f9233245a02ac3058525223e222c446824f08e912e6151849798ba024c29980fb0cad05ee049853301f649640bd930518b905ee0bd8c19012614cc07d9259135a26a41508aff092e0a8c64d417b81f6024c14d829f0ca103ee29985ef18ba03ec049817b2ad612e4982417b8bde05ec70745ef81022bfc07d870d02f6326c0498b83135a26a414d8c190fb61eec63c922d09e6593207dc0fb1899114629486fa81f7024c5c181730a6605ec4fa8c9b0e3603ec62e82a115fe188c63c89d70c7a1d1c29486f70e16324425c890524e6416c1fb85ef0156187c228919b1559188e0bd8c9b01f631741508aff01262e0c3ed862281f7024c5c1817301f6020457f40fb86d6)))) (q (q (ReplayFast.packedGroup 6 0xdd66278c6f16ea40ec2d4435f8cfe0d7a193c25b293105ee33d86330b720a8c195817b27fe08ac86c417b82f6001c05d417b854619f419383490c4a004c31786dd0c6618d415193e72a5e09dc0bd432785460a7c1a48315247209dc2b5837f0a4905ee985879d02f508ae74383df209d019e0a5812e803708ac033801a863f38744ea8e1685ff563461f92af1f9243d207dce631c763be2057c0af01f60bfc8b88081254648e408787591dbe27c217fc041010216c495181e10b3e544207dc0af22e2020415480fb04ba03bc91c87590532194429040fb81f617a40578013010e0ba60f08f5e81f717a41f380af22e2020415493c7079608cc009944300e616fc1958ef52546021c041932d09361d8c5b180290832450c4a9872f05fe03ec563820f05d202bc8b88ef50eaa1d5c009944324364f9c09692ed142d0bfe6388af313923142174c2d122861cbc19580fb06ea20dc3fb9073049903ee6e18db91b824dbc59d40af846602bc07d944301020bfc13a863705d10bfe17f8553015e010407d944301020aa45fb93c722a6108a17fc0af0082020413682a905fe28f44cd95e314fd0bfe04082a9015e0204a2180fb04ea0ba405f804104da004c0418b6103aa21744bf8b4d052a108c5b188f885d338ac2758558856b02542f040af81f60204a2182332286239c14180af003e0d4c5b18419278e0ad415483790c6e5e241ce42b5a88603ec119914311ce0a0c057801f16c610649e38a310102266c0098b55056a3c742c3840e856b2d7c154428387ce17a2119c081012a17a2057c5e9288603ec15a9249116e03eca2180af01022d8c47391432a9a4ae41e5801305d20a0c119809328e60b7ca0386ef20f2419c3f1848d109a276c83842b5a88602bca9f80fb25720f2c4739143056a16c452793c708b20a445b1914b082a5e0c26584d712fe016c0898a7720e10ad607d944311ce450c0098b632a9a0ad4174c0871d6225fa15acb63288603ec45b808100260a0c11980930dde523c2c39782815f004c2c5840b1d56010c0408013010600a4a2180fb2286239c2c5840b1dbe28c492282e723920a0c92488b7056a0bfc16780ae856b510c07d91430086004c04180290b16102c92e8edf05a2239c92282e723920b3c0578b631c96132c26b81f9056a41c44e98cf8815f3b0c0578fe685070254b7a40fb81f60a0c8a585ad0b0e57948f58b630026053c193910b1d9a133490d81f709720ccc0878822850703ec8a585ad0bd2020c2c395e516c628c418f8bf70102004c14193c7248a50ec20795532aba0aa40e190112ac20de41a3912328650a0e07d85870102004c18f8bf716c6218435380730b7e0a0c2208e2705d219a419b876d0da61bd446f88bb22f6131423046699c620cec71144c59c3e12f4711444198ea31dc579833b18e10a0e1418b2c881f3b7c92242839ae235bc19d8d6c81f70a0c20785e914620c7c040801328860d1c15480fb01e659f417c40fb82be0d0c4bf8bc501f5103e14180811dbe103c15488850882162c2f495e50106287414c444185f60a0a207c28305f60a0c18f8013288609d4135826303be131491781651e3a1f82141c31f17ee020403985bf24ba0a0c22093c7261634bc6988b1f194a192420744419a5249749854283a4ba510c04085bf093a13cc9858282881f03744aa433b81be191c4aa431f810e17a2074c7710676584202ec40f192a024c18f84bd190e077c540840f192a024c2608c6b097a321c0a8831f01d232742208345068e30f4617805d0d5e312c3349321191d19a60c689350e2e2a24a6d92e5076a1882333c01d04d64f5218fc44101d2327418f8c5a87c70e6c1f14441970207548f1900d18ee11041958bea888318dc62d80e9193a103c4bc8c94863f103c9668c9481d3103c64a831f245e316c335831f0d8a1a3404080e8863f020434686911702103c4fa8c95185e199c334831f0882312c617808116be02541a287f10e8a30f4a19870b055a2f5c7e6431f81022bf464a81d118ee00bc059831e8cd3020434686911702103c4fa8afd192a14a42898c77206a323a333c40f192a316c334972918b6103c64a80810d1a1a445c08669217a20ec4498093012a4d6c25e8c872606199c64746918a5a05f2346c093081e32542608c6a8baf1b142eb440f881e1a349518b808d1b5ddc9968c9d22e21a443468c8e8d23020457e8c770166316cbcb8c9c8d1b020463b917118b62bf43468c4b2ad60aa2346c0b312b519a619d80928ccf072c27c94a88abf45842af828889374e8c3ab923888b3239c3e7914287bb56341ee437f92da28fa16bd1a918190b26190941883af05cc37f91ca806b0a6c01a8d1d283100d613582750542010c85a82d7081601ec4b7800703ae0d142aa90611df63e2476e902f1f6211642d08035086223941bf85f10f1241246b088410696199c334945f0592579c3468fe885af010c24d923520c2077c1be8757237a126c3aa826b008608342aa8eed1fd2466c91a826106ca0f2c16b811d0a4a479c396449b83be0df43aa826b0e9a1d5c8de849b1462418413581df0e9a0df43ab91bd0eaa126c51887230d211cb637990088e47406c11d8f968dbf15f4b58462785f60b2230bc367247607722e4c5af23e9153e00987ee8a6f14a4313935a8a4316c4154828d090d13ee283891e88d3) (q (ReplayFast.packedGroup 6 0x14c426e819d021e20a4123419da9120b5a0c0c1570b0e123402382eb01020754719819d0bce24240cf81810cfe48220cec1d5002628943d9912e82af1b14023406b8ede1bd48f78534808f0a8c01280810026161c1a480470d320c544b0865706322ff4027932d11ba445c21d84b9131e5f144cd904d213a1b5a023c58705460d240a78e9727fe17743328025002601b40ab867f06be19e441590a10ec2566429685290a260c74248848d008e0f9c0af8087021e01ac44a94890ad6180a035c967232d011e2f6871b079626bc3c386191bf20672012c01300da161ca8d800720a2534c008802b008e0d240a782690cca09ec0128e97079601ac8cc843b0e3617b430c902480d709a42c38007008e0d240a794d3002209ec0128e970bba004c035427baa36161c003919f04d2011c1a4827b1dc6365213dc0070b0e09a4a8d919f0ef2534c008806d121e54c2134c007283a4b140238587010247acb6080e2808f001ca0e92c52a362224151912d03be011cb608a3124363be456690a2848f1e1c0ce81a3a70a3cc20cece851e56091c7bc4157a8ee48640ab417789c610720abc01306bd04a60e781cb15c5044606f80d58c8e456c958406b8ac60d7a034d06b17663cfa00cc019033a1614492401980d601a400c406b8aaa04a42c481d901aa0b34888806a81ab162c094855500b61614b248631034616240ec8157053e0a7414685e904fa0f2c8fd9731065e514c20f8c4680d30a3414f827f1586162c2c2827d0b12154c2b7871b00d2249405795b91ce2035404e979881ab228c39c86b70d163c6c9c28fd480d70e1c06a40198aaa04a42c287450b16154c95e8017003209a4166827d00d6515c13d80810cb501ae2c286312376155409492bd00320b3403583250656162c2a9801704d209f4b2481a30e8a13cc034811102ee0aa4adc85230bbe253a0d1c5b103b20a6c56692bd2376131c00c806b06ee4df20cec19d05f105de0bb80170cb64d5a0cec1290b1656042aa81d901aa189cb5982cc81ab162c2c28011003e006495e94d5053a035413e412987de16148c185b10aaa067438681a304da46e41b181290bd243042c481d907920a741b780d11af60d6403183ec86df514c06a94bd13a1068e2f485890b16148414e83c8833b1c342ce4069809e0f2c2f4404f8796013c2d8829f2b1a4b043e58652809f19e40ce8167034619ec3a282a30ef210843b0870b222e068c0ce83cb292e5ce40278a27105216bc1b7976900d10dbe8d484c522160dba210c1a30cf618c21b7d18f05f1068e0ce83cb2e72004c1af85af07a90676027867b0ef209d41e59739054a004c1d78f3d0082221ca068f5d033a161c1af84b9157e22bc27384490346149a0ced52100be0a941d780130082183c33d8745033a2494b2c404f809e0f2c00986790cf61084b9c836f09721104473826288834e341e592690b5e5ce42c380131e7a207424796a3096232221b7c5870cf219ec00987792e722afc25c870d08a6113c48086c506dd108633d892507965ce433d90850ef2084c02782a5292e147c0b38441075e266c465841b27fe2abca448d2f02b31304292410d9e7a059a027c3cb0cf65ce424d804f210a0434491881d001e108413e410d809e19ec84286310ef21cfc10982a50796525c086815913360a8c8d4898f098a47fc17c41598cf60f2c00994970936013c3bc82130c62043484297390cca1c6c4148e4f0b5e15b49bd856f2a7e0564ac7846d2912150c45c82a30fda512c2624159905216bc1e5846102b1043615283cb0932122400c899b0219013e24d83cb0cf2004cb9c94970ef212e42c38baf157e22bc2d7870d1c961b1433c83cb2e72004c2c384cd12460044aac804e899b5224131449b8796126c48d867b1249131688893e6893719ec9c94461854a0fbc48084868883338c2c58653155d10e60f0892e881f41b489e8422877f45dc37a439d8a06252a1bfd79100da47021aec7690a021f4a119c3b508064a7a0d2c7490e9e19c20bbc2a9257a5ab434040f989b2436c78e92e4812b3cc47438f7f209e00c402a817680db03e4036809503c2020429c917109220d720bdc315069d03e69ff80959a4e025407c837f04660204036894d017603e4036808102f60d7446284911046069c04a894d046608ac5ba417b8102025407c806d129a0ddc14d831b02c5025604a80f9001201b204ac0f906fe08cc3ce817b073a03e41198081012a23140368491034a208c0d3802f17462dd21cec17b01f20dfc119879d00ba0204305806d034a0d74017829b26160d1c6168c090d662ba21bacad315f61414580417b81f20dfc119879d00ba0204195860b1a4e0e740bd8c6915e20dd463181d10c8e0a6c75c8c4e82f708cc07c837f02f629d21bfc07b00d905ee1d38d2701f208cc040860b0f3a01741ce837f02f50e761198d270f3a2f6421c80f90102438c1ba837f846608aa1bac05d0c1631a45788c0f0c7a19246378ea909ee0aa481d8a0918cd05ee6348af118c61dcca3040f984f218d4040809502f61ac407c955f04c503e60408095046605ec31a86b102be057433b867d053e16e413b82a30c4a18cc41080130656182c2988e73102e0dfc353848d152e03e426f8e4281f30ebc07c86cd038a422c2708375238a5b821bfc3af21b65e6492b81c5077e582a119c67b0465) (ReplayFast.packedGroup 6 0x1a9489f4247844e0aec23c422389225cfa0ffc4311fad06ee656821119f906ae67b8ca51a622c7c61288091a5d067614d83772b910606303899882ef18549284157836e203c14541398c2a1404928412f84ba29fa081c70b271103ee061865880d303741588a690abe20ca026c0251fe9011e01796c28053161c01486792bc900a60148025159609ac4218587041a0bb41b0816715763cf40398edf16ce09dc13a80810d4e16fc2378047010628748f88299009a02bc1548a610bc6113422981df16be0df48fc90ed07ee13cc3b18ff5010201a409780fb1c82397caa18b6881f703ec64c83371b0503ee07d8103066e2c02097c12f01264f2433888c7112604e407d93b315a504e66248d772bcd04be09783370a5e2cc46d190df29de1b64724412f825e36045dd8da3120a35f2097c103177235d48fe8b32820703ec25e8b2e81f7539caa18649097a337a034c08100ba01a46d080fb066e35fc25e8d7881f7395429789051cb501a673083371b09013601280291596161c10682ed02ce3b7c55d846f008e020c50e91f11e7a09dc13a80130cfe17741af804d2912239c32e848d07e1013601280291dbe059c55d846f008e177433f86950f024ffc56585870106287410682ed23e23cf45b3827704ea01341f8806900e312342294069866630e42468d58809b004c1af802500521e0433f8acb0b0e083417691f102ce3cf45b3827704ea1b9432e919311ba11344a9870f0a62163c6ac4047805200940b38abb1e7a09dc13a80810026161c2f483af2e72179c33f93ff10c2011cab840298102004c0128587005201340b38edf10863cf40208a3d01164e7c4cd83af24ae0adc4b48a8728a607840ef841f13e219fc34a973910c2161c2f39739002601a425c88af2a6101a601285870d920b440348f5d283e3224554900080d3004c01285870f8a3fd2026c0290b0e01342d785e6809b00940b380250052161c4b4806901020ebc79e80132e7217a443093ff009901a676f846e809b161c2f385ad232619ecb9c8047a8121064a448c0c806300c40ff4029804a059c04383e707d2020c76f83cb0b0e011c2ee9197143a0a8c33c80130cfe2ebc34a867b004a161c02691d504ca00a41368155089a291c30081ab21d23fd2026c2a30cf600940b380130b0e040c0ea804d2b524e8c1f881551cc61234456845311ce30e46ac8332809b0204012810303aa06ec33c80130cfe2ebc34a867b1086059c2c3807104fa01343ad86e501f6540c4568537035623ca026c5870bda19ec3328081004a23748de85ff245212d41689495083e0134b5a8069037101c60128edf0cf20a64009867f175e1a540b383211df201c2081c679002619fc5d78695004a210c76f858702ca21cc548814b1df20da4bce807191ba0bc4914404d9e7e41240dc4047804a059c1f48edf0102004c2c391eb015e28c45b195e508d2011c01281df02ca052c0b38083010e02040098f5f0b0e579405783e91a4e030c876844d1cee22d2023c2a913e2349c14c825d21ed00962c3806d0102009402391eb00e204e40ab82eb068e178caf2848d0b5e1244154804d0aca0a3c136825d025e020c0578103089904be8d2812e809b020404397ad13e201320abc0470b0e5794023921b00e2011c0098b63097104e602385e880e3011c03885e88207011c009858714622d8c51b8469010e3e3c4bf40718b0e011c2f185af2bca47ac01280810026040c057813912c2486c1a391a5258a0aa490989f10532013412e892900e204bc0f084850d8e482209cc0470b0e57948f5808100da055c3f882a91d7a011c518858723d6020400986c516c601b40ab87f11e825794154826702064cb434880af004a5f1420d813882af161c0238a3116c657942f185af02064cb434886c5015e47ac012870b0026392c09cd2c5209a0204036832b065a15ac59b89f1066a098c4988cfe8207161c02385e323f216bc040801300da0cac35385bf2e7e0e6c0ab8a3708a60574055826d092a04e446780730e661494729843d02061ee446d86f50eda1dbc6a6415787365cfc2c380470bc616bc5b18081068e1b1424a82a90f0a4f1cbc4806d146e114c224868f02ed011e009806d008e0d0c0c0822302ae177433f835f0736125422984490cba17fca6184af09060fb20abc223271a161c0ab97391b2a31942f385ad292e194c0ce8181004a02040369193048e125422484e309121b3c4cd8d56848f088c9c6858702ae5ce46ca8c650bce16bc329819d0302011c17580251e7a123c1d191a5258a355c0978aab0d9d088e0c081570b0e088c24885e70b5e14742d697391b2a13cc151832b0d4e464c37b83cd063e21fc6d6412f802601c4307812e8447011c35f8491002610ec2f680470796060420f82d10cca00940368a3b037101a601d8068833b060429581d50b0e088a0c0c587030206740ea8223834e34240be91cf10b61fd40c185e71cd6428a0cec181271a055c0c0819d0b0e5ce46ca904d08c6303433a84c1097e431a0ced3ff0bba06040ab8223008e1afc0c083430026161c387819d08fa3be48c9419d892a13b479e91a48303004c0ce804702ae06049ff86bf0a6217742c3870f09220f2c246834305a2009403691930dca24441f883e7048d067602385870bce16bc2d684910ca606040ab848d05a20094036919327fe))) (q (ReplayFast.packedGroup 6 0x5ad2158c5770669079e0f382b1072a110415281e707960ac4812894d056e0f9c0228013075e0ba21f3c3711f5e0a8c04991bd09823df21cac57320490ac614f84d903ce0e3c84583e703ce1364158839514863d5a1cac3d903cd0ac61b8838f1da60f64bc041e789b20a7c1b886651da60ac41ca838f1ec61eb421897812dea09040f387e50f1a138a1cac2b109b20dc43328ed3204a0adc1ca90171e462fa401b9507202a1f94248878d156615021cac2b1056e409401780931566124424d42b189b20a7c76984df06e23ebc7088665056200e47b18395108a22cc27384ed1eb23c8c55b8a290a86151c7a7871b0e3e174c48090130dda50649608f5b2c0e4862276c37128225ad480982d100b621d496086812431139e7ab8a072821137e26c829f06e2199476984df006e00e47ab8f11056e139a26fc4df056e13b47888fb91f6e15dca83942f103113b62738f57297e42c2273c4e71eb222c42cd85a125823c1a273c5772af61f9c3f288b30f1a4414271d48509c31ebc1f944df9ec60e5442588450fda22cc26f910521623d6480c82412a0d137e7888fb720f63e7a26cc29f06e21994769802b09b2137426f8009204a00e41f484310782214c42288b3220a09ac0049025156e151c27084e32a2e0b22271cfb71f3e3db411d871e8783002415283cb0781138655b85470be23edc7cf8fbb0dda174a26fc4d902cd13761b8905089b30dc48288ed300f6409421880390cca1362266c02f085e0ada015c4cd06e21994769905100f64094218896f0056136613584d7a03e3e9a266c1670cfe162c205925d0cf2401455d804300120a940098029204a13342f38abf075e266c2d695cf0acd133600983710cca3b4c21d85ed295e4142258c08113350f06520908a86d70e3c15b433f8a324c5a0b6c16d14ce384a0b6d61d01022d4405992db01be37fc02e81e11c320dac19f8e0f01ee0f040b68173278e2a446ce8c3f064d0f060408b510166072c476831ba65a386a104c0b327290716b3081e5038a14ec70d41c59c1a1e0c0e2922b17b9071670c82a116a21e0c0e284a51a4507163b286af0d0e02cc9468df681470c6c05181c4804f12c41958091099a0f0433096c509621fcc1958081012209d413580e304ee009c7a4881d20d9009e10595d704fe009c113856d044a08243f984051c42467412343c1ad8a0cac25880910bd20f04266827704ea3a1c82790331da641440168571115513362f489b717ce024a258d6c5065601cc26686b9010202442588db5189e2ce46d98dab073e4dba258c081012212c4b0e81cf06e620ec3de91211c011336b62814f06564764b6284cd25260cac2668be102c3135cb62832b2b7a024487a847302c236cc5e18daf0f62361a0b0c4d702c2299c9828f4913ae25aa26bd4fd18d1133633080f72d8a0cac4b2846e82c32dd419f8bde81235b140a794b906e20a94195829f099a13647d786c309ae46f48fd82b9055605841d780912581136619594b9099a004c3e2858705f5135e26696c5029e52e41b8832b1f5e1b0c8de91fb05720aac0b08a3d04f905860b089b716ea311463789c1189d1336b6294b900260dc4195820b0f8a3ebc8de879302cd12c6578833f16a50c1606e88a12396204418285a4873f07240e78bc286e319ec1b8839f0962195423781bd278e5f1c3198d270c6a0a8c2668c010cfa16e426f973d1e0619d4826437184ee09bc31a8633096201b4809839f0caa11bc0e084cd073e0a94305862f1a4e0a8c627861718de3184578802f06e23112266c39f0caa11bc1e5908b0d624b12263d27b224112e60178596896312c40368166896b004ca4744b18c4618d46938633073e0a94036867b04ee16e413c82a321160ebc9ff94c5095e16ac78144af95e22dd49bf8c60873f09dc693806d073e12bc25888eb15265d62258d4dd02cd12be9ff867b0b7209dc69386250c5e01b417f80130c6a18cc0a88f13151e264cb3b85e50126405424dc6f321550e7e33e86770c4a18d4317801309363c4c5b284e3073e105224dcd270c4a18bc03682ff054a004ca4793ff0cfa19dc13b826f0c6a18cc036849b1aa6059c17883af1336464420d449b85f61e2a223c6b102cd110e0368d27088e110c0b344479a4e111a241cb2b164a13dc59144798922111e2238479071e01b417881a7056e208c5b6447980da0b4a236c5810dbd11862b48c2c80374f1c00d412f803e003c09740579c9a11f402b4441a02e0f4c80542bd844e0af2210c173036d107620f8526883315cc7a343f3a11a56347ca43e9871e05ac2bd8575005242c21f3d58d20250c5e18b92dc879b0d8c0bc43c9ac5237b21c3ca710ce10dbe03696c686d3132cb8289f709f22e121b1c5cb0b9e024a1afc0f30d110d66106805b1865046e387811a869f1ffc1cd896a866b15c47ac4017943a0a7c13e8017267d0ade81282b700f600240b342b7a04a002415b432585f6149218fc02926150ade05d82b7204a42742c48a1a863b3edc11b8f6c856f0ac415b816685db213c7fa423f9eb63a9c11f901a856f0ac4812807b056e4274812807b005239c48dd82fd062a414c47d8fca85af0fcc87542bb862a0ddc1bc834e856f01ec05d42b18012409214ec315283109ee9308a3c84d30f7c4a34267811e481caba4265a4d64eb49164263820e1ed486991611122) (q (ReplayFast.packedGroup 6 0x23d4167813d05520d1c1b24005a166565c7ab4003806e003c0028113000609b407c400f800a044c0f88003001e0adc1c781f909d64c2cbe04005801e0adc01b8017053e00dc0f8800f056e0e3c1b880c1000a42d41ca8a76800b003c15b81f1006e4c2c06094a70fce22cc1c786651452001484e8a772a3e20a2002c29f006e07c4007804d000a42bc11f909f14ca08b404e843f06a6464a001c005005200ac13a8191001e0adc98580030181013e13a8f308057003c15b84d9002f079c7984003a94e1fac3e48002801f0134002837100560a8c01b829f005219e433f930b00d209c4195801704fa003c915846105f23bbc09189cd0b6d005e0558205009d003e0028029006e4c2c00782a51da6232401b837104fa01a400282710b123cf433f867900520be47778123104a464c1ad801707aa1b52034c005005200dc007802b083e0a8c14f930b019e02ac02782fb00d2043c812933107b63a1a034c005005200dc1b8800f019e05ac02681911e62414c998904d08461f5c1e5904b2e725142027c2a518123084619934f15d100ae151800503b2013c007804d06e20a9401489f9210a024c6278b7515e25434622400f800a004c1b8825703e200ac13d829f0cf219fc158820505f23bbc13e812323260d6c302933f0876003c0348925124501a6002825704f607c4015867f0cf20ac47778371040a09f441282f9053e0a8c09191931fc25f1c049832b054a0b9c6418b0118be306c327877100d10b9e12b81f105620be40158371000a081413e867f0cf209ec1518eef024616dc195804d119a0b9c28496bc85cf0dc4002825704f619e433f81f105620be40158eef040a09f446681230a2216da091c58906e21d6c2d683191df22afc893812285630a8c14f827b0656095c0f8802b261600141b88f3d009a0a943328c2515d230246109135185a148c6198e870ed63cc482880690c9628d2015c005005608148cd427b84ae09c6086800484af4094521837104ae409400286651e6200ac138803d09ad033e26c8371204a079c95c404d800a09ec01480cf009a409402480050b120adc2798371119a1d14102835884f7013415b9025019e13cc002837100f6009498588cd0e8a081461941f180520012026c0c1006e07c4002941f26160b7c0264257806e3d620f8c371005e0adc2169050819f3b4c266837109e6001401488cd09b23cc40f883710cca079c15b80cf20a107c626c831f000903e6002811306e23cf41528f1101f2107c715855881f30dc47ac9025007a199480f40bb81f214c2002c005209d00ce055894a800b0a7c05d8ed3006607c42198371006e0ac406081e7056e55ec8128113000a3a842458e9f092228b4753400587be030405d81e7056e001401941f1818202ec76981e7056e0dc401b82b103e255ec3f2878d0fce22cc08980330cca206488285471cf20f7c2ea40bb84ae0dc401b82b1018200ec05d82030fca1e34332827b0f5e2fd47bf958d206509ee2df822a84af00242df80c101760a94812946b0433010477d40bb8b7e030415b8237071e02ec13d8f7e817716fc01b80ba83e309b4060803306e200dc15886651da6044c0f382b72af61f9c3f288b30f1a095c0f885d50a8e166c30d841f04320b9c0028e9a85cf188432a951f035e11ba10cc03301823b4c0f382b706e200dc158957b0cca1f943c681130f5e001473a41f18b7e044c11540c1806e3cc2019c03706e200cc7ac403784ea1362019c033056e15dc1b8866501823b4c14f8113006e3a941ef950707ae0cd43f240c183e200cc15b809306e216fc75283df204a384400986eb216a12442a58371204a1244856938d056e0a94009848f097213a41a780c122e507c61b88033056e40942df8faf1c22004c2b993a301261bac85a8491271a42b4632848f0736152c25c4033807e15dc2df83710cca0f640198f9527b654243d7403383ce0e3c2df8033053e09ea019c3710cca3a94a8f80332119001676986652ba61f943c6857d0baa151c40c87eb0f4e00dc0f8961f00fa02cc00241f189b20c7c0f382b71da6574c3f2878d0afa0a7c33281f12b1a413c3d78f7e83e3044c3329033209e0f5c74341e7822613640f380bb1da607c426e41e785ce079c10c42e784320e3c08984d9053e0dc476982e7072a10c4acb43959d32563467f42e7871e044c1b88ed303e2393a10cc029071e044c26c829f06e23b4c75390b52f060b9c1e8958d04323e5a19acfe307e5079e35384d903ce0b9e98596b483cf079c1c7811309b20dc4769843122a20b9c67f946a85cf0dc4473841f053e0f7411682e72325079e0b381138226079c26c8f3d204a0cd4174d41f1e61044e15281e705d20f2cb9c83af09b23cf4a9f902500520dc4769841f0f5a10c48a888e72f0655cc20d90a709960b9408942e9866a079c1748f3d26850cd60f3802909b24c2a174c4d91e61079e26c81e71e610a7665783d30831079e1b884d9209e0ac40f38f81053e199414e82e92a0e1f943c6833507b20f4c812857321190cd65fa84e085d30adc9ed83d928320c5453d8fe6853b0a741b884d9209e0ac49ff8f811f5e0a7c3328ed30862409415b85732a0e1f943c6833505d2175219ac59b25823e32174c5732746322214ec4d9209e079c7c0829f0cca0ba42b5829d00125b847bf8ee920490ba6004902507b2) (ReplayFast.packedGroup 6 0x2b9a18dc08115d10c2e0408aea85ff020456942e781022bba158c08115d90ab60408ad48553020458142a581022c52150c081160d0a760408b0e852f020457a429381022c2213dc081167909c60408af084af0204582425581022d12120c081164d08fe0408afa845b02045a9421f81022c2a106c081162508160408b1e83e3020456b41e781022c020ecc08115b1074e0408ae08397020458841c581022cfa0d9c0811685068e0408b46831f02045a4418781022c8a0bdc08115f105b60408b4082cb01ec1fa416186d2324c4fb8c8c803300a400c40918026156c2b183c7248901c6004908a80c3010c0408a410116266c02f8071283a08342aa809112fe01848cd816080c3059495180430116017c048897f00e208342aa826b23365074030808113360ebc520834502f50596021808b00be02444bf8071041a15542a9855104d6466c13a941d24ba0184040899b075e290413b879302ca05b41a2863702f7126424e92cf09b612dc0c7875b2b0905b60908f93092e11646f7416580860244038820d0aaa466ca0e808114820a8c045805f12fe02044cd816186924e949674091808601c4106855504d6466c13a941d24ba02044cd8a4104ee1e4c1b281611dfa0d940488faf1c22087cb7a91bd274656140848d9682c3010c1068551233649743c980810242125ca5c8ff480e3010c045805f00c2020452087930026001c1b2813d00e20aa4135820b1332527c004908b2d8a3fd2038c00717de078409e83650102290413b879302c2545c13a800907823ebc048816527465bd40388c0c82cb02447de8ff7209e3dcc4618ff282c30be4003813d0102290413b879300123ebc8de93a30f7612641359534827f3824789413d800617a207ac08101e9048613590a481470a3411682a906820ddc1bc82970b6a028a08ac51111a5044e0e8839f254636c2074d23d263d015e34c82a1068a58bc4cd8876809f03a40278d2306ca0d1c074404f81d2077c09080e902260a6c02b813d022a5be4027837f1c36017470c85e9067a1abc7fc905d06f205ecb078f908243044c09e811500ae5be4074804f0242386c0ef805d1c320cf43578ff91e6a417423a952327f50486afe837e8227015c09e81152df203a40278d9d00ba044c1568d691c320cf41a28ff8822703a40278057027a0454b7c8bdd1b3a0a845a8829b199e03741688e0d02ea384c0e6912b1f9a20b488887d5036e501409f8df703be044c70c8e1b1c0e1df43a390f50eba5cda08ac11501d1044e0748165068a3492074cdb3027a384c02b8e0d01d237dc27a930481d3015c07481130156034c34d411381d257ac09e8e1300ae383470d84f71b66074c0278bdd07f24c3c1fb979e81d304f47098db300ae03a499796f9260903a605580d31c3204f46d980571c1a2f74b7c817501d2275c691404f8102015c706804f1c361bf409e8e130ed213cc5a881d1022637dc29881212f264f146ff83f721c6333c06e835d084a0582090c0571c1a04f470981d127d2224486981b3020e01cc0cf4113827a384c2798113260a36ca089c04f1c362d4420f852b17ba015c7068175027a384c0e88a6d14de4fa44458891112e21f4869829b2cf6017466782b701ba1e84082810700a6048405680b124c60c2a027c1130a5a2f742948df7027a02cc769827504da05b4027930b05a21aec246847527c243d4349416d8a5a2f742948df701663b4c13a81a302c30adc02e413d863607146d992a317ba015c70684ff01f25ddc6fb40f983965e5c1fc842b261d015e09e8df700ae598495180f91b6504f6bbb805780ae384c09e8e1b022637dc117890917b9015e70980571b6604f470d8511165228245ee413d80ae36cc091c70b0a26040e3f8806d16bd015e709930509e6015c0818e1b02462f745338df70806532423e84748247432c23a410380ae044c70981d10eee0dcc41d8893276625645ee81871bed015e0898e1303a21ddc1b9883b0f7a224c6ff93e50156015c70d93b312b22f7419f8df680af044c70981d10eee0dcc41d87bd1bfe448403993e501564c1427981a11c26044c0e8877706e620ec3de8dff27ca02ac009930509e62f745338df71696040c876844f07420e8c2048056822702045a840f982da2f7200ac081002a03d61b880f8802b01b4040801305360a4414981230226018c76382fb0d7a163423785bb002a03d2091c06d02ce020409186bd1a4e01b44a68b6705e200141b88673092e12ba091c06d05f5044e9e3811300da004c2dd8c3f08d603d42c682fa81eb0dc4a2280f48227349c036863b0c56044c17f846e8227349c1b8860b2e7629d4a7440c181020dc406080f98552033e03686fa818309fc04a406993964092026c8a7204900de147825b289900ae6348c4f20764c12007c005000617a46fa40058102266c812841f00060014a8b8699007a003c0368025230a3b147a18319068a263c88382a90696210413f825b115200ac7ac82551e2100ae52193db04aa0c72007cff5000a107c81295171e620b7ca0f4005800617a40409025083e5ddc24c8f4501c212744f5852b0a2211cc0078a41000a00ac5598a8120ea016c04981df0482149414e81608057221c040899b204a000c195806d089a5b7c00b818907b253ea00bc379068e0d1422b400f810205444cd800327464e9436d875b0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x199a151cd270619044e0e7811284ef000c707426f980a176a10ad2a3087107ce15185e883cb049420641dd85ba3a4a0d3c2dd0429066e0cf813d004a4a8c0078f3d061a054c05740718796000c2f483cb00e20f2c001819b254607940ee832b037e069c27984a30b9e413a0f2c06104ea4d8a0eec3cb033607540ee838f056e06fa0eec3cb2d364094258821924220f6447194f5254901c60cd8917110e01c20dfd2a30006017419581bf2e02413c9208363008d06fe04992a300060174195800f201a1f0c2e590b10982169a0cdd00d068e000c0ea819b26be34240d3885b03064a8c8d28887147a09243af93a32a620dac632419b868e000c95185e9000e0cac00781d509e607740df8183033611fc8278189248244d48a883cd056e32520eec1d5263212bc0cf41d3a346201a0abc3070612055a007cd2700da003c0b3412587ae049200ac27904ee0052092c3ad03a6137a07ac2f30183349c4ff827701ea030431e87e9056903061b88d270b1a1b2419880c1024a003c13b847900da5a6c1bd412586e230d2060c27703ba079406081250596157403681e103e5077669380c1024a01b4165800f058e46742aa855d03b90796060812505961a840f282c6844f396c6018de91ffe39520f2c1e51a4e15542ae806d001e46740eec26f03b907961b881e503c2383c13793b903824cdc29f41f3a38e467453e41e583ca089a092c06d024a349c0b3806d23b2003a060cd2713fe030407a8699276a07cc2ad83d2844f01b43c1837c818301b406082270eae46f2060c1e10181089e29f80c1856a0dc4036862b0c760f7406089fd2379030606080f580da2ae2060c2b50b1a18f4a97402b844e383a007c06d06ca0ad431e863b0c560dc43c2800f096a21d415e80f4801f01b45b38365001e00a415a863d04ee0dc4060901300ba024c0158363098233cc80b40c186e201b41b282b50c7a1e14007827710ea1d0c6a9800505e1003e13b806d05f60ad40368ba91e7a003a00ac01501810ad61b882b504f209dc137867305d201b4243836f15710ad613c83711a4e109c812827705d201b402d82fd015e0ad42e48829264e2d2a17ec27705d201b479042e980da349c13c844705d200a47698277204a1cec036854f0bfa422c80982fd16950ba61b8858d00da09e431f94451dc209dc2fc8427204a0ba424688670a62210c27842e985a210a417444279a4e01b4223437b940e4cc217ec42f1ea9006e61f801a85c7577c38a918085071abc47088f102e31b848da416b80ba05ac17f8b7f16f22dcc0b8927c82d705ac62f81e71906131c944416b82d60b9c6298c5901be1414481416ba5124b3441d8c7f281e08fa084c0291e7a000c057810905c60a0c0b582d12b721b6c7a2428380060a0a0b5cf3d204a0424036816b000602bc20f82e3007a441c420884d283e3d6c7ae8f4706f60bf424f911d1e0d0dee79e90250212000c05782e31eba3d147ad8a031e310bf61718f3d204a28349248f1905fa187a171c58b0815042679e902509d6000c057841f283e3cf4812842706f600f42758003015e107c2df8f5b05c61334377811722f2116c341849f0211109e001837b015e107c79e907486f7000c518858b0006579476f865106f6038e00180e286f7000c030858b2bca2aec76f846f1a4e49740578f3d053609d417a826b06f61d5486e437b96c60b14213837b24024b6443c810889d70b4492e805a899b1bbc01e84cd0d4e000c057841f071e507c1e58061000602bc0028f1a899b15fc00191790d6a0f2c46880611092441c20f80af28423d5a247c0dd0f410da61db899683ef0cf42e68a4b0ea242da048c003291a043c1d08ec50d8a0ebc05f8e0f052200941958349044e106c1fa8091255e422c2b581f71bdd074e0e781d2827f176c26640bf8d8a000c09f80bf1c1d07de775894e817f02fc087837727f504fe14d8349068a02fc21c810f004a0cac13a90f5091e0fd4b4d8bb6817f01b40fb80cd017e048414d834903aa1534112829106d1048600186371c1d004e009813e8103020409040a38102028a139c01304e5120e0408482857b004c15e421981020862131c08104c5091e009824682530204094411b8026046a1afc01306bd0676040819c835702040d544d58026135215ac08105690dd6040837489d30204331417f810205fa273c0810f1d138e040852e89c3004c32644878102121a078c01301e11146009845089bf020456e44dd810256fa26dc01317891366009912e89af020445a44cd80262432265c013120d12e60098bf8895f020451044ab80262d5224dc0130e3911a60098468892f02042554475802617da235c0131c95038e04080e288c302045ad44598026388222bc081154910f6040843c889f0204aaa444180263d0221dc0132aa510ce0409658885b004c568442b8026480a212c0812319106e00995188833004c92243f980263efa1f9c0131f690f9e0098f5e87bb004c36e43db802624a21ebc0810f8d0f56040898887a7004c46a41b1810206c21e8c01310bd0f1e009885c8783020449543af8102514a1d1c0130f290e860409494872b004c3bf437f80261caa1b9c01327150da6009869e86bb004c337435981022c621a9c08116550d3e0408b1a8697020458e434181022c5a19fc08116410cd60408b24863f020457b431d8102) (ReplayFast.packedGroup 6 0x15ec87f839884a7414c1298ff486631dbc89a894b01be314a186c1731b19011e0238c60860f140c1c642fd81b6041a179c43f16f90006000807c85db3a1c121904e856702e45e642af813a0e4214fc3ef2372096c7074299800655ac707425dae76582414c424da04a092e0048e8082e31d942e681710ea21d3c7ec86f482e31d9433888c1117e236c4528170842f4484a758bf316690796029805527b1062e1a2829b0895054e6378b7525f6313a078c7552471019621d806501e1051e6e093ff00150356005975102a636ec6e186d100164ffc6e0872901aa062c6ad8c3915b6051c65e91450c9215220c5c00b03ca37146de86fd254623f462893ff1b82370c2e681531b761b440f0814f23b2242c19580331fb242da06ac1e51b8a36f437e800b254623f462893ff1b82370c2e6889d06661cbc0a98dbb14561ca46dc80df26de191c06a8a4b00ee0fec1fe88c7117e216443588a52cf6117c356838882a7002c0f091b10316054c371800b03c22a041a180331b5231446e185d106564e941d391a90e5201e410b83330e5e28ac5178dc10eda4dbcb8f8db9197a092c1079785070e1fec3fc87f70ea2190c322883111be230437a90b707c25a5c2bf86ab2219092e19384c482a7062c00590f508e64e941d3893b1b72085c19987290a7a4cb46de8dc52cf6220c434954f1b824e3414f848d0916054c43c4217a546002a0f2d32d0015062e00581e11502002c0f08d5b065601b41a482d1000e14e4628800b1b86244c039818b1b5217449968dc50eca1b4c95183330e5e14f40f08dbd093e1ca429f875723521bf4239848d091659ec1e288811106216442b87f721a6226c126824b2242168ca0f9335042e0ecc1f0418b80164a8c199872f0e524ffc49d8dc126de36e2005c003001505be1d389508017062c0058141197a36fc6e087730e52074473e81512ef20ccc0f283b502de0fc487089350a6a11cc1fb8dbd04b3133c44541e59b86062c0058dc10e5236fc6dc80df18a2173415b915d071e4a520c5cdbf1b5213046e1415981ba05620c2c055011d05be6df87911cfa05441da893482b305cc0b782ae828309fc13b40f382820e2a052c64901ba1dcc0e8954f2ace141449b408f8be2023c016807d07161e8c45487df05660962005cc51079636fc6e080730e5228ac51780a51086056413984ab022e0ccc07990d7120602c405680db0016212c1c982b681e70bb46df40a5810e020c6e080731b7e1ca40ae81e502ba057c6df8dc10ee601cc39481d1145628bc19980a5022e0bcc17e897f26ca06146de87911b12214486b8903127e1c1405880ad01b648dc1ab40a5814a021c6e08dbf04e6062c4bf80f304ed062e039872903161e44481893f01be32f48718db8814b37046df872907ee097417e80a504e50bf6199815d02be36fc6e0877300e60bcc4bf9365030a36f488a8d8885e736fc39480d70382240c176c4f30b8e4bc43c8425d82ba021c041807303cb126c06b890309e605f20accc51010e020c0578dc100e61ca46df81d110863b7c13b82b704ba0e3c1f583a726aa36e4871953d09720ccc3b9872907ee10446de8791120a24fc37e8705197a37149bc8d88806700cc279834f060e2e7c0ac84550006345c06f81e51a1a0dc405985091a2a1dcc4a541e58066147468a8307173e000c68b834f02b2144468985291a361bf442a847309e6191c0e480df0ee6559c1d383f109423442019c0c103ca5cfc17e839b05da346c48c8307173e5cfc68a803309f2344c17e82ed1a3614940f2839b081212f468891f905d100ce0f2973f05fa000c68b8d150ee60564060834f01be09941fb803303b50bb60f2973f05fa0e6c68a8307173e0564060834f0006345c282826507ee11220f2c34f060e2e7c0e4815908aa000c68b8d0d06e202cc0f282f3061a346a0f2c307173e0d3c68680b302b2000c68b80df1a2a1dcc1ce41599a1e0794176832b1a160cc46888a8302b10cc66858525093e0cac19880031a2e172c1a78c210bd20cbc03c93c712ca3a8a198c5250006345c1a78ca101ba5c4c46387bd060e2e7c0e484c1020a345405983cc85db079468782ed1a225b8c19742ed8a4a0bb425e8d1483cb343c19880031a2e14943b6834f060e2e7c0e482ed1a2a12f468883b502a20fc449a84731a2613e442a81e50e9e0dec4e394e085db000c0f0973f2af214241764331869e0c1c19881c9173d0cc62928d0b075a0cc41e6d7771a190cc61838b9f0a4a342c1d680031a2e0d3c05983310006345c30a932d1a350eb62608d1486f7000c299800f06e214941bd83a9a5fa05441da85fb09650dee25e8d1085db4cb41b88d0d069e345c68d8307173e02cc9b681311942340c12d949918423b4c871953d04ea2df4392831505d90c1e1bd8533060d0dee9518d1486e334341a78d171a26343c5508865117a0dc454d8d1a86e30d3c6898d171a1a343c55088651116551c68a886d0f7e4adc1048b9e86df037c1d44331a6e23082186c0df14b90c1e1838d0b02fa14b418683071a1607543d98d15069e346c3b4810189e6136406689a70296126c0398100861b0c1c5128d0a860f345403883cb03aa2a0455a42fd82b2342a179c51323a50ba620d849282b3056468a4169884605a2165c025015e059a15eca390a6903e627e80f88413072410442b5868e)) (q (ReplayFast.packedGroup 6 0x12640708f452c763a44a2388790416210c76f824702b5005e00480830086536c26d845d267a0d9c3ae8711002e082c3dd91f92301005e0218009010659f400b923504a6413a00bc0071e5e005c1ca40a184ea2894041826b008602ec24e826103820284a6d8d7b06ce03c429840a18176102c2a9827504c2028400380af1a4e04cc8a1904f010a30942e68524826702ec00384992222102c2a9827504c202840578133058102860509798826702ec13a826101ae0cac693807302661bac37883ab006a0354b928398826702ec0038499222227ec24e84f3065609d469383cb02660eac01a803d01aa44d423d41338176001c24c911113f609d41358d2707960b74099871b22863c540628f9a826702ec0038499222227ec205855104ea09840d78555093a057419580af144a010c69383cb02660eb419483ef0536024c8a18f6f1ae6084466e43ef835e0204afb41338ebe04cc1ca803d279e450c299847a826734743729143093e0ccc099845a84c3102c2aa85530106126424e800702be05741958d27015e09845128043079625fc09384db07e64b3ca26849f075a1d7c4ec863101c6436c01a8533209e50b44fd82dd0dd6130c01c8ec0875b02bc6939137075a00d4827951328590eb68a180730e660eb205dc0af04d637d413a967d04e6289469383cb093a12644218edf01c202a4a1a84891506054405d871b0c6244dc20a90251da617b401c96bf20a1098e9ce826285fb09c402780730656057c2388c4f068e015c5de41e583ca0bf21f0ca3304ed0f7670e804f18de17341e9c13d209d06160c2828a879f1dcc42888911176434c445882722c2225c0ba84f903a2192406e848f051646249cd893f263a505ca7380530b4215c4047436398424b345b6434f86c601720b5c5290a261cec38d816b0bda12440068ed3204a00e4836834f20a105ae36087310e6e1aec20d85b308d5000e001816a844f000c11340e580060392051c0030145013e001804e8103000c04042638006098a094c003025106ee00181ba8357000c0d540af800602ba02ec00300b90f3600184e6878b000c2714035800600d2162c00305890ece00186c6875f000c32843ad8006125a1ccc00308c101d600180748493000c12443958006115a1c9c00313e905e600181788723000c1e740a78006029a0c4c00303110e360018a368713000c920438780064b4a1bdc00314610dc60018b6286bb000cb60432f80065852179c00315090b3e00191ea8597000c3c242c780062eb2157c00319f90a7e0018d0684df000c656425d8006373212ac00319c909060018254844b000c12041cb80062f3a0e3c0031a8106f60018d5e8363000c6f441ad800635320cec0031bc5062e0018d9082d3000c6ee412b800633ba087c003039503460018d54819b000c67440c380062e5a05fc003148902760018a488133000c4f74097800627ca048c0031ba9022e0018cda810b000c6984063800637aa02fc0031a8d00ae0018be2801b000c01580d10092010402f82cb07ea000c02f8275265a00ac0088041009203440668167017e0214a9887370e620b2c8d292c50d761b04362800d001e1644b4d841904da459c8dc963b00c605a2042c02b01a2017c99680410092033496281670d82003c38585132c32040c00180910491017e996802b019a0124020801104ea02ac0b391a50932017c1a3834305f20a7ca23405fa34a003c02f9183053d017e24c800f0e8a144c27996492c7656e40b3832b258a022c3be83771112298a015c05f02ce00ac296852904da4cb404280970d8a0be204bc003005614b42948391012e026413a932d04da021419583af1af6144c02f809d0d821aec24887310e6e00a405f80631c1e0d241ca80890a89018e14d8377225a411c1fa89850832018a04ec26d005614b429483af1af60e841c8851309e6017c996800f04ea02acb2486312b72022c14d877d11121d842b3838f2e960adc287408b8006049401985ef226a20ec5d59149066902160018391012e0ebc6bd83a1001e0214a7a82c71e5e592468e8248810b000c3628347068659241248ec7059d018e3ce8ef28057000c031932d001e1d1401486bb0d822b7c2ed805f04da09d40428e0f0692053c0459525052200ac112835d0836126c04e81b1055e10147a5841f2612097408b8e8f0ad63bfa045c003258a0922042c063265a003c3a28adf26b6176c02f826d159a0ddc89693fb010a022c00f83da811709d4a98838f056e15ac614406382ce017e136932d001e017c03189d70a520e6c2ed935b0116000c0418b5f1af63b7c124964523f6522a045c003265a003c031852926b6249401486bb0d82017c1cd89d7018609b4041874b04e6057c6bd84952c8a04ac093808b1c1e0a449f3408ba6b61df40c5819d08ea0edc09f406380c618dc0878b5e80c7000c057805f04da4cb413a8e0f00c614b417983af0742043c29381c71af65bf40d6848d072a53d40458564835b016c5648524811706b420d40638006383c00785db00c604bc53f8249072206f49af4063801e1d143608adf00c635ec0be83a1055e043c29394f508b20cbc791405f800609b4996800f0962022c51e88870bd2017c1b883af0a5a09bc31b8a7f04ed0dc600189250a521b0435d85db027e1df4124435d86ba18248c043578006354430a8d4c869f) (q (ReplayFast.packedGroup 6 0x3c405880f103e224c9f1853510a2071c27980a100bd025e030852500ba08940448033053609bc06e8637058e1dbc0e88099012e003c28293b31d3a4efc4a5888b11220a7c04280ab22c221f48698107014e536c13e805f23364aa41fb844c814f089413780dd049e09ac14281bb047208d41a28f228113018405380d124f220ec4498088814f149403080a7112e20f4bc6805c814f14943bb822503a214d405384c109e6054402791df016e05f416340b78a062144042805f0e260e6c1744089844a07449f493b30d0a017c16380890109023687182b707ee101c202838f278a13cc918407983e20b1c9358ba480c301e40198061067230b203cc1ad066a30b403c80610a4a0a6c655864901ba158446388bd0f7a4584a8a4079866a072431b8baa80e31bfc0b9807106120c0c0db95f280e31bfc450808d105e0c049f7406180e2466c13a81ad066a30b403083cb1fea003c15b8ed304d602dc0198277137609fc41d883910d622ec03c843110a634bc420844d11520fdcaba926b1a6e03dcbae80e50a4a17347db4079835a30b4539852480e306b419a8c2d00e23fd400780b70066073c03c87191d4a090c7ac4079985a0adc03c8357086202a203cc2b700c20f2cb5a8f3080e33fd403880b7185901c67fa801700e601841e581ad13d227b419a800f006609dc3ba89bb08e22724b92815d010e020c13f88331a6e035c06d849b104e25fc5d584db07a202cc0588d051a8a34bc96893c707720f9408b8267037101867fa81ad066a348403c8c2d0b9e02ec00b80b7006609dc0388775039e11c44e4855717562b1c0558d370e9e083c0308327049e461c68240b7835a0cd414d8345016e32aa05dce8700f3348403c8334816f134c67d40b5816602a60068ed280f301e4616408d8392075a040d32d067230ca030c06d04f9005e00b806080eb17441a7402d83860c5a005c0811bda068c0d880751bca02345e893b3112222ec445882722c214143b984e914a229340058cc50c9203749b6893f2aa24c741458289282e035401680ad00aa17c4308851102b202d46c980b72829002e05480811bda06c403a8de5011a2f449d9888d114a222c41385050ee609fc0058511016a364c919911f16ae1bfc43783552aea18442fa8726816b02046f680751bca02345e88505034606c4948928f1b9e0fdc132400b834601d40468bd126fe002a054c0811bda068c0d880751bca02345e88505015621bcaa88d932ad63312046c0811bda01d46f281b1001e022400583c90a021454856408983062512040c0751bca13a40d181b10102145c0448bd1260e4acc6e783f701be49ac43687bf020a448405580730341022604480810a2e01d4007808d1bae02869ad9302811b0234040851700ea379400784bb1b6a00340ed408d8102145c03a8de509ca12ec6da839b09290226040841f0e3606c403a8de50ee613a40d18a51149a078ca5d8d4f07ee373c06f864724d621b44328869126e1efc45e8cc526f211f46c98dd702e612ec3e68145028612a43a981a50e021c0c082972d224215c488680b1015a170c1c5408180ea37940d181b1001602045e887db198a02240c69378811306c43b981a31266364a040c51b1a7101d69518bd100ea364c0d881a30102370c098932d1bd90206285973e80eb02049f68081031a1c5c28584ef07ee37b403a8366810306c40408ded1b86063438b81a32ad6331432480dd129222f48b08289049e0d9a040c18d0e2e5dec3bd850d2b5e4d448e191b90c5218e4351812d0c421d041d186c5099501d60d181b1049e096c6629189101e458443588bd24d625246e78d3301a9019e32480dd02ae0c12021c64906a100f68b88276806b3fd454c8ff5002e0b7c1924021807a0f2c2bd89c2803b135c00bc3cb1a4e005c00e80212a465074039824d05a209d40048fbd2dea51ea00ec01704ea0084014801d0012349c1e5803500731bcc7ed40358de6409416a8fe48043545c00b401d802e545c00b8043006a09aca9188011dbe09d45b38b5f03be0f9c00e84630042396200ec067002e548c42180431dbe09d401a826b0106077c1f380a907ee024c5b3829b0592007401488010b2a00e42ae869702360f147c1823b0169019e00b8043283613cc35f8039802e548c42180431dbe09d401a826b03be0f9c054808d012621cc1be8b5f05360b2450c8029100216540048d2700e60f2c0338369056e3b4c1f48039072e211c43d8ed3056e414426481ff03a2098a033c081230100d600b8043283609d42ca95230012349c1e58b67108600d4190814f23e2575c03a81f51dce43ec19191fb23b21384040827300ce02240b5935a8113045c16884850f4a3964473883e8103104cafb40358012522c00b952300863b7ca0d859504ee038c35f865e802f09ac13a80090086349c03983cb0142020c512841f124a005c05d813302ba057c2059579093a13cc288918b010200d413b800706560ecc292834913f6022401e932508f6035c11391351206068a01ac3cb1a4e09d40048f15000e00d429289fb05ba00f47608f9b08f6031472e92330f110206492840b00121274288918b0012102c2a9804312de413c04086eb0069020649282750766001c13b834901124c9404080ef21ed04ce02180090142020c00b80bb05ea48d46fa40f1879a30ca05dc2752cfa) (ReplayFast.packedGroup 6 0x107c077827715b6438c0a794c1003a24b2077c41f01de0bbcba540ef874224ec1d8843307ea0e341bd8587236d008e0e58bd3178e008c5e540db831e01846e8402f805e3164951802f18b24cb462f805d01261db41738b730392036c62884250c2a04c43fe8c432ad65e9462b40ed8dfa0dba06dc02f18b21474017973f18b102663dd8032805f017417381d101b60f2c4c1898704ee00bc621825b0532315c04c922d111622343e880ed16e605d4aa080ab016202b426b801701de3a1a076c05d05ce00bc621829918ae09dc0e893bb18be58cc0764099805e310c14c8c5704ee13e427b8b732776317a017c02f16e603c4282809918bd03c602e82e7005e2dcc0b9827703a2036c1e58983130e48b4939888b112202c405690d301de44846299723102503be07e879902322712017cb6705ce074402e80ed005e45fc44688a52cbe317c06d80930656175c1a484bd18aa5b8c51280ab066103b680680d4813314cc00784f918ae026440940e581aa14a4006927e81b7024c62780db18be4cb42608c5881b7313c06d80e500da024c25f8a8318a9039606d977701b601746278093031204f46288615097e315410a92a3084a3c0206dcc5901261304627402380462a6a068d3c704ed031e17882d30065028617b82e10065025e17c80328113016c17d8032810b13ec46388f12505008e01188c681031c343a34079a7662234452888b104e141437f923327de46ac39a803280c308248d3917a80871abc0b8403380860224019405f80e605ba021c525010a017c040877100c2025c03c804303c255e40508d2b066624ec29e92891a5234b441986470dfa13fc07692670dce2262050c061012e01e4021861525f602845d3893b1749020604b807900864cb46a181e1010224ecabc8d3b100634d2042c061012e01e40e78043265a017c0428bb103c2020409d9579107634d43de8f0f0166200c0398105265234ec49680d719625d740a7814d21c65cfc7698231030258da042c05f0086018403c81cf03c255e404283330c2a5cfc27984768177136c8d240a1934a01e2042c04303c255e4b9f807900be4aec41d885925f6277c4ee88330da21dc40e7804309e6142423b91491a5a184405886fd01da59ec44c86a9023e3dec938405f80c2010c99680d1058e0784abc808501f25d4402f4097827a0e1c827407980f202268b8804280f3018401981f10a4a025c021932d06a6568c0cc9751030d0186951804380c2010c03c80ab011207c44e686371d12120c05d80328113022402180a100660a6c1548649063601840e685250ac2173445e94e111ee10f427c83412526061a050c0610086028405dc0972269028602180610a4a4b341a9819109e6113c27c8205030e10f4260847d02a224d4389834b25960eec20d409786720c6a03cc0790086018405d81f1012e4b341a98525001e10f4260834b0132061c27c8eb3226a0d6419584d526f1026628980a080f3010c0448525012e018405d81f1039a0aa43248078812f149402180bb03e2018404487730066031c1a98123030e214444888bb012e0262063c52500c2010c05d81f101124ecc44888bb0536026604c82a8817702ec05ec00d1d1102ee021835300c218dc0198089201a242410281870c2a4f4a04cc561063501e64de831a8087031c13b808900f2149403084c100862d7c1a28cf50c6e02f43ed80bb013102f65b6879b173902ee021807900c20744044877309e614a4916931d18490266021812303be1df4063863716be0d1456080610a4a130400781030e8a176c38486c1005212f421580ba8087149402180c71a3a03c203cc0c7008632c4292877d00c202240078b5f0c6e077c6048345170e173426084bd194632a4ae691f902a201e40d58d9b1e3d01e6294892526b61b0423a4043818e01840448043181214942e68637170e141492895430c2a329c65280c700c2003c26084bd194632a41cd80fb0131010e31b80430112192403081d10ee62db4b8f8079118e292c292404380c2074404486490ee614149d980432aa224fc754888b263a15c48b0882712f625dc8c485a50b4201541ef808e80f3022403088930f7a21ac91693b3273613cc05e895d015601e2063c29b018d02f627980bd065a1c2c0814079801e01e40ed8ba080f30fdc2018078818f01840e880db0066022429280e501de13cc3b9800f0e8a4d6c35380c716da13e46159303185103be044806109e61dcc00787450d4e031c017900d1849039607780e501b503be29280890066036c03081d10ee603bc2e6833904a2031c38c84bd09821c846a183dd2e4634ea077c06106c630ca072d00d1212257a06dc061053644c401940d9a45a223445287d11116209c0e887732f4e502c88f93ef01620474aba94391009031630a860d018a1dcc3ee87d90f521e5c06d93c1129603641ff40dba45a224445d90d3111621940e880b1290e550caa7917b28e24482062c5c10c8a53ba05dc08900c20cfc4f189e119520f3c69e40a7876a0fc204cc3b502aa09cc1f64097853600ca044c0610a4a1dbc0448033044a017431b81df058e0a6c13780dd0982025c068877d16be0d1456081bb0132169405b82850be6029a05bc0b30739029e00782b720923e5204cc061011200cc11285250536017404b80d116be0d140dd82af065618dc163876f03a2)))) (q (q (ReplayFast.packedGroup 6 0x22e045802f1991022e042827702420ccc01e8cd919ba022c2e681df001e02cc25e8cd502a224bc0468cd3076a02a40aa801704e63fd44c0827c81670cdc68e8cb28153337413b81df007a336425e93fb19a90236150808b01be550c8ae84f9074e24d466b408584ee02148b88c16810b09dc18e81d100ba25c44ba863716d6024c0428033011a306c357850500f24f741179321181618440748c11182a1be498980c504ca304a046c63716d601743b9831d024630540178c0f011a40d4608408d801a14cc0079458810b02149178c1a810b18dc5b5805d00f2302c15a81df068e0afc1be802f2182303c03ac27302cd012e086813d0b120b3c025802507963cf436a4063868e00ca021c12f04ed00be0218075005d017e07780888087024c01783d9056d00be1e583d280470f04081401d880239fa00cc0070065004e3b386150a0e0212005c0130046007401780191bca002c0d184e90ee6377c0218ded27d24c74662805f01aa08bc5e881d502fa28943d9810080bf002c6ef84e927d22244869888b10fa219427b81a300be373c87182a307ee4aa45e8405faa86553c02f912080870064009801d1bca008c00780bd17a203940058ddf02ea1dcc93281a280330074021806301aa00640d980b505650066017836b0086018c06a801d001e0064289800d11cd0066009802f0b9a010c031808d01aa007400780b3001a0324054827729820064a4c40b3802600bc2e6804300c6035400e84f30a5a04948bf8891117619b4006809c8033006416740a9a1c609da04ec2b708623b4a046c0d5003a003c01782b7001a45444738fdb0a260dc420a4063808614a4011839b003a003c00684528087004c01785cd00460f2c00e8063002e021c041809d0152107c0598465011a379c02182d10171023600e809d0026008c0318073010e020c05480b308ca0494197802f0b9a003c29a88911176158405f818f17a63784663833b21ae06940ba8dd10156023205fc02f0026007404e802300c6021c04180a90166119419781250a6a224445d888f11b6107c00b85cd079607dc05cc109286e0ada059c3c7128902a60318013005e1734057904e813b008c0318083010e01cc009802f0b9a007404e80d5121202a45e681b301da379a054c01d024a03540398013005e1734316917f112222ec3368615031e3c7c5e9409d87a2003c1f18373013a1734054833b097a371a054c4bd038902760d980b91b9604949b74063803a0cbc009802f0b9a008c0078063036602e41598de7024a027427985072e0e03541f1839b1b96037c8bd8111118e0fdc3de82a6813b00740318de7002600bc2e68023013a185406a839b00860b440b380070152144424e802527ed010e019833d008502a600e80631bce376c37e81b3005e0cbc00985cd0046059c96283431aba1b4c3cd90df1986191c05497231b95010e0218032815300746e98de71bb61bf4011839b005e0b2c00984a70c82191c7398dcb01a211a4558918b2901027600e82b3005e0cbc0098a731182231c45f8277103e21644529157281600cc6c78167068655ac12d91a5065635746ed836106ce59ec155875b08e64e5c8d48dd280c7004c01785cd00460074031809d01aa02a40cf8bd30c5a05da054c19f03b1027619785cd06fe04940ec91a5097a2f2408a84650a6a550c98e8bc72e462e2a048c5cd29ce1d440354063803a0cbc009802f0b9a008c1eb80630122035452a8a59031e06441e591a5097a376408a8de108ca0f3caa18cc72e463742048c18f0b9a140c06d801f016e458c29a9251036a1d444478613103e236c0b3832b097a1bd46ec81a72dc60c446b14063803a0cbc009802f0b9a008c28293b31122224c45d80630066059c8d2832b068612f40488aa301a902462e685052766224c031889111761584445887d111e236c0488cbf0a0a071406c95431b162ac46e340918a0a173408a80912cf611cc8d485bd1d5d02460b68cc12a865c8c6e44063867a0a0a009c01d0482067405f809d0362004c039819f039603e401980a900c63a74357818b097a4c840488169151208bc0a340a9801a008c0098073033e072c00e8241001e02a405980f081f3004c039819f039606c4120816706560d0c00381bd01f2018c4eb800d26fe051a07cc01d065e027405f819d0482003c01785051d3a4ecc0c5888f103e236c07c80ab04fa096c13b40f98da601dc4a581b5047a0efc1884013803a06740d88013097a0242078d45901a9004e011801d03620cbc0ce802f02a2004c7fa910305e60cf40e586e32dc64a4c01982b904ba0c340784013804600740d8832f033a09040e8800f04ee004c0e5801f01aa5c8c1cd80f904ba448407890d306922244b7f93b300c5007e0e88306802709dc0a897790216066c0ea8017010e020c1e3835f0936251400f848101ee0a5414784171fa63ff400940f982e605d40c58a8902d103c612080df25264e9487a8169074e11cc42884f909a2222a077d545018d03b630a8b8e80c321c413b401d803a008e09e8189209d007600e977701a900769519751083e0f2c996802f11fa0074077802300c237b46ef81a301da373a030c0db0c2a29cc46388bf10b2218c452915701e202cc03084351b921bf4b3d86ad243903c613d822102d903be12081cb00c609740b482211106434c104401daea2) (q (ReplayFast.packedGroup 6 0x8482780291579008603c81fb07960dac2df81f903be0d141bc807d2d9e07f41cb884b0082033c14d827d130209cc08b8081049e004c11b815d0656020c04382d1007a273c03a802105b206540c98f6f01d6492ca1980d709ba119c1ad8285014e1d84405880f0d3a1b2c40f81b703523d341878059029102060fc96d3007a5ed44e7407d8106021c168887513b250648e388ff052215442ae897f026e1b241e88579214501e60198347004501de017938480eb00f421889ce80cf0024b68404180f200a402f80671fea01040fc808302ba01d42938637093609dc14896e080eb019c1e5841f00ee019c02f8ff50d1e09cc0af807900520b44040827700fa0a440938fd300ea002424a408585b23dba040c29b00be3fd41a2941900fb01e401484ac80f307e4985807900ce017c7fa868f04e600cc17c812d1d5d01e6033805f1fea1a3c139811700da07e429380af032211b49858a7880ef5ad415b4075815210fc8a7407186da538c094406b8b9a08b46b5863705360e4400981c925ed019e0fc8109147a5b82013c277005e009a02fca050656017c1e580af00520adc20f832b03f2016cb5a405f83f202bc0258029000a028202ac05d18d209c41ee8b75131626349d98079188a0a6c51c80128047347402f401f84ee18dc8b883cb00260174324802300ce1dcc68e805505fe2e1449e893916de07442ec83330126007c5b882bd02c22a24aab401f8da6074432480dd0ee61bfca0a8e6721be17ac45087b5101a17142e0882f2736007c0834055a2e2008c68e80670026073402e87730c9218dc0ef809300aa079c1ba830b0da602144459161282a226415886fd02f6536c0c6824f0512035c43983d480ab18dc035805d0c920f2c06e80710a0a4ecc03c8ea92aa224fc445860d0162015403e91610f463b24144407180ba03740f581cd0ee619241e589b518820f3c369821d0436324c038888b11224584413889921a622ec14481a52736041ca0b85c5011d01c602e87db18f648b425e84f3077a322c11983f119060e9c052406b839a017432483cb00d603742d2880b101e458440f88930f7a22f49d9939b020e250437986e9136a26c462080ad01620c4c0f280f280d701743b9864903ce0dd418586d3010a222c8b0941511320a1c15886fd049e536c0bd40678026347411f805d193218dc5bf87670392037432481df187601ac1a3837d00ce323403a8c4900e23fd203ad0c12ede0afc03a406780ba1d9c11f81c90dfa05d40338ff480d730ec11f805d193218dc5bf936d18ea00cc867809300d61bf46468511287d01ae369805d19321d9c11f86491cce226440688e9231246d412794db02c1008e8b8801316be48bc1a2802300d6048c646406b812630ec369803307260174324800f001a227c624979123060204248816b228631d2011d22f16be0d1419591710726024c009805d0c9218dc007806b05fe0c2c0e6802300ee06d4091817b0da601748bf888f1116207c44c83110e0a0aac15880bb2385008e27984f9004501de049830b0da60e4c3be805d001e24844458077024605ea042d17f00b901de02e864922c2226414486f70e0a093c39f81d3056101ae5af8345065645c41c980930e36017431b801301ba24dc03b806b07020e141c1893d25de1f6c4ca899108a2267427c825910a101de02e81eb03de25f4145965b2d1501ae0ef86370efa2d7c1a28ac10126004c02e864922e2003c1e5807709e655440358ea880ef017438d893701261df408187450e121c1c3608029083604fc25e842d074e0edc9778c7c80d70374324922d29ce24fc44585710b824584413801f830a4622009c08504ee007c045806b0026083431b822f1731004e035808b003e04ac1068ceb2546004c5cc406b803e01dc0358cf1265a33aa03bc01f041901ae00f827700d618dc5cc406b803e04ac3b9808b1cda02da01ecf09002e5ba200fc08b013e00f42e6806b0272074400f80770eda01cc13b8637011a2e6c28180b724a248b40da8613111e207c8968cb7066e55b40ee8090811b00f4299800f0116003404e905080d7022c299802f001e09dc12b863700d500f6046803d0539023613b80b3011a027c2e6808b003e01cc13b932d25462e6c30a866d225a23045c488db0da60cdc25290b7006502ce13b917104ee022c04f85cd01661df4007841f209e012c1b880290426103a059c01319d9027e13b809f22e2033204fc27703be007c03984bd27f6095200fc277007a022c04f810f019a1dbc00f86370185027e01e85cd0eda02cc045800f04ee18dc05a829d172a03b47878ced0f721ed43de922f16be236c41388c700660cac1a28671034a32d43a8809f0dea160c65c40b584ee18dc04580b500d70ab40e691630a061d44323917f0526224445d866d0c2a0a945af832b097a01ac122821e816b022c13b863706763c7c5c88139173612f41d48b928167022c13b802f0c6e013c12b8ccd1e3e2e32054c44507d5022e13b80b30152021404580b505765b82045c277011630c4059802f03be005c9fd80b919a2332c66640b9802e4c2205ac27701520d1c2b58032816700a4025827701520d1c01983450166005c55e40b386f600a4025827703be022c9628889278502a6054827702ce017e00b81df06fa1d341b282732182017a054c277029e2b12046c6371729) (ReplayFast.packedGroup 6 0x74019401f80024f8200dc00f0046006c012801d80020be200dc00103f200cc00f801d0066006c1e5841f0069008e00d801d00060fd200ec39b003700040fc80c70036007420f82d1005e5ad413682b7065601741a18347005e002c13b8271137620ec3de953d0045007600d8033003a00b601f80250e79007e01295b8803b0cac0178039005e09c40698b75039204f402e826d01560004001800b04ee01c4bca8e87209e20ec6318577278e5264a33806f00a2014c14084211889006e007841f03f209f4017801b003e0b44b5a80a3049e04f4b67834704ee096c00e401f809607e413e801b01460b44017824f083e007c14d825b007e0076005804f000607a44c68093037e31145ba8e87209e461c3818701006215dc2e086ff221a3e1a00dc02d005e07e413e8003027a3d0c00e8a33007e006c743401d883e000c734827706f200cc09e824f068a00fc02780130c92000c13894110126080c61b91890eda1fac36988110f4e228437b9047003a282c74340358002508c8d09021001900b6019800d005e07e413e8001005a0a6c519825f088215bc2c98a1305b500b6019800d009600bc027832b0002000c00982770c9246842bb8243222609c404987eb225a1e9c5059467186e014c36985488047013c005827118c6044c10b4021800207e4221401d80023dc200dd04f006e01b44a380351d6a28447c3400d80063a1a000c0010066016400683770006007400d804900020d148d292c507b64b6404d80e6801b006c000801d0042164c006952e8043006c00e827901560004019804b001611b400181f91d0e413c01f97bd0456519c03f83c300b90076000801d00422f540018001003a00841bb802d02c500860fc80890036012c036846d000200cc0018e87209e0b940178a1317e63e248b4903c803b000400d804b000607e400e80c104ee09f4519825b29ea045c24884ad1d0e413c00181f9217e541c3f587c904d204d47c181971d690076000801b009607e400e806d04ee28cc01980031d0e413c172822b128e3e2200ec001004200ca000c01b06d60b4400d801d04f2012c00782eb08da08043f587a70f9200bc001803b0001007600e8347001d0076168801b0096000c0fc800f00da0bac1f0846d217e081c3f587c90f4e00bc3ce800180023a1a00dc01d003600a40fc802300560222011c01b004600740198029000607e417289e48047007400d8029005e008a010c1f900b5007600d80290042000c0fc801d00da0d1c1a191a5258a4464ab5825b277209f43ad875d049245a430e84b70f75007600d8029003900fe00182ec8037008414d803f001e0d240fc800f00da3d0c18a801a807f0084007806d03f20bac2cc800306864b148d2829b2cfa126407094470cbe55ac1718061091216ec11494ca8043003c13b82bb004200cc00181f9007e00a4aa5802f28d629dc4f2403f801e09dc15d806d03f23d0c00dc037000607e4743879d28d6006a01bc0032d3500d600187c08043003c00fc34704ed00760fc82fa8037284c7bc400f8006059a004c2d100ed001600181f90039000e00480030066003c01081f9000a006c00f8e152845007e34c801f05360174049876d003e020c043815d02be0cac039800b069254940bf80370632526413983f909ae0b0ca6780d7015603fc158831f052e1b4425e864729c608fc419932d282a079a00dc021000a0f2c00d4023806651acaa540058012000c019802103f2008c01a80048073034c8b8800d00a900d6055930b0052086417e4005800600cc16f8b61083a0012013c271083e017419581bf008e4cb40a9401ba8d6006a011c003018241b400784b102be07e400180c1006600840179411003609f401180571bf1008e019827704b653d46fc401b8006552c019400f800601640194005804201cc02f400380060b4400483cb00420132001c003068e00840ae815f0686042416881bf00160084049832b00e600bc5ba8271073e0d3441d87bd2242318c13b80f70cc212c4010806d003601941248045204a41b4a4140038212001401a80030446003a001c073000a3fd408480350042008c00f800f07ca4f1c3628b4f024a000a007c0050042009c168810907963fd46938093169e149c01c800e804f00141cd8021000a0f2c168841f001f520c8124005801e00144008073004e092a007c00525462004007932d00420174005802f07ba31845ba92fb04e1003e20f82d1004201a2002c0210082003c5b380050a4d003e01082d10212501c3f58849001e409401f8a4314ae3f6a02fca43049900160108005008301cc125802f004e48bc31b8054800b07e400280c680430424010827700ce01040fc805f018201aa02fc2d100e6019c02f824d294e1fac424803f14ae405a035ca332025019e036804103f209f4035802f05a2008413b81f9051a01d417c8029270a019a03ac02104ee096c035834306d60bac88c406b804209dc0af806b00ea021c04183492a4a0c6403c828f13020fe203cc1f90082135c03ac03303f24c2c010806b096209dc02081f900da10dca7a406b80661cf4014802104ee01b402081f9146607e495282370109008603981f903be01e4168802100ea0d140f9802f009e01f402b806b254901f603a834500f20dac0fc8abc80eb0d94010c0790042016616f8ff4804301e41b581f9068a))) (q (ReplayFast.packedGroup 4 0x4b148d28009075e0d740714009804a56e400a837b004a012c004967d0015001e96291a5000a009404b800d0282012c0038299001e002404c875b17ca4e8a002cd270009001e0038032802b0b44015401385a221da007d3b9002500361a1803280170b4416640058006005c0b380018002001400b8f30800b00bc005863700160074002807b04ea00341bb888902c6052c82781232a6214a48368388800b0074135800b000a00341bb827500f60b441a287ab00360d141ee82d1234a4b1400a8361176a2b3ca949233001d0076005800d06ee0014168856b00ae4c2a00dc1ed0017067c001801b000a0b441d2802f04ea0034005801d209e05e41c88a6727260e2200ec00b07ba413c0bc92cd0721006e000807b1e61003600680170005005696c80e6801f413c4f3803d01961e24553400d82ca000a004c27704b60d9c3ae8060800f446417c40058066001c001cf3100030034036800103f2007c001802901e9000e019800d00da0084001801500120012006c00f003600340179385056d006e016800d80020034012873d012d003600d8003003a00340198347005e008a006c0012846283c006402387ea009c630401d803e00cc1a38277000600742c9819f0686006c01182d7076230fc35f865f0085008e13f800303f228cc04a401d803e) (q (ReplayFast.packedGroup 1 0x4240024007800a001c00480192a1e00441bc82c5004a012c444856680130024002800706f600941a28377002656e2004c063000f00140848007000a) (ReplayFast.packedGroup 0 0x3002e059c0368001027a00140b38007000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37523 : (runProg 6 (evenMask 217) (s37523,get4 s37523 0) p37523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h74 h76 h84 h86 h88 h94 h104 h106 h108 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u10 := (R (R (R (R (R Z7121 u30 30) u40 40) u74 74) u94 94) u104 104)
  have u44 := (R (R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104) u108 108)
  have good : Claims4 f s37523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R (R Z7645 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R Z886 u22 22),Z4434,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1896,Z5189,Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R Z5766 u124 124),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3737,Z7767,(R u76 Z172 76)⟩,⟨Z1141,Z4604,Z1141,Z1141⟩,⟨(R u106 Z2113 106),(R (R Z5290 u84 84) u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2906 u104 104),(R (R Z6822 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3895,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1344,(R Z4783 u84 84),Z1344,Z1344⟩,⟨Z2362,Z5520,Z2362,Z2362⟩,⟨(R u63 Z3137 63),Z7034,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4206 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R Z5648 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),(R (R Z7347 u30 30) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R (R Z7688 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z940,(R Z4506 u124 124),Z940,Z940⟩,⟨Z1929,(R Z5224 u84 84),Z1929,Z1929⟩,⟨(R Z2779 u22 22),Z5792,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7806,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4677,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u44 Z2191 44),Z5420,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2956 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4016,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1388 u95 95),Z4820,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2387 106),Z5547,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3194,Z7228,Z3194,Z3194⟩⟩,⟨⟨(R Z719 u74 74),(R Z4238 u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u106 Z1755 106),Z5105,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2598 49),Z5699,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3345,(R (R Z7434 u30 30) u94 94),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R Z7706 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z985,Z4539,Z985,Z985⟩,⟨Z1960,(R Z5246 u84 84),Z1960,Z1960⟩,⟨Z2806,(R Z5837 u124 124),Z2806,Z2806⟩⟩,⟨⟨Z282,Z3828,Z282,Z282⟩,⟨Z1268,(R Z4714 u124 124),Z1268,Z1268⟩,⟨(R u44 Z2259 44),Z5459,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u106 Z3008 106),(R (R Z6960 u30 30) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4134,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1421,Z4854,Z1421,Z1421⟩,⟨(R u49 Z2509 49),Z5574,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3226 u94 94),Z7254,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4334,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R Z5136 u124 124),Z1812,Z1812⟩,⟨Z2652,Z5722,Z2652,Z2652⟩,⟨Z3412,Z7574,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R (R Z7731 u30 30) u94 94),(R u65 Z116 65)⟩,⟨(R u86 Z1057 86),Z4560,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2003 u47 47),(R Z5268 u84 84),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u127 Z2852 127),(R Z5872 u124 124),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1303,Z4764,Z1303,Z1303⟩,⟨Z2331,(R Z5486 u124 124),Z2331,Z2331⟩,⟨(R u127 Z3062 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4174,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R (R Z1494 u94 94) u95 95),Z4894,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),(R Z5606 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7287,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4397,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1841 u40 40),Z5156,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2694 u124 124),Z5746,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3467,(R (R Z7612 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z7651,(R u1 Z15 1)⟩,⟨(R u86 Z907 86),(R Z4462 u124 124),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1905,(R Z5208 u84 84),Z1905,Z1905⟩,⟨Z2750,Z5778,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z185 76),Z3756,(R (R Z7776 u40 40) u104 104),(R u76 Z185 76)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4614 u124 124),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2135,(R (R Z5301 u84 84) u124 124),Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R (R Z6835 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3959,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1351,Z4805,Z1351,Z1351⟩,⟨(R u106 Z2375 106),(R Z5530 u124 124),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3152 127),Z7182,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4212 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5089,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z5654,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R (R Z7352 u30 30) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7693 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z962,Z4516,Z962,Z962⟩,⟨Z1933,(R Z5229 u84 84),Z1933,Z1933⟩,⟨(R u86 Z2788 86),(R Z5805 u124 124),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z244,Z3794,(R (R Z7822 u40 40) u104 104),Z244⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4682,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 Z2199 44),Z5425,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2966,Z6901,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z4030,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),(R Z4824 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2391 106),Z5551,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3201 u30 30),Z7237,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4245 u84 84) u124 124),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1770,Z5110,Z1770,Z1770⟩,⟨Z2619,Z5708,Z2619,Z2619⟩,⟨Z3359,(R (R Z7438 u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7711 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R Z992 u24 24),Z4543,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z1971 u104 104),(R Z5254 u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2815 63),(R Z5858 u124 124),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z288,Z3832,Z288,Z288⟩,⟨Z1283,(R Z4722 u124 124),Z1283,Z1283⟩,⟨(R u44 (R (R Z2268 u12 12) u42 42) 44),Z5464,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,⟨(R Z3013 u124 124),Z6974,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4147,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1442 u84 84) u124 124),Z4858,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2515 49),(R Z5579 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),Z7259,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4348,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z5142,Z1817,Z1817⟩,⟨Z2662,Z5727,Z2662,Z2662⟩,⟨Z3418,(R (R Z7580 u30 30) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z7739,(R u65 Z127 65)⟩,⟨Z1075,Z4574,Z1075,Z1075⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5273 u84 84),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2870,Z6721,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1316,(R Z4770 u84 84),Z1316,Z1316⟩,⟨(R Z2342 u111 111),Z5503,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u44 Z3079 44),Z7001,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4182 u124 124),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1499 u95 95),(R Z4903 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2537 113),Z5614,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R (R Z7296 u30 30) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4405,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1860,Z5161,Z1860,Z1860⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z5750 u124 124),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3493,(R (R Z7617 u40 40) u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z7665,(R u65 Z21 65)⟩,⟨Z922,Z4472,Z922,Z922⟩,⟨Z1912,(R Z5213 u84 84),Z1912,Z1912⟩,⟨Z2764,Z5782,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3761,Z7785,(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),Z4628,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2179 106),(R (R Z5305 u84 84) u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2935,(R (R Z6841 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u88 Z393 88),Z3994,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1364 u31 31),Z4810,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 Z2379 106),Z5536,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3163 127),(R (R Z7195 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4219 u84 84),Z671,Z671⟩,⟨(R Z1733 u42 42),Z5094,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2574 113),Z5660,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3323,(R (R Z7379 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7697 u30 30) u94 94),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4520,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1943,(R (R Z5233 u84 84) u124 124),Z1943,Z1943⟩,⟨Z2793,(R Z5812 u124 124),Z2793,Z2793⟩⟩,⟨⟨Z258,Z3811,(R (R Z7830 u40 40) u104 104),Z258⟩,⟨Z1248,Z4692,Z1248,Z1248⟩,⟨(R (R Z2236 u108 108) u111 111),Z5430,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z2986 u42 42),(R (R Z6910 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u10 Z465 10),Z4038,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1398,Z4833,Z1398,Z1398⟩,⟨Z2398,Z5556,Z2398,Z2398⟩,⟨Z3209,(R (R (R (R Z7241 u30 30) u40 40) u94 94) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),(R Z4249 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,Z5114,Z1789,Z1789⟩,⟨(R u113 Z2624 113),Z5713,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R Z7443 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104),(R u1 Z89 1)⟩,⟨Z1037,(R Z4547 u124 124),Z1037,Z1037⟩,⟨Z1975,(R Z5259 u84 84),Z1975,Z1975⟩,⟨(R u127 Z2834 127),(R Z5864 u124 124),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z292 86),Z3848,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1288,(R Z4732 u124 124),Z1288,Z1288⟩,⟨(R Z2318 u47 47),(R Z5471 u124 124),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3024 63),(R (R Z6983 u30 30) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4153,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1467,Z4865,Z1467,Z1467⟩,⟨(R u113 Z2525 113),Z5583,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z7266,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4358,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,(R Z5146 u124 124),Z1822,Z1822⟩,⟨Z2667,Z5731,Z2667,Z2667⟩,⟨Z3452,(R (R Z7586 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3699,(R (R Z7748 u40 40) u104 104),Z139⟩,⟨(R u86 Z1108 86),Z4580,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2029 u111 111),(R Z5277 u84 84),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6757 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z4774 u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R Z2347 u111 111),(R Z5508 u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u44 Z3088 44),Z7015,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4193 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1629 u30 30) u31 31),(R Z5061 u84 84),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,⟨(R u49 Z2542 49),Z5622,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7322,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4410,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1868 u108 108),(R Z5170 u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2707 49),Z5755,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,(R (R Z7633 u30 30) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R (R Z7671 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z926,Z4492,Z926,Z926⟩,⟨Z1920,(R (R Z5220 u84 84) u124 124),Z1920,Z1920⟩,⟨(R Z2775 u22 22),(R Z5786 u124 124),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R (R Z7799 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R Z4642 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5309 u84 84),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u113 Z2947 113),Z6854,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4008,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1371,Z4814,Z1371,Z1371⟩,⟨Z2383,(R Z5540 u124 124),Z2383,Z2383⟩,⟨Z3175,(R (R Z7220 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z695 u30 30),(R Z4232 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1737 u42 42),(R Z5100 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2593,Z5667,Z2593,Z2593⟩,⟨Z3327,Z7392,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R Z7702 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z978,Z4532,Z978,Z978⟩,⟨Z1956,(R Z5238 u84 84),Z1956,Z1956⟩,⟨(R u86 Z2797 86),(R Z5816 u124 124),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z272 u22 22),Z3817,Z7849,(R Z272 u22 22)⟩,⟨Z1262,(R Z4704 u124 124),Z1262,Z1262⟩,⟨(R Z2241 u111 111),Z5450,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z2991 u42 42),Z6929,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R (R u10 Z483 10) u12 12) u42 42),(R Z4121 u84 84),(R (R (R u10 Z483 10) u12 12) u42 42),(R (R (R u10 Z483 10) u12 12) u42 42)⟩,⟨Z1405,Z4849,Z1405,Z1405⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R Z5564 u124 124),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨Z3217,(R (R Z7246 u30 30) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),Z4318,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z5123,Z1798,Z1798⟩,⟨(R u113 Z2635 113),Z5717,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R (R Z7472 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R (R Z7727 u30 30) u94 94),(R u1 Z103 1)⟩,⟨(R Z1048 u22 22),Z4551,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1990,(R Z5264 u84 84),Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R Z5868 u124 124),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3859,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u10 Z1296 10),Z4757,(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2327,Z5477,Z2327,Z2327⟩,⟨(R u63 Z3037 63),(R (R Z6989 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4158,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z4872,Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z5598,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R (R Z7276 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4370,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z1832 44),Z5152,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2672,Z5742,Z2672,Z2672⟩,⟨Z3460,Z7604,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3726,(R (R Z7753 u40 40) u104 104),Z160⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4592,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2107 u42 42),(R (R Z5283 u84 84) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2892 88),(R (R Z6786 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z349,Z3882,Z349,Z349⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z4779 u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2352,Z5515,Z2352,Z2352⟩,⟨(R u63 Z3125 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4198 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u88 Z1650 88),(R Z5065 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2546 49),Z5640,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R (R Z7343 u30 30) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z864,Z4418,Z864,Z864⟩,⟨Z1873,Z5184,Z1873,Z1873⟩,⟨(R u113 Z2731 113),(R Z5759 u124 124),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3512,(R (R Z7639 u30 30) u94 94),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,Z7648,(R u1 Z5 1)⟩,⟨(R Z887 u22 22),Z4450,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1899,(R Z5190 u124 124),Z1899,Z1899⟩,⟨(R u113 Z2743 113),Z5774,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3738,Z7768,(R u76 Z176 76)⟩,⟨Z1142,Z4606,Z1142,Z1142⟩,⟨(R u106 Z2115 106),(R Z5291 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2912,Z6826,Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3903,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1345,Z4799,Z1345,Z1345⟩,⟨Z2363,Z5521,Z2363,Z2363⟩,⟨(R u63 Z3139 63),Z7036,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4209 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5071 u84 84) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z5649,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3300 127),(R (R Z7349 u30 30) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7689 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z941,Z4510,Z941,Z941⟩,⟨Z1930,(R Z5225 u84 84),Z1930,Z1930⟩,⟨Z2781,(R Z5794 u124 124),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7807,(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4678,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u44 Z2192 44),Z5421,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2958 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4018,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1389 u95 95),Z4821,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2388,Z5548,Z2388,Z2388⟩,⟨Z3198,(R (R Z7231 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4239 u84 84),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u106 Z1756 106),Z5106,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2607 49),(R Z5700 u124 124),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3351,(R (R Z7435 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7708 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z986,Z4540,Z986,Z986⟩,⟨Z1967,(R Z5247 u84 84),Z1967,Z1967⟩,⟨(R u63 Z2808 63),Z5853,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u86 Z283 86),Z3829,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1273,(R Z4716 u124 124),Z1273,Z1273⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5460,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3009,(R (R Z6964 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z525 15),Z4138,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1423 76),Z4855,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2510 49),Z5576,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3227 u94 94),Z7255,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4336,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z5138,Z1813,Z1813⟩,⟨Z2654,(R Z5723 u124 124),Z2654,Z2654⟩,⟨Z3413,Z7575,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R (R Z7732 u30 30) u94 94),(R u65 Z117 65)⟩,⟨(R u86 Z1058 86),Z4566,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2015,(R Z5269 u84 84),Z2015,Z2015⟩,⟨Z2855,Z6714,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3864,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u10 Z1304 10),Z4765,(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2338,Z5495,Z2338,Z2338⟩,⟨(R u127 Z3063 127),Z6995,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4175,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4895,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z5607,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z7290,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z793 79),Z4399,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1847,Z5157,Z1847,Z1847⟩,⟨(R (R Z2695 u84 84) u124 124),Z5747,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3488,(R (R Z7614 u40 40) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R (R Z7653 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u86 Z908 86),(R Z4464 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1906,(R Z5210 u84 84),Z1906,Z1906⟩,⟨Z2753,Z5779,Z2753,Z2753⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R (R Z7779 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4616 u124 124),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2167 106),(R Z5302 u84 84),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2921 49),(R (R Z6837 u30 30) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3978,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1355,Z4807,Z1355,Z1355⟩,⟨Z2376,Z5532,Z2376,Z2376⟩,⟨(R u127 Z3153 127),Z7184,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4213 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5091,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),Z5657,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3319,(R (R Z7355 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R Z7694 u30 30) u94 94),Z35⟩,⟨(R Z964 u84 84),Z4517,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R Z5230 u84 84),Z1934,Z1934⟩,⟨(R u86 Z2789 86),Z5807,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z247,Z3799,(R (R Z7827 u40 40) u104 104),Z247⟩,⟨Z1235,Z4684,Z1235,Z1235⟩,⟨Z2205,Z5427,Z2205,Z2205⟩,⟨Z2969,(R (R Z6906 u30 30) u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z4825,Z1394,Z1394⟩,⟨(R u106 Z2392 106),Z5553,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3202 u30 30),(R (R Z7238 u30 30) u94 94),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4246 u84 84) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,Z5111,Z1782,Z1782⟩,⟨(R u113 Z2621 113),Z5709,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R (R Z7440 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),(R u65 Z71 65)⟩,⟨(R Z995 u24 24),Z4544,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5255 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2821 63),Z5859,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z289 86),Z3841,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1285,(R Z4724 u124 124),Z1285,Z1285⟩,⟨Z2295,Z5467,Z2295,Z2295⟩,⟨Z3018,(R (R Z6975 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4148,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,Z4859,Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z5580,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z7263,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4350,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,Z5143,Z1818,Z1818⟩,⟨Z2664,Z5728,Z2664,Z2664⟩,⟨Z3420,(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R (R Z7741 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4576,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5274 u84 84),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2881 u24 24),Z6728,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1318,(R Z4771 u84 84),Z1318,Z1318⟩,⟨(R Z2343 u111 111),(R Z5504 u124 124),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u44 Z3085 44),Z7007,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4184 u124 124),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1606,(R Z5058 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R Z5615 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),Z7299,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4406,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5162,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2699 u84 84) u124 124),Z5751,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3495,Z7621,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R (R Z7667 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z923,Z4478,Z923,Z923⟩,⟨Z1913,(R Z5214 u84 84),Z1913,Z1913⟩,⟨Z2765,Z5783,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z211 1),Z3762,Z7794,(R u1 Z211 1)⟩,⟨(R u88 Z1162 88),Z4634,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5306 u84 84),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u113 Z2940 113),Z6845,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3998,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1366 u31 31),(R Z4811 u124 124),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u106 Z2380 106),Z5537,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3164 127),(R (R Z7216 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4222 u84 84),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1734 u42 42),Z5096,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2575 113),(R Z5661 u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,(R (R Z7380 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),(R u1 Z39 1)⟩,⟨Z972,Z4522,Z972,Z972⟩,⟨Z1944,(R Z5234 u84 84),Z1944,Z1944⟩,⟨(R u86 Z2794 86),Z5813,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z262,Z3813,(R (R Z7831 u40 40) u104 104),Z262⟩,⟨Z1254,Z4694,Z1254,Z1254⟩,⟨(R (R Z2237 u108 108) u111 111),Z5434,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z2988 u42 42),Z6914,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u10 Z476 10),(R Z4042 u124 124),(R u10 Z476 10),(R u10 Z476 10)⟩,⟨Z1399,Z4834,Z1399,Z1399⟩,⟨Z2454,(R Z5557 u124 124),Z2454,Z2454⟩,⟨Z3211,(R (R Z7242 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R Z4250 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,Z5116,Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z5714,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7455,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),(R u1 Z90 1)⟩,⟨Z1038,(R Z4548 u124 124),Z1038,Z1038⟩,⟨(R Z1976 u104 104),(R Z5260 u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2837 127),Z5865,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z293 86),Z3849,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1290,(R Z4751 u84 84),Z1290,Z1290⟩,⟨(R Z2319 u47 47),Z5473,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3025 63),(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4154,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z4866 u124 124),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2526 113),(R Z5584 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7272 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4362 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z1826 44),Z5147,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2668,Z5739,Z2668,Z2668⟩,⟨Z3455,(R (R Z7587 u30 30) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R (R Z7750 u40 40) u104 104),Z141⟩,⟨(R u86 Z1109 86),(R Z4582 u124 124),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2083,(R Z5280 u84 84),Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6768 u30 30) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1336 u94 94),(R Z4775 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2348,Z5510,Z2348,Z2348⟩,⟨(R u44 Z3091 44),(R (R Z7016 u40 40) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4194 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R Z5062 u84 84),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R u49 Z2543 49),(R Z5623 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R (R Z7332 u30 30) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4411,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5179,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2713 49),Z5756,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3506,(R (R Z7634 u30 30) u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7672 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z934,Z4494,Z934,Z934⟩,⟨Z1922,(R Z5221 u84 84),Z1922,Z1922⟩,⟨(R Z2776 u22 22),Z5787,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R (R Z7800 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4644 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z5310 u84 84) u124 124),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u113 Z2952 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4009,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1375,Z4815,Z1375,Z1375⟩,⟨Z2384,Z5541,Z2384,Z2384⟩,⟨Z3177,Z7221,Z3177,Z3177⟩⟩,⟨⟨Z706,(R Z4234 u84 84),Z706,Z706⟩,⟨(R u106 Z1749 106),Z5101,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2594,Z5668,Z2594,Z2594⟩,⟨Z3328,(R (R Z7412 u30 30) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3618,(R (R Z7703 u30 30) u94 94),(R u10 (R u1 Z43 1) 10)⟩,⟨Z979,Z4534,Z979,Z979⟩,⟨Z1957,(R Z5243 u84 84),Z1957,Z1957⟩,⟨(R u86 Z2798 86),(R Z5826 u124 124),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3823,Z7852,(R u86 Z276 86)⟩,⟨Z1264,Z4706,Z1264,Z1264⟩,⟨(R u44 Z2247 44),Z5454,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u106 Z2997 106),(R (R Z6935 u30 30) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R u10 Z484 10) u42 42),(R Z4122 u84 84),(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,⟨Z1407,Z4850,Z1407,Z1407⟩,⟨(R (R Z2503 u108 108) u111 111),Z5565,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3220,(R (R Z7247 u30 30) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),Z4322,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,(R Z5125 u124 124),Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z5719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R (R Z7473 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R (R Z7728 u30 30) u94 94),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),Z4552,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5265 u84 84),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u127 Z2847 127),(R Z5869 u124 124),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1297,Z4758,Z1297,Z1297⟩,⟨Z2328,Z5478,Z2328,Z2328⟩,⟨(R u127 Z3056 127),(R (R Z6990 u30 30) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z4873,Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z5599,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),(R (R Z7277 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4374,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z1833 44),Z5153,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2673,Z5743,Z2673,Z2673⟩,⟨Z3462,(R (R Z7605 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3729,Z7757,(R Z163 u12 12)⟩,⟨(R u86 Z1121 86),Z4598,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2108 u42 42),(R Z5284 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2898 88),(R (R Z6807 u30 30) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z4780 u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2356,Z5517,Z2356,Z2356⟩,⟨(R u63 Z3126 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4199 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1652 88),(R Z5067 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2547 49),(R Z5641 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R (R Z7344 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z878,Z4422,Z878,Z878⟩,⟨Z1885,(R Z5185 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z5760,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3514,(R (R Z7640 u30 30) u94 94),Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7649,(R u1 Z9 1)⟩,⟨Z888,Z4454,Z888,Z888⟩,⟨Z1900,Z5191,Z1900,Z1900⟩,⟨(R u113 Z2744 113),Z5775,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3739,Z7770,(R u76 Z178 76)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4608,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u106 Z2116 106),(R Z5299 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2914 49),(R (R Z6829 u30 30) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3907 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1349,Z4803,Z1349,Z1349⟩,⟨Z2364,Z5528,Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R (R Z7177 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4210 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z5651,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R Z3316 u124 124),(R (R Z7350 u30 30) u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),(R u65 Z31 65)⟩,⟨Z960,Z4513,Z960,Z960⟩,⟨Z1931,(R Z5226 u84 84),Z1931,Z1931⟩,⟨(R u86 Z2783 86),Z5803,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3792,Z7817,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4679,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u44 Z2193 44),Z5422,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2961,(R (R Z6867 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u95 95),Z4822,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2389,(R Z5549 u124 124),Z2389,Z2389⟩,⟨(R Z3199 u30 30),Z7234,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4240 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1761,Z5107,Z1761,Z1761⟩,⟨(R u49 Z2609 49),(R Z5703 u124 124),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,(R (R Z7436 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R (R Z7709 u30 30) u94 94),(R u65 Z65 65)⟩,⟨Z990,Z4541,Z990,Z990⟩,⟨Z1968,(R Z5248 u84 84),Z1968,Z1968⟩,⟨(R u63 Z2811 63),(R Z5855 u124 124),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3830,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1280,Z4718,Z1280,Z1280⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),(R Z5462 u124 124),(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨(R u106 Z3010 106),(R (R Z6971 u30 30) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z530 15),Z4142,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1426 76),Z4856,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2511 49),Z5577,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3228 u94 94),Z7256,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4338,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1814,Z5139,Z1814,Z1814⟩,⟨Z2658,Z5724,Z2658,Z2658⟩,⟨Z3415,(R (R Z7578 u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z7733,(R u65 Z118 65)⟩,⟨(R u86 Z1059 86),Z4568,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2016,(R Z5271 u84 84),Z2016,Z2016⟩,⟨Z2859,Z6715,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u10 Z1308 10),(R Z4766 u124 124),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2339,Z5496,Z2339,Z2339⟩,⟨(R Z3068 u124 124),Z6998,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4176,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z4896 u124 124),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),Z5608,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z7291,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4400,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1848,Z5159,Z1848,Z1848⟩,⟨(R Z2696 u84 84),(R Z5748 u124 124),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3489,(R (R Z7615 u40 40) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R (R Z7660 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R Z914 u84 84),Z4466,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1907,(R Z5211 u84 84),Z1907,Z1907⟩,⟨Z2755,Z5780,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3759,(R (R Z7780 u40 40) u104 104),Z194⟩,⟨(R u88 Z1156 88),Z4618,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2168 106),(R Z5303 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2927 49),(R (R Z6838 u30 30) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z3982 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1356,Z4808,Z1356,Z1356⟩,⟨Z2377,Z5533,Z2377,Z2377⟩,⟨(R u127 Z3154 127),Z7189,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4215 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5092,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z5658,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,(R (R Z7363 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R (R Z7695 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z4518,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1941,(R Z5231 u84 84),Z1941,Z1941⟩,⟨Z2790,Z5810,Z2790,Z2790⟩⟩,⟨⟨Z249,Z3800,(R (R Z7828 u40 40) u104 104),Z249⟩,⟨Z1236,(R Z4686 u124 124),Z1236,Z1236⟩,⟨Z2209,Z5428,Z2209,Z2209⟩,⟨Z2976,Z6907,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z4829,Z1395,Z1395⟩,⟨(R u106 Z2393 106),Z5554,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3203 u30 30),(R (R Z7239 u30 30) u94 94),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4247 u84 84) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z5112,Z1783,Z1783⟩,⟨(R u113 Z2622 113),Z5711,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R (R Z7441 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3642,(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),(R Z87 u74 74)⟩,⟨(R Z996 u24 24),(R Z4545 u124 124),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1973 u104 104),(R (R Z5256 u84 84) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2824 63),(R Z5860 u124 124),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3842,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1286,Z4726,Z1286,Z1286⟩,⟨Z2300,Z5469,Z2300,Z2300⟩,⟨(R u63 Z3019 63),Z6980,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4150,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,Z4863,Z1464,Z1464⟩,⟨(R u49 Z2522 49),Z5581,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3237 63),Z7264,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4354,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1820 44),Z5144,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2665,Z5729,Z2665,Z2665⟩,⟨Z3430,(R (R Z7584 u30 30) u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7742,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4577,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5275 u84 84) u124 124),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6751,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1323,(R Z4772 u84 84),Z1323,Z1323⟩,⟨(R Z2344 u111 111),Z5505,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3086,(R (R Z7009 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z618,Z4186,Z618,Z618⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R Z5059 u84 84),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2540 113),Z5617,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4407,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5163 u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2700,(R Z5752 u124 124),Z2700,Z2700⟩,⟨Z3496,Z7627,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R (R Z7669 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z924,Z4480,Z924,Z924⟩,⟨Z1918,(R Z5217 u84 84),Z1918,Z1918⟩,⟨Z2767,(R Z5784 u124 124),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z213 1),Z3763,Z7796,(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),Z4636,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z5307 u84 84),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u113 Z2943 113),Z6846,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4002,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1369,Z4812,Z1369,Z1369⟩,⟨(R u106 Z2381 106),Z5538,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3165 127),Z7218,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4223 u84 84),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1735,Z5098,Z1735,Z1735⟩,⟨(R u113 Z2576 113),Z5662,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,(R (R Z7381 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3615,(R (R Z7699 u30 30) u94 94),(R u10 (R u1 Z40 1) 10)⟩,⟨Z973,Z4524,Z973,Z973⟩,⟨(R Z1950 u40 40),(R Z5236 u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u86 Z2795 86),(R Z5814 u124 124),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3814,(R (R Z7832 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1259,Z4696,Z1259,Z1259⟩,⟨(R (R Z2238 u108 108) u111 111),Z5439,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z2989 u42 42),(R (R Z6921 u30 30) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R (R u10 Z481 10) u12 12) u42 42),(R Z4044 u124 124),(R (R (R u10 Z481 10) u12 12) u42 42),(R (R (R u10 Z481 10) u12 12) u42 42)⟩,⟨Z1401,Z4839,Z1401,Z1401⟩,⟨(R (R Z2478 u40 40) u47 47),Z5558,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3214,(R (R Z7244 u30 30) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),(R Z4251 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1796,Z5117,Z1796,Z1796⟩,⟨(R u113 Z2633 113),(R Z5715 u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,Z7462,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R (R Z7720 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),Z4549,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1977,(R Z5262 u84 84),Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z5866 u124 124),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨(R u10 Z1291 10),Z4753,(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R Z2321 u47 47),Z5475,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3031 63),(R (R Z6986 u30 30) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4155,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1470 u30 30) u31 31),Z4867,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2527 113),Z5585,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R (R Z7274 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4364 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u44 Z1827 44),Z5148,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2670,Z5740,Z2670,Z2670⟩,⟨Z3456,(R (R Z7590 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z147,Z3704,(R (R Z7751 u40 40) u104 104),Z147⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4584 u124 124),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2095,(R Z5281 u84 84),Z2095,Z2095⟩,⟨Z2886,(R (R Z6772 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z4776 u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2350,Z5511,Z2350,Z2350⟩,⟨Z3093,(R (R Z7018 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),(R Z4195 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5063 u84 84),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 Z2544 49),Z5628,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4414 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5181 u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2719 49),Z5757,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3508,(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7682,(R u65 Z27 65)⟩,⟨Z935,Z4498,Z935,Z935⟩,⟨Z1923,(R Z5222 u84 84),Z1923,Z1923⟩,⟨(R Z2777 u22 22),(R Z5788 u124 124),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R (R Z7801 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4646,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5311 u84 84),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u113 Z2953 113),Z6861,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4011,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1376,Z4816,Z1376,Z1376⟩,⟨(R u106 Z2385 106),Z5542,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3182,Z7224,Z3182,Z3182⟩⟩,⟨⟨Z712,(R Z4235 u84 84),Z712,Z712⟩,⟨(R u106 Z1752 106),Z5102,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2595 49),Z5669,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3335,(R (R Z7416 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3619,(R (R Z7704 u30 30) u94 94),(R u10 (R u1 Z44 1) 10)⟩,⟨Z980,Z4536,Z980,Z980⟩,⟨Z1958,(R Z5244 u84 84),Z1958,Z1958⟩,⟨(R u86 Z2799 86),(R Z5833 u124 124),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z277,Z3826,Z277,Z277⟩,⟨Z1265,Z4710,Z1265,Z1265⟩,⟨(R u44 Z2248 44),Z5455,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2998,(R (R Z6939 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R (R (R u10 Z485 10) u12 12) u42 42),(R Z4123 u84 84),(R (R (R u10 Z485 10) u12 12) u42 42),(R (R (R u10 Z485 10) u12 12) u42 42)⟩,⟨Z1409,Z4851,Z1409,Z1409⟩,⟨(R (R Z2504 u104 104) u111 111),Z5572,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3224,Z7249,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4326,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,Z5128,Z1800,Z1800⟩,⟨Z2645,Z5720,Z2645,Z2645⟩,⟨Z3397,(R (R Z7567 u30 30) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z113,Z3665,(R (R Z7729 u30 30) u94 94),Z113⟩,⟨(R u86 Z1052 86),Z4554,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5266 u84 84) u124 124),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2849 127),Z5870,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u10 Z1298 10),Z4759,(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨Z2329,(R Z5479 u124 124),Z2329,Z2329⟩,⟨(R u127 Z3057 127),(R (R Z6991 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4168,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1492,(R Z4874 u124 124),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z5604,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z7281,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4385,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1834,Z5154,Z1834,Z1834⟩,⟨Z2679,Z5744,Z2679,Z2679⟩,⟨Z3464,Z7606,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3733,Z7763,(R Z165 u12 12)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4600,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u106 Z2110 106),(R Z5286 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u88 Z2900 88),(R (R Z6811 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨Z1341,(R Z4781 u84 84),Z1341,Z1341⟩,⟨Z2357,Z5518,Z2357,Z2357⟩,⟨(R u63 Z3127 63),Z7025,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4201 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5068 u84 84),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),(R Z5645 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),(R (R Z7345 u30 30) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z879,Z4426,Z879,Z879⟩,⟨Z1886,Z5186,Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z5764,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3515,(R (R Z7642 u30 30) u94 94),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z7650,(R u1 Z12 1)⟩,⟨(R Z889 u22 22),Z4458,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1901,(R Z5192 u124 124),Z1901,Z1901⟩,⟨(R u113 Z2745 113),Z5776,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3741,Z7774,(R u76 Z182 76)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4612,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u106 Z2119 106),(R Z5300 u84 84),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u49 Z2917 49),(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3927,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1350,Z4804,Z1350,Z1350⟩,⟨Z2368,Z5529,Z2368,Z2368⟩,⟨(R u127 Z3151 127),(R (R Z7181 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4211 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z5653,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R (R Z7351 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7691 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z961,Z4514,Z961,Z961⟩,⟨Z1932,(R Z5227 u84 84),Z1932,Z1932⟩,⟨Z2787,Z5804,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R (R Z7821 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1228 88),Z4680,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2198 44),Z5423,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2965,(R (R Z6868 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u95 95),Z4823,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2390,Z5550,Z2390,Z2390⟩,⟨(R Z3200 u30 30),Z7235,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4242 u84 84),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1765,Z5109,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z5706,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R (R Z7710 u30 30) u94 94),(R u65 Z67 65)⟩,⟨(R Z991 u24 24),Z4542,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1969,(R Z5249 u84 84),Z1969,Z1969⟩,⟨(R u63 Z2814 63),Z5857,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3831,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1282,Z4720,Z1282,Z1282⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z5463,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨(R u106 Z3011 106),Z6972,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4146,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1432 76),(R Z4857 u124 124),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2514 49),Z5578,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3229 u94 94),(R (R Z7258 u40 40) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z758,Z4346,Z758,Z758⟩,⟨Z1815,Z5140,Z1815,Z1815⟩,⟨Z2660,Z5726,Z2660,Z2660⟩,⟨Z3417,(R (R Z7579 u30 30) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R (R Z7734 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1063,Z4572,Z1063,Z1063⟩,⟨Z2022,(R Z5272 u84 84),Z2022,Z2022⟩,⟨Z2860,(R (R Z6720 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1310 u30 30),(R Z4769 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2340,(R Z5497 u124 124),Z2340,Z2340⟩,⟨Z3073,Z7000,Z3073,Z3073⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4178,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z4899 u124 124),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z5613,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z7292,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z811,Z4402,Z811,Z811⟩,⟨Z1854,Z5160,Z1854,Z1854⟩,⟨(R (R Z2697 u84 84) u124 124),Z5749,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3491,(R (R Z7616 u40 40) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,Z7663,(R u65 Z20 65)⟩,⟨Z917,Z4470,Z917,Z917⟩,⟨Z1911,(R Z5212 u84 84),Z1911,Z1911⟩,⟨Z2761,(R Z5781 u124 124),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R (R Z7781 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z4620,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2170 106),(R Z5304 u84 84),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2932 49),Z6839,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3990,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1363 u31 31),Z4809,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2378,Z5534,Z2378,Z2378⟩,⟨(R u127 Z3162 127),(R (R Z7191 u30 30) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R Z4218 u84 84),Z669,Z669⟩,⟨Z1712,Z5093,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z5659,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R (R Z7377 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3596,(R (R Z7696 u30 30) u94 94),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z966 u84 84),Z4519,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,(R Z5232 u84 84),Z1942,Z1942⟩,⟨(R u86 Z2792 86),Z5811,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z256,Z3810,(R (R Z7829 u40 40) u104 104),Z256⟩,⟨Z1247,(R Z4688 u124 124),Z1247,Z1247⟩,⟨Z2229,(R Z5429 u124 124),Z2229,Z2229⟩,⟨Z2978,Z6909,Z2978,Z2978⟩⟩,⟨⟨(R Z455 u74 74),Z4036,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1396,Z4832,Z1396,Z1396⟩,⟨Z2394,Z5555,Z2394,Z2394⟩,⟨Z3208,(R (R Z7240 u30 30) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4248 u84 84) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1785,(R Z5113 u124 124),Z1785,Z1785⟩,⟨(R u113 Z2623 113),Z5712,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,(R (R Z7442 u30 30) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104),Z88⟩,⟨Z1023,(R Z4546 u124 124),Z1023,Z1023⟩,⟨(R Z1974 u104 104),(R Z5258 u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2826 63),(R Z5862 u124 124),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z291,Z3847,Z291,Z291⟩,⟨Z1287,(R Z4730 u124 124),Z1287,Z1287⟩,⟨(R Z2317 u47 47),Z5470,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3023 63),(R (R Z6982 u30 30) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4152,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,Z4864,Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R Z5582 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),(R (R Z7265 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4356,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,Z5145,Z1821,Z1821⟩,⟨Z2666,(R Z5730 u124 124),Z2666,Z2666⟩,⟨Z3451,(R (R Z7585 u30 30) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7747,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4579,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5276 u84 84),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6754,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1329,(R Z4773 u84 84),Z1329,Z1329⟩,⟨(R Z2345 u111 111),(R Z5506 u124 124),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u44 Z3087 44),Z7010,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R Z5060 u84 84),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,⟨Z2541,Z5621,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R (R Z7321 u30 30) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4409,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1867 u104 104),Z5164,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2706 49),Z5753,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z7631,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R (R Z7670 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z925,Z4482,Z925,Z925⟩,⟨Z1919,(R Z5218 u84 84),Z1919,Z1919⟩,⟨Z2770,Z5785,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R (R Z7797 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1167,Z4638,Z1167,Z1167⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z5308 u84 84) u124 124),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u113 Z2946 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,⟨Z1370,Z4813,Z1370,Z1370⟩,⟨Z2382,Z5539,Z2382,Z2382⟩,⟨(R u127 Z3166 127),Z7219,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4230 u84 84),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1736 u42 42),Z5099,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2577 113),Z5663,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3326,(R (R Z7382 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R Z7701 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z974,Z4530,Z974,Z974⟩,⟨Z1955,(R Z5237 u84 84),Z1955,Z1955⟩,⟨Z2796,Z5815,Z2796,Z2796⟩⟩,⟨⟨(R Z270 u22 22),Z3816,Z7842,(R Z270 u22 22)⟩,⟨Z1260,Z4698,Z1260,Z1260⟩,⟨(R (R Z2240 u108 108) u111 111),Z5442,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z2990 u42 42),(R (R Z6925 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R (R u10 Z482 10) u12 12) u42 42),Z4046,(R (R (R u10 Z482 10) u12 12) u42 42),(R (R (R u10 Z482 10) u12 12) u42 42)⟩,⟨Z1403,Z4844,Z1403,Z1403⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5562,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨Z3215,(R (R Z7245 u30 30) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4314,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1797,Z5118,Z1797,Z1797⟩,⟨(R u113 Z2634 113),Z5716,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,(R (R Z7471 u40 40) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,(R (R Z7722 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),Z4550,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1989,(R Z5263 u84 84),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z5867,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1292,Z4754,Z1292,Z1292⟩,⟨Z2326,Z5476,Z2326,Z2326⟩,⟨(R u63 Z3036 63),(R (R Z6988 u30 30) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4156,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1471 u30 30) u31 31),Z4870,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2528 113),(R Z5586 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),(R (R Z7275 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4366,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z5151,Z1828,Z1828⟩,⟨Z2671,(R Z5741 u124 124),Z2671,Z2671⟩,⟨Z3458,(R (R Z7598 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z153,Z3706,(R (R Z7752 u40 40) u104 104),Z153⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4588,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2096,(R Z5282 u84 84),Z2096,Z2096⟩,⟨(R u88 Z2889 88),(R (R Z6782 u30 30) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1338 u74 74),(R Z4778 u84 84),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2351,Z5512,Z2351,Z2351⟩,⟨Z3124,(R (R Z7019 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),(R Z4197 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1649 88),(R Z5064 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2545 49),Z5639,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z7339,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4416 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5183,Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z5758,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,(R (R Z7637 u30 30) u94 94),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7683,(R u65 Z28 65)⟩,⟨Z937,Z4502,Z937,Z937⟩,⟨Z1924,(R Z5223 u84 84),Z1924,Z1924⟩,⟨(R Z2778 u22 22),Z5790,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R (R Z7802 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4676,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,(R (R Z5312 u84 84) u124 124),Z2189,Z2189⟩,⟨(R u113 Z2955 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4014,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1382,Z4817,Z1382,Z1382⟩,⟨(R u106 Z2386 106),Z5545,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3188,(R (R Z7227 u30 30) u94 94),Z3188,Z3188⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4237 u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u106 Z1753 106),Z5104,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2597 49),Z5694,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3341,(R (R Z7427 u40 40) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),(R u1 Z45 1)⟩,⟨Z984,Z4538,Z984,Z984⟩,⟨Z1959,(R (R Z5245 u84 84) u124 124),Z1959,Z1959⟩,⟨Z2800,Z5834,Z2800,Z2800⟩⟩,⟨⟨(R u86 Z281 86),Z3827,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1267,Z4712,Z1267,Z1267⟩,⟨(R u44 Z2250 44),Z5458,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u106 Z3001 106),Z6959,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,⟨Z1412,Z4853,Z1412,Z1412⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z5573,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨(R Z3225 u94 94),(R (R Z7250 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4328,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5135,Z1808,Z1808⟩,⟨Z2647,Z5721,Z2647,Z2647⟩,⟨Z3399,(R (R Z7571 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R (R Z7730 u30 30) u94 94),(R u65 Z115 65)⟩,⟨(R u86 Z1053 86),Z4556,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5267 u84 84),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2850 127),(R Z5871 u124 124),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3862,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u10 Z1302 10),Z4763,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2330,Z5482,Z2330,Z2330⟩,⟨(R u127 Z3061 127),Z6992,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4170,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1493,Z4889,Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z5605,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7282,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4387,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u44 Z1838 44),(R Z5155 u124 124),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2685,(R Z5745 u124 124),Z2685,Z2685⟩,⟨Z3465,Z7611,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3735,Z7766,(R Z167 u12 12)⟩,⟨Z1129,Z4602,Z1129,Z1129⟩,⟨(R u106 Z2112 106),(R Z5288 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u88 Z2903 88),Z6819,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3886,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,(R (R Z4782 u84 84) u124 124),Z1343,Z1343⟩,⟨Z2358,(R Z5519 u124 124),Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z7031,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4202 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z5647,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4428,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1894,(R Z5188 u124 124),Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z5765,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,Z7644,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37523 ok37523)
