import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s25117 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440975) (lf 90117) (lf 90117)) (node (lf 1826959) (lf 9150503874056812068880) (lf 1826959) (lf 1826959)) (node (lf 99740291233316286277107722) (lf 122604942622732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503777959) (lf 7231871364596804927524) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869319544422404) (lf 89619861536784) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142112669538808283150) (lf 1135024762163740696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434569) (lf 972885278027612228) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980582643) (lf 828755795293700138) (lf 16980582643) (lf 16980582643))) (node (node (lf 10035389081661512712200) (lf 107214866432040) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135802102669479) (lf 1080977167783411752) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 6789167505832317108232) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598973) (lf 111057922818122) (lf 16980598973) (lf 16980598973))) (node (node (lf 6107144219) (lf 981896882039767116) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 8265123239698251857992) (lf 1597507) (lf 1597507)) (node (lf 123709890977997) (lf 882782498147827724) (lf 123709890977997) (lf 123709890977997)) (lf 3522833))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 327704) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 81371108990996) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 7969822192339821985828) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 13624254603) (lf 13624254603)) (node (lf 1974417) (lf 117658213859356) (lf 1974417) (lf 1974417)) (node (lf 1728595) (lf 118753631862864) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 990889780731052082) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 13423108168) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 123157516910646) (lf 66524279021593) (lf 66524279021593)) (node (lf 136904298930391) (lf 7969840191345168711688) (lf 136904298930391) (lf 136904298930391)) (lf 2105595)) (node (node (lf 51131384569869) (lf 1008923977362178134) (lf 51131384569869) (lf 51131384569869)) (node (lf 918844288368394372) (lf 9298167931624653324364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1826911) (lf 6936714443421567451156) (lf 1826911) (lf 1826911)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 98967120789636) (lf 16107044888) (lf 98967120789636) (lf 98967120789636)) (node (lf 59929625468997) (lf 1004418176765280294) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 7969939285930133831716) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787531) (lf 117660831105048) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286643) (lf 8855401011470265925660) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241853509) (lf 5460866824533992112136) (lf 6241853509) (lf 6241853509)) (node (lf 16712130777) (lf 945857082321141816) (lf 16712130777) (lf 16712130777))) (node (node (lf 810733704834072708) (lf 16913031292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001394393259) (lf 136353267253326) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 74774039101448) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8657969249)) (node (node (lf 121508719763613) (lf 819734300642705424) (lf 121508719763613) (lf 121508719763613)) (node (lf 7896134315035445444742) (lf 8855446081551400173658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345474265) (lf 828743700665794580) (lf 141302345474265) (lf 141302345474265)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 981894675969933336) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 1004406083345154104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 7453331373773036159014) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956875) (lf 927848736091652124) (lf 9731956875) (lf 9731956875)) (node (lf 12685090997) (lf 16643981352) (lf 12685090997) (lf 12685090997)) (node (lf 135804250415303) (lf 6125057697579801018376) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599019) (lf 7969885260326791331908) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 1008913531129298998) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399665309) (lf 8265060178308352278580) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725987057755) (lf 6789149493632830849036) (lf 68725987057755) (lf 68725987057755)) (lf 3293443)) (node (node (lf 221199) (lf 112159850332176) (lf 221199) (lf 221199)) (node (lf 12101460473106039078920) (lf 1004418174752014344) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1990851) (lf 7748524305053594992660) (lf 1990851) (lf 1990851)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 8855364976076177129488) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 1004400583371014164) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712081609) (lf 747687705345048612) (lf 16712081609) (lf 16712081609))) (node (node (lf 900799099506311300) (lf 10939924496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1117024657037197336) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434513) (lf 107759388057668) (lf 62127843434513) (lf 62127843434513)) (node (lf 16913465586) (lf 7969876238833885413418) (lf 16913465586) (lf 16913465586))) (node (node (lf 10805715085) (lf 117658683621416) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685179542) (lf 1080987063388209192) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426882073) (lf 6789203534629336137736) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606779068) (lf 972888577434910794) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550643867) (lf 1080976073842098252) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 8265069198701746569292) (lf 680003) (lf 680003)) (node (lf 121510733389981) (lf 909804095912099852) (lf 121510733389981) (lf 121510733389981)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 117653515862040) (lf 1351843) (lf 1351843)) (node (lf 51132458688581) (lf 1004403882979688484) (lf 51132458688581) (lf 51132458688581)) (node (lf 1126030764498567338) (lf 7969840206738331500580) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624369291) (lf 10939072536) (lf 13624369291) (lf 13624369291)) (node (lf 32439150206995) (lf 136349911810076) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222074355730) (lf 972892974609006674) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 846777890384609336) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 13825761358) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 123158724870216) (lf 16711622837) (lf 16711622837)) (node (lf 123159866687688) (lf 882780299124572168) (lf 123159866687688) (lf 123159866687688)) (lf 2056439)) (node (node (lf 85837127663780156267462668) (lf 1008926174237950042) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 9298122896727891165262) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 6936723450620822208532) (lf 778319) (lf 778319)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 25841275035655) (lf 819754091852234776) (lf 25841275035655) (lf 25841275035655)) (node (lf 121509793849541) (lf 972870984376451114) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 6936741474914936373286) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479093893) (lf 136350381572120) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661834773) (lf 9298167905236374257692) (lf 33538661834773) (lf 33538661834773)) (node (lf 1531274456747098132) (lf 7231754255613330292744) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 2040025) (lf 945857084065988664) (lf 2040025) (lf 2040025))) (node (node (lf 810733704834072708) (lf 963877534318641198) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126003273486450842) (lf 123159932829786) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003542139083) (lf 972852293551194120) (lf 138003542139083) (lf 138003542139083)) (lf 2105597)) (node (node (lf 121508719730829) (lf 8043483056850111528976) (lf 121508719730829) (lf 121508719730829)) (node (lf 1646665) (lf 9150666047623862812768) (lf 1646665) (lf 1646665)) (node (lf 1153045214564941984) (lf 828743702544842772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326259))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 927853678659469336) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717199) (lf 122607895183416) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105585) (lf 882796791798988838) (lf 2105585) (lf 2105585))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 11745222795) (lf 11745222795)) (node (lf 12685058197) (lf 918833285130780712) (lf 12685058197) (lf 12685058197)) (node (lf 135804116066455) (lf 7969732104954111623176) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 909834884116725828) (lf 16846315707) (lf 16846315707))) (node (node (lf 48932092846101) (lf 963877535123947578) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091061) (lf 8265060179407863906358) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 747674511205515276) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 516119) (lf 131951059927056) (lf 516119) (lf 516119)) (node (lf 14564270279) (lf 122604674187272) (lf 14564270279) (lf 14564270279)) (node (lf 7315693605) (lf 7969903248337021779988) (lf 7315693605) (lf 7315693605)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 1004410478975811604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16644882632) (lf 7969759141945038684196) (lf 16644882632) (lf 16644882632))) (node (node (lf 109960827576452) (lf 900809545336029200) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 1008892084880736284) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 1004423676470984774) (lf 62128917192781) (lf 62128917192781)) (node (lf 16913465524) (lf 7231952437086679138354) (lf 16913465524) (lf 16913465524))) (node (node (lf 3422724115) (lf 138549404860456) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 123156980039726) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901705) (lf 7305739390291907379208) (lf 8120901705) (lf 8120901705)) (node (lf 1056863) (lf 118754504278096) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 8043744298613848326220) (lf 1728707) (lf 1728707)) (node (lf 139103322218653) (lf 972854491232206860) (lf 139103322218653) (lf 139103322218653)) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 12214255640) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 1004411579561197604) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 882795694166409252) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 15944059559947) (lf 107214597963800) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619602099) (lf 8043699236229295472668) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970752647314) (lf 115455969452114) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 882806687403638840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004465171) (lf 14631329882) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064422427) (lf 119860458373196) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354476007624) (lf 882780301003620360) (lf 136354476007624) (lf 136354476007624)) (lf 2023647)) (node (node (lf 121506572230805) (lf 1135026965952036954) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 8855446074954330406990) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827023) (lf 6936741465019331723284) (lf 1827023) (lf 1827023)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360903) (lf 1008905279020367896) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960038027460) (lf 1004411580500721714) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911023) (lf 801731998506172454) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095555379338) (lf 10940022812) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638464533) (lf 12482723880) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 6051198663690790535176) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249018041) (lf 909830484191166524) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 1080971124630487086) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 138553498501216) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675210) (lf 7453151215494289850380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17248952545)) (node (node (lf 8117414157133615939724) (lf 918813493921382416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852103) (lf 1004392885984198664) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 846758099175309332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 963883575726948376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998050958) (lf 122607895412792) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056435) (lf 7969885243834116915238) (lf 2056435) (lf 2056435))) (node (node (lf 13892968591) (lf 327715) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 981894675969933352) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 6567788562548890320904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 7969939303522319876164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 918844288233209928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516151) (lf 8265060189303468556360) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 7231952416195958210572) (lf 8389402717) (lf 8389402717)) (lf 3178765)) (node (node (lf 1319063) (lf 7600959357463881646096) (lf 1319063) (lf 1319063)) (node (lf 13490495625) (lf 1004403881369075724) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 990873288056635412) (lf 1958119) (lf 1958119)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1319057) (lf 9150593946049359642640) (lf 1319057) (lf 1319057)) (node (lf 8634004080183119200394) (lf 972858889748545556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 7969795170742057713700) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 927848735286345744) (lf 5033517067) (lf 5033517067)) (node (lf 1071952929991475342) (lf 102265050841116) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 1004421477716131914) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 7969876243231931924530) (lf 8121147479) (lf 8121147479))) (node (node (lf 82814444134824463330082835) (lf 13087703092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136281) (lf 123157382692916) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287234073) (lf 7969822176946659196936) (lf 53332287234073) (lf 53332287234073)) (lf 974959)) (node (node (lf 1286173) (lf 1117005970372755534) (lf 1286173) (lf 1286173)) (node (lf 5167947781) (lf 8265123241897275113548) (lf 5167947781) (lf 5167947781)) (node (lf 1135030266232520860) (lf 8117540246923703418892) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 13825064984) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 1004423674189283364) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314358860) (lf 7969903257133114802212) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9887797112474236461066) (lf 112161125400600) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061901273753084066) (lf 8265069172313467502620) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973368853) (lf 118754504335448) (lf 5973368853) (lf 5973368853)) (node (lf 1693419988264353848) (lf 891813886658396216) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3557007381) (lf 16107724912) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558541550665754) (lf 138552156323916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 7969903241739952013320) (lf 67626072694859) (lf 67626072694859)) (lf 8658067569)) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 88521223348365) (lf 88521223348365)) (node (lf 118210990497927) (lf 8855446079352376918102) (lf 118210990497927) (lf 118210990497927)) (node (lf 106389051217826615441096736) (lf 6936804515414115024916) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583015338118) (lf 1116992771199516696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 1004421476105519154) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946257) (lf 7969822193439333613606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3154255887) (lf 878301993364799516) (lf 3154255887) (lf 3154255887)) (node (lf 12416622771) (lf 14362001448) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215052822) (lf 666607517010395144) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 103361341423676) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 918841538581725238) (lf 14429642899) (lf 14429642899)) (node (lf 11658900734477227950108) (lf 8265123225404600696878) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9224371956382669815962) (lf 7231862344203410636812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3187075)) (node (node (lf 270359) (lf 95667175669776) (lf 270359) (lf 270359)) (node (lf 44535120437257) (lf 1004410478170505224) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 882786896194338836) (lf 1892515) (lf 1892515)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 981902372551442456) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1004421476776607804) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 972868786225610790) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 98966985670696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 1008918473160097832) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 747672310303211528) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227553852) (lf 972886377069412422) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 2105533) (lf 8265069196502723313736) (lf 2105533) (lf 2105533)) (node (lf 68725987057693) (lf 828739304498331660) (lf 68725987057693) (lf 68725987057693)) (lf 3375377)) (node (node (lf 1269903) (lf 8855337954478412857360) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 972854491702034444) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 8117540251321749930004) (lf 16040911047) (lf 16040911047)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 999887088542466190) (lf 7896134284241535614992) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 99740291233317385788735498) (lf 1004392886789505044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081639) (lf 747687703466000420) (lf 16712081639) (lf 16712081639))) (node (node (lf 110510650499207) (lf 107212047581200) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852390) (lf 1008926169741606936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523123217) (lf 1004421477313478724) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712097973) (lf 7969822195638356869162) (lf 16712097973) (lf 16712097973))) (node (node (lf 9731956877) (lf 109962102112296) (lf 9731956877) (lf 9731956877)) (node (lf 828762948696850582) (lf 1008923970718318632) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287348761) (lf 6936741458422261956616) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050845) (lf 7969939306820854759498) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107389979) (lf 1008918477656555596) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 9150566955237920948296) (lf 565315) (lf 565315)) (node (lf 139103322218715) (lf 7969876222341210996748) (lf 139103322218715) (lf 139103322218715)) (lf 3424531))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 98959536488472) (lf 319523) (lf 319523)) (node (lf 51132727140427) (lf 122605479493652) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250187) (lf 828752498637864996) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 11476787339) (lf 11476787339)) (node (lf 16107552912) (lf 119857237147676) (lf 16107552912) (lf 16107552912)) (node (lf 6107619411) (lf 122610042732624) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 97863783284786) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 136351656640566) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043081) (lf 8117414143935113560072) (lf 136903762043081) (lf 136903762043081)) (lf 2105591)) (node (node (lf 85837127537679366701088780) (lf 1080981571400237142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 918844288368394372) (lf 8043744299713359953998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 794719) (lf 738671708118220820) (lf 794719) (lf 794719)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 98967120789636) (lf 16643981336) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458639373) (lf 1004421475300212774) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 8117540260117842952228) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 119859854393368) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579237) (lf 9298122869240100470812) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241853461) (lf 6051162634893771505672) (lf 6241853461) (lf 6241853461)) (node (lf 16712130745) (lf 972878680488017976) (lf 16712130745) (lf 16712130745))) (node (node (lf 85771907383428) (lf 878301994572759086) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109979) (lf 119861129461846) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 7969939270536971042824) (lf 121510733439179) (lf 121510733439179)) (lf 17249050873)) (node (node (lf 103914386137229) (lf 963849490866044944) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 9150593986731289870426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564942040) (lf 7748461254658811691028) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 1008916274136809496) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1004410481391730744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200723024) (lf 846767994779959334) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731956871) (lf 963877533110681628) (lf 9731956871) (lf 9731956871)) (node (lf 12416622757) (lf 16912449576) (lf 12416622757) (lf 12416622757)) (node (lf 119311441649815) (lf 6789140484234552836104) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 909834882237677636) (lf 16980599003) (lf 16980599003))) (node (node (lf 48929945346069) (lf 1080971125167358006) (lf 48929945346069) (lf 48929945346069)) (node (lf 139100906021045) (lf 8855355988668131672116) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555816989) (lf 6936723446222775697420) (lf 53332555816989) (lf 53332555816989)) (lf 3318163)) (node (node (lf 516123) (lf 113259361976336) (lf 516123) (lf 516123)) (node (lf 119310502125765) (lf 972852292678778888) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 7969885233938512265236) (lf 1990819) (lf 1990819)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 9150512881256066826256) (lf 6509830173) (lf 6509830173)) (node (lf 129207314784459) (lf 1004403881905946644) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549855944) (lf 6789167521225479897124) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 900799099506311300) (lf 13087408144) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 10469310492) (lf 11745452175) (lf 11745452175)) (node (lf 53331750395977) (lf 122608700719172) (lf 53331750395977) (lf 53331750395977)) (node (lf 138555110080692) (lf 972870983906623530) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 10805715081) (lf 119857706909736) (lf 10805715081) (lf 10805715081)) (node (lf 1107986125593821334) (lf 1117015860944044072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 801715505831755784) (lf 6510288969) (lf 6510288969)) (node (lf 1056891) (lf 990902975944425546) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 1117004870861127756) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 8855365009061525962828) (lf 1614019) (lf 1614019)) (node (lf 139103053766813) (lf 7969903243938975268876) (lf 139103053766813) (lf 139103053766813)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 136347495235608) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1004406082002976804) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 882795692287361060) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 1335320) (lf 13624500363) (lf 13624500363)) (node (lf 63225878454323) (lf 138548935098396) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089990970954113218) (lf 1004421478253002834) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 8117414170323392626744) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475188) (lf 131954818023496) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354476007638) (lf 7748515291257270468616) (lf 136354476007638) (lf 136354476007638)) (lf 2056431)) (node (node (lf 85837127663781805736230924) (lf 1008926176385433690) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 8265123242996786741326) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843423) (lf 747678907372978196) (lf 1843423) (lf 1843423)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 56628003282983) (lf 918833285130780696) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 1004423674591936554) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 765703201487142950) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 136352529055768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 29140480991253) (lf 11677319208) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531274456746983444) (lf 630578719991365640) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 2039993) (lf 972878681830260792) (lf 2039993) (lf 2039993))) (node (node (lf 98966516703364) (lf 981891932828155950) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126003273486385306) (lf 138553095848026) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 121510733373595) (lf 6051198665889813790732) (lf 121510733373595) (lf 121510733373595)) (lf 17249018097)) (node (node (lf 6936696433977169445004) (lf 8264843985735028801552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453701) (lf 122610311200831) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564909216) (lf 7231970434992514236436) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 963882476215304216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 1004418177973239864) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 7969876236634862157862) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 13892706443) (lf 13892706443)) (node (lf 12148056213) (lf 918834384642424872) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061571270) (lf 8117306057544056471560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 972885277557784644) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846089) (lf 981891933633462330) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091037) (lf 8265123229802647207990) (lf 16980091037) (lf 16980091037)) (node (lf 51133398229021) (lf 765688907835981836) (lf 51133398229021) (lf 51133398229021)) (lf 3211529)) (node (node (lf 778263) (lf 136349106503696) (lf 778263) (lf 778263)) (node (lf 13490512009) (lf 666609717040283660) (lf 13490512009) (lf 13490512009)) (node (lf 6778560549) (lf 8117477200926966628372) (lf 6778560549) (lf 6778560549)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 9150566924451595370512) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 1004411578487455764) (lf 120410416439435) (lf 120410416439435)) (node (lf 16644964552) (lf 6789203550022498926628) (lf 16644964552) (lf 16644964552))) (node (node (lf 1138699) (lf 918823943845543952) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 95667980976156) (lf 16040452239) (lf 16040452239)) (node (lf 53331750395921) (lf 122609103142986) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 828760193340211250) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 11678277678) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 136351119769646) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973286937) (lf 7453313342881852227592) (lf 5973286937) (lf 5973286937)) (node (lf 1007735) (lf 120953527566416) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 1008919577168183374) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 8265105227498765598796) (lf 1613893) (lf 1613893)) (node (lf 139103053652125) (lf 990868890010124300) (lf 139103053652125) (lf 139103053652125)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 12482723864) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928551710733) (lf 122606553006116) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 891802891542118436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 15944059559941) (lf 107214866432024) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617462112403) (lf 8265060165114212745244) (lf 100617462112403) (lf 100617462112403)) (node (lf 8929206034056095482002) (lf 122609640243282) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 7748515317645549535288) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232299) (lf 123158993305676) (lf 67624059232299) (lf 67624059232299)) (node (lf 1794139) (lf 891787498379329544) (lf 1794139) (lf 1794139)) (lf 1958111)) (node (node (lf 103914386186381) (lf 1080987066810892384) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007486189767) (lf 9150593980134220103758) (lf 127007486189767) (lf 127007486189767)) (node (lf 1843297) (lf 6789203541226405904404) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 927841584031383576) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 1004413779524010034) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 7231952430489609371686) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095354028164) (lf 10469531676) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538661720085) (lf 13422362664) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 6789068426640514777096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16711884985) (lf 7969903270327254335548) (lf 16711884985) (lf 16711884985))) (node (node (lf 5838659603) (lf 918841538447507508) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191345281055680184474) (lf 666609716033650700) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105585)) (node (node (lf 8117414155484147122316) (lf 927820693310341136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 1004400582565707784) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 7748479269057321205780) (lf 1925351) (lf 1925351)) (lf 3359035))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053937981793255562) (lf 981897974504865816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998018190) (lf 882808887433527356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990867) (lf 972868784883367974) (lf 1990867) (lf 1990867))) (node (node (lf 7600842263877932630150) (lf 1335336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 1008916274136809512) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 6789149491433807593480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8117540277710028996676) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 963880284506996808) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516143) (lf 8855355999663247949896) (lf 516143) (lf 516143)) (node (lf 6510321693) (lf 828739302619283468) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 1319055) (lf 7896107262643771342864) (lf 1319055) (lf 1319055)) (node (lf 14564270217) (lf 882782499154460684) (lf 14564270217) (lf 14564270217)) (node (lf 2023655) (lf 81371108868116) (lf 2023655) (lf 2023655)) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 10469212184) (lf 15100813457) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 1004421474092253204) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266891) (lf 7231952429390097743908) (lf 8255266891) (lf 8255266891))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (node (lf 62127843385361) (lf 1004423676739420234) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 909824986633027634) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 31339638497305) (lf 131953475846196) (lf 31339638497305) (lf 31339638497305)) (node (lf 66526963769369) (lf 8117396129536604045320) (lf 66526963769369) (lf 66526963769369)) (lf 974943)) (node (node (lf 33537050976269) (lf 981902377450422358) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 9150566957436944203852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9298167940976811278492) (lf 972854492574449676) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 14362001432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625501773) (lf 1004400584578973734) (lf 59929625501773) (lf 59929625501773)) (node (lf 1957999) (lf 972867685371740196) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474035109892) (lf 112163272884248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 9150512887853136592924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241804357) (lf 122610042896472) (lf 6241804357) (lf 6241804357)) (node (lf 13872528070710259286072) (lf 7969885253729721565240) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 83417800140907063963435012) (lf 16644333688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 117661569302606) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 909801898767892488) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8658067553)) (node (node (lf 103914654638229) (lf 1117024662070427760) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 9150593984532266614870) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194929471084095537184) (lf 7231952420594004721684) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 918844280247222296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960037978252) (lf 1004423675128807474) (lf 120960037978252) (lf 120960037978252)) (node (lf 70926084186193) (lf 8117396146029278461990) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5301739535) (lf 878304192388087836) (lf 5301739535) (lf 5301739535)) (node (lf 12685058227) (lf 14630469672) (lf 12685058227) (lf 12685058227)) (node (lf 119311441748167) (lf 7748299118475156291592) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 8117540273311982485564) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 927848737836482614) (lf 12282159239) (lf 12282159239)) (node (lf 12685107381) (lf 7527091336166825705524) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 738667310071709708) (lf 1810525) (lf 1810525)) (lf 3219847)) (node (node (lf 270351) (lf 98965710602256) (lf 270351) (lf 270351)) (node (lf 48933166948361) (lf 891787499385962504) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 7748515297854340235284) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 1008923970718318616) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 891820484734795844) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315731) (lf 6936777505910978658346) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 107214463729704) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 1080976068271767592) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901719) (lf 7969741112153366380552) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227422780) (lf 945866977925791818) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1946378259) (lf 1117002671837872200) (lf 1946378259) (lf 1946378259)) (node (lf 1515681) (lf 8855365006862502707272) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 846753701128798220) (lf 8389369933) (lf 8389369933)) (lf 3440913)) (node (node (lf 1826971) (lf 7600977371862391160848) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 1004421473555382284) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 972858890620960788) (lf 16040911015) (lf 16040911015)) (lf 3293515))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1004393986301149204) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175128777) (lf 7969741127546529169444) (lf 16175128777) (lf 16175128777))) (node (node (lf 110510650499205) (lf 878287698908119056) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594852366) (lf 1080987063388209176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192783) (lf 990899676537126980) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980533429) (lf 7231970447087142141994) (lf 16980533429) (lf 16980533429))) (node (node (lf 9731956873) (lf 112161125400616) (lf 9731956873) (lf 9731956873)) (node (lf 1107986675685277862) (lf 1117010363385823272) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426882121) (lf 765686708812726280) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249050813) (lf 8117513259410799607882) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537361555) (lf 1008918479804039244) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 8855446071655795523656) (lf 581699) (lf 581699)) (node (lf 123709890977949) (lf 8117450174931155845132) (lf 123709890977949) (lf 123709890977949)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 100059182333976) (lf 352291) (lf 352291)) (node (lf 59928820162635) (lf 1004393987374891044) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 7453331372673524531236) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 1116999919636250640) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 122610311200848) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 8117540267814424346674) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 13691543628) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 112163608428616) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930377) (lf 7305793433487435923464) (lf 136904298930377) (lf 136904298930377)) (lf 2105583)) (node (node (lf 85837127663781805736280084) (lf 1117010366271782998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 109964384813188) (lf 8265105228598277226574) (lf 109964384813188) (lf 109964384813188)) (node (lf 778331) (lf 7969732111551181389844) (lf 778331) (lf 778331)) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 16912449560) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1004423674323501094) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 972867686713983012) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787525) (lf 123156241842200) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 8265123215508996046876) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973254165) (lf 6789032397843495747592) (lf 5973254165) (lf 5973254165)) (node (lf 2105593) (lf 101162318168120) (lf 2105593) (lf 2105593))) (node (node (lf 98966516703378) (lf 918841538044854318) (lf 98966516703378) (lf 98966516703378)) (node (lf 846779546229620890) (lf 123159664394326) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 138003542139091) (lf 8117513223126915891208) (lf 138003542139091) (lf 138003542139091)) (lf 17249050865)) (node (node (lf 121506572181645) (lf 85771570872336) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 9298167939321234718810) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764448) (lf 7969822183543728963604) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 1080973869248479256) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 1004411580903374904) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200706640) (lf 8117414160427787976742) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 11745239183) (lf 981891931620196380) (lf 11745239183) (lf 11745239183)) (node (lf 12416622741) (lf 918829986595848232) (lf 12416622741) (lf 12416622741)) (node (lf 135804116164807) (lf 6936714436824497684488) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 7969903274725300846660) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 918841538850160698) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 8043744285419708792884) (lf 139100906021021) (lf 139100906021021)) (node (lf 6241869901) (lf 7231871351402665394188) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 778267) (lf 117657408552976) (lf 778267) (lf 778267)) (node (lf 13490512069) (lf 1004421473286946824) (lf 13490512069) (lf 13490512069)) (node (lf 1089999768120737954) (lf 909808493958610964) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 8265105194513416765456) (lf 2214797329) (lf 2214797329)) (node (lf 120410282221707) (lf 1004406080929234964) (lf 120410282221707) (lf 120410282221707)) (node (lf 16644964582) (lf 6936741473815424745508) (lf 16644964582) (lf 16644964582))) (node (node (lf 109960357789828) (lf 878297594512916496) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 918820090991149084) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 1004418178912763974) (lf 62127843418185) (lf 62127843418185)) (node (lf 16644980916) (lf 93465736773674) (lf 16644980916) (lf 16644980916))) (node (node (lf 720655664502898824) (lf 123156241842216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 1135030259721961512) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 7969795155348894924808) (lf 8120967257) (lf 8120967257)) (node (lf 1056887) (lf 972892974139195472) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 1135019269370642508) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 9150512914241415659596) (lf 1630403) (lf 1630403)) (node (lf 139103322218701) (lf 8117477196528920117260) (lf 139103322218701) (lf 139103322218701)) (lf 3473689))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 11677319192) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 882795693293994020) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 7748515306650433257508) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 1597464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 7600959364060951412764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 981902380672499858) (lf 990907373118521426) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 846777892263657528) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 113263388508236) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 7969876220142187741192) (lf 136354006221000) (lf 136354006221000)) (lf 2056415)) (node (node (lf 86322065875085) (lf 1080983770423492698) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 9150566958536455831630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827035) (lf 7969741118750436147220) (lf 1827035) (lf 1827035)) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 963869282075574296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1004403883919212594) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 6789203551122010554406) (lf 16040943791) (lf 16040943791))) (node (node (lf 7526974222789667537028) (lf 107212853018652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538930286629) (lf 12080021544) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 7969624018563054534664) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 882808886426894396) (lf 16711884985) (lf 16711884985))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 131956428636256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138003407855819) (lf 6789068428839538032652) (lf 138003407855819) (lf 138003407855819)) (lf 17249018081)) (node (node (lf 8117288054694580748428) (lf 9664004112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166964805) (lf 1004379691844468744) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 7305757411287486660628) (lf 876645) (lf 876645)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 1008918473160097816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998051014) (lf 1004421476508172344) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 882796793678037030) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 1116999920441557020) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 1116992771199516712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 738665112927502344) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 990899676335702084) (lf 16846250171) (lf 16846250171))) (node (node (lf 84626873552489231146975240) (lf 1008913531397734458) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100905971869) (lf 7600977402648716738632) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725718605853) (lf 801717704855011340) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 86441664369572614215221262) (lf 7527082309176361648144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270277) (lf 1004384090159480844) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 945837291111841812) (lf 1892455) (lf 1892455)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 1319069) (lf 9298140877041540218896) (lf 1319069) (lf 1319069)) (node (lf 8634058124478226456770) (lf 1004413777510744084) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 6936777502612443775012) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 918841536031588368) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 98966515908636) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 1004418179181199434) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147507) (lf 846774591849726002) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422740499) (lf 13087653934) (lf 3422740499) (lf 3422740499)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 828737103596027912) (lf 8120901657) (lf 8120901657)) (node (lf 1007727) (lf 8117540285406610391122) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 14698373275) (lf 14698373275)) (node (lf 5167980613) (lf 9150548943038434689100) (lf 5167980613) (lf 5167980613)) (node (lf 1135030266232520908) (lf 76973062357004) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599102173218) (lf 13422362648) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 51132727140421) (lf 1004418176631062564) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788193594314408012) (lf 7969885242734605287460) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 42333143965709) (lf 109962102112280) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 7896134290838605381660) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241853523) (lf 990910671653404760) (lf 6241853523) (lf 6241853523)) (node (lf 1693423836756623448) (lf 7969876246530466807864) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 1946361877) (lf 15033983072) (lf 1946361877) (lf 1946361877)) (node (lf 32439015923739) (lf 131955086458956) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 7969885227341442498568) (lf 51133398278219) (lf 51133398278219)) (lf 1153058960071049438)) (node (node (lf 121506572230797) (lf 1080987068958376032) (lf 121506572230797) (lf 121506572230797)) (node (lf 113812943986823) (lf 8265123247394833252438) (lf 113812943986823) (lf 113812943986823)) (node (lf 53332555800657) (lf 801722102901522452) (lf 53332555800657) (lf 53332555800657)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 963870381587218456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713499443340) (lf 122607492530226) (lf 112713499443340) (lf 112713499443340)) (node (lf 8855513644349823500462) (lf 7453313359374526644262) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095555379332) (lf 13087506460) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103916265447603) (lf 13690830888) (lf 103916265447603) (lf 103916265447603)) (node (lf 103366625961301253300994070) (lf 6936642379230459625480) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 972880879511273532) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 1008913530995081268) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 9150503890549486485550) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 7969660049559096819724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105569)) (node (node (lf 8117414157133615890572) (lf 1008885487810969616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964745) (lf 1004403881100640264) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 7969840197942238478356) (lf 1990887) (lf 1990887)) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 1008919572671741976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 1004411581171810364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990835) (lf 91266713518118) (lf 1990835) (lf 1990835))) (node (node (lf 1187857) (lf 548904) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1080973869248479272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 6936723444023752441864) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 972885278900027460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107210760) (lf 981894680869027912) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548473) (lf 7896134315027861192776) (lf 1548473) (lf 1548473)) (node (lf 68725987057741) (lf 7969822179145682452492) (lf 68725987057741) (lf 68725987057741)) (lf 3293453)) (node (node (lf 1826977) (lf 8043681215233716191248) (lf 1826977) (lf 1826977)) (node (lf 972888033719779464) (lf 1004410478438940684) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892551) (lf 7969939277134040809492) (lf 1892551) (lf 1892551)) (lf 3162443)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1843361) (lf 927827290380009496) (lf 1843361) (lf 1843361)) (node (lf 8634058124478159274122) (lf 990873288258060308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 7453313358275015016484) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 981891930814890000) (lf 10403029131) (lf 10403029131)) (node (lf 1974447) (lf 112160655638556) (lf 1974447) (lf 1974447)) (node (lf 62128917192721) (lf 122609103372362) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 945853783786258482) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 12483584058) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 136351522422836) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426767385) (lf 828737105475076104) (lf 66526426767385) (lf 66526426767385)) (lf 909407)) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 8855446073854818779212) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135028616763637916) (lf 990868891083964428) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 12080947362) (lf 14630469656) (lf 12080947362) (lf 12080947362)) (node (lf 51132727140365) (lf 828753597277077542) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 990882084149657636) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474236461060) (lf 113262784528408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929061900174174208146) (lf 8043744272225569259548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241804309) (lf 120953527591004) (lf 6241804309) (lf 6241804309)) (node (lf 1693423836756377656) (lf 909828285167910968) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001394393267) (lf 123159127523406) (lf 138001394393267) (lf 138001394393267)) (node (lf 104575551798932480008470554) (lf 945830694042075144) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 8658034801)) (node (node (lf 121506840682645) (lf 702640708586242064) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151111) (lf 9298167937122211463254) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194929471084095471648) (lf 7305739396888977145876) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 927851479636181016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 97863783407666) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 828753598149492774) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239499) (lf 900827138327379996) (lf 3154239499) (lf 3154239499)) (node (lf 12148170917) (lf 15033172008) (lf 12148170917) (lf 12148170917)) (node (lf 135804250415315) (lf 7969660047360073564168) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255135803) (lf 972880880853516348) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 981891933365026870) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 8043681235024925491252) (lf 12685107357) (lf 12685107357)) (node (lf 6510321755) (lf 7969732107153134878732) (lf 6510321755) (lf 6510321755)) (lf 3227907)) (node (node (lf 778273) (lf 100065222246416) (lf 778273) (lf 778273)) (node (lf 48933703852041) (lf 1004413776705437704) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925315) (lf 7969876226739257507860) (lf 1925315) (lf 1925315)) (lf 3178821))) (node (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 1080981565829988376) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 945863680263340100) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 6936804527508742930474) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728588) (lf 100066497314856) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669491) (lf 981897974504865832) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 8117315064743311228936) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498287898684) (lf 972888576092667978) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1946378251) (lf 927853686511222860) (lf 1946378251) (lf 1946378251)) (node (lf 2105529) (lf 8265105225299742343240) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 7969840193544191967244) (lf 6241755165) (lf 6241755165)) (lf 3457297)) (node (node (lf 1237135) (lf 8265060158517142978576) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 1004423672578670604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 6789149506826970382372) (lf 16577781959) (lf 16577781959)) (lf 3359055))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 8265069165716397735952) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 1004396185324437524) (lf 129206509478091) (lf 129206509478091)) (node (lf 16711999689) (lf 8117315080136474017828) (lf 16711999689) (lf 16711999689))) (node (node (lf 79174032212100) (lf 89619861667856) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 1117015860944044056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412305) (lf 1004423676336767044) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980582581) (lf 882798990822244394) (lf 16980582581) (lf 16980582581))) (node (node (lf 9731940489) (lf 113260637044776) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277846) (lf 1008926169741606952) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 48934106505241) (lf 7969759126551875895304) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980353213) (lf 8117540281008563880010) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537361547) (lf 1080976071694614604) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 9150593976835685220424) (lf 614467) (lf 614467)) (node (lf 139103053766861) (lf 882782500026875916) (lf 139103053766861) (lf 139103053766861)) (lf 3375385))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 112155286634520) (lf 417827) (lf 417827)) (node (lf 44535388921869) (lf 1004400584444756004) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 846766895268331556) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 107212852920344) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 131951865233436) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 14966161488) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 7231970454783723536440) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 13691805772) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 113263120072776) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570696) (lf 7453367386077380771848) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2105567)) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112163408068740) (lf 9150548944137946316878) (lf 112163408068740) (lf 112163408068740)) (node (lf 778327) (lf 6789149498030877360148) (lf 778327) (lf 778327)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 963865983540641816) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468941) (lf 1004418177033715754) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 6789167522324991524902) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479126669) (lf 123158389325848) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241689621) (lf 6936606350433440595976) (lf 6241689621) (lf 6241689621)) (node (lf 17249018073) (lf 7969939296925250109496) (lf 17249018073) (lf 17249018073))) (node (node (lf 98966046916740) (lf 927848737299611694) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126003273486450858) (lf 136353804124246) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733439131) (lf 8117540244724680163336) (lf 121510733439131) (lf 121510733439131)) (lf 17249050849)) (node (node (lf 121508719730837) (lf 7895909104260166680592) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 9150666044325327929434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397716005191840) (lf 8117396136133673811988) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227955))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 1333096278779019272) (lf 1117002666804314136) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 113813078204559) (lf 1004413779926663224) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974511) (lf 846767996659007526) (lf 1974511) (lf 1974511))) (node (node (lf 13892722831) (lf 1008895937198424092) (lf 13892722831) (lf 13892722831)) (node (lf 12685058213) (lf 819754091852234792) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 738665111048454152) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 8117477227315245695044) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945329673) (lf 927848738104918074) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 8043681236124437119030) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 747674509326467084) (lf 8389369947) (lf 8389369947)) (lf 3383707)) (node (node (lf 188431) (lf 123154966773776) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 1004423672310235144) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 7748542319452104507412) (lf 7315693637) (lf 7315693637)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 9298122862643030704144) (lf 6509830169) (lf 6509830169)) (node (lf 129206375243915) (lf 882786897200971796) (lf 129206375243915) (lf 129206375243915)) (node (lf 16108011720) (lf 765702101975515172) (lf 16108011720) (lf 16108011720))) (node (node (lf 109960827576454) (lf 878301992559493136) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745419407) (lf 927827290380107804) (lf 11745419407) (lf 11745419407)) (node (lf 44535388905489) (lf 1004421477447696454) (lf 44535388905489) (lf 44535388905489)) (node (lf 16913416372) (lf 8117540263416377835562) (lf 16913416372) (lf 16913416372))) (node (node (lf 1204243) (lf 131952334995496) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 112161863598126) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 7231952413996934955016) (lf 6510288921) (lf 6510288921)) (node (lf 1056879) (lf 990910671452045392) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 9298086866831360507980) (lf 1663171) (lf 1663171)) (node (lf 123709890863261) (lf 909804097791148044) (lf 123709890863261) (lf 123709890863261)) (lf 3490073))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 12080021528) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 1004410480049553444) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 7969876235535350530084) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 107214463729688) (lf 1155085) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 7896125283639350624284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089988771729391762) (lf 1004423677276291154) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 7305793459875714990136) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 14631067738) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 117661435084876) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570696) (lf 8117450172732132589576) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2023663)) (node (node (lf 103914386186389) (lf 1117012567442522202) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 9298140911126400680014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827031) (lf 6789167512429386874900) (lf 1827031) (lf 1827031)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 981883680853491736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793800333) (lf 1004406082942500914) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 6936777503711955402790) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 10469269532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 12214255656) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 8117197971152999383048) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018073) (lf 7969876248729490063420) (lf 17249018073) (lf 17249018073))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 6936642381429482881036) (lf 138003407855771) (lf 138003407855771)) (lf 2105593)) (node (node (lf 8117414157133615939732) (lf 900799095143464976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 1004384089891045384) (lf 40136939708425) (lf 40136939708425)) (node (lf 876647) (lf 7453331363877431509012) (lf 876647) (lf 876647)) (lf 3473719))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 1117004865827602456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999912930287337614) (lf 1004423675531460664) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023667) (lf 891803991053746214) (lf 2023667) (lf 2023667))) (node (node (lf 13892706439) (lf 1135014318951071772) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 927851479636181032) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 6272640657369000624136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 107759387934788) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054144109948558278664) (lf 918844286085726280) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516155) (lf 7896125307828606435400) (lf 516155) (lf 516155)) (node (lf 6510321741) (lf 6936804511016068513804) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 1319067) (lf 7527172381168909221904) (lf 1319067) (lf 1319067)) (node (lf 119310502109321) (lf 1004400582834143244) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 972858889278717972) (lf 6912794663) (lf 6912794663)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 8855446040869469945872) (lf 15100813469) (lf 15100813469)) (node (lf 8043708269824413548682) (lf 1004418175557320724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742795) (lf 801730898994544676) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 100066027552796) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 972888576562495562) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 882803388868755506) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570453523) (lf 12080930868) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 112162266251316) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 7748461248061741924360) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007711) (lf 990910672525819992) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 1080977173353726030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778626117) (lf 9298122895628379537484) (lf 6778626117) (lf 6778626117)) (node (lf 1008927827197264028) (lf 7969939272735994298380) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 13690830872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162629) (lf 1004421475165995044) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 909817290051633188) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887797105876965343236) (lf 109964249595928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213615283) (lf 8043708243428550230044) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973368901) (lf 1004423677678944344) (lf 5973368901) (lf 5973368901)) (node (lf 13872528070710259286072) (lf 882806689282687032) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3556974613) (lf 16107462768) (lf 3556974613) (lf 3556974613)) (node (lf 67623924949035) (lf 136353133035596) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978131) (lf 909801896888844296) (lf 67626206978131) (lf 67626206978131)) (lf 8658067577)) (node (node (lf 121508719730843) (lf 1117015863829921888) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023060679) (lf 9298140915524447191126) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095537232) (lf 7969795161945964691476) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3522857))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652258) (lf 1008906378532012056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027404) (lf 972875382422962226) (lf 120960038027404) (lf 120960038027404)) (node (lf 1974385) (lf 828753596270444582) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 13825065000) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 7231790284410349322248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615723) (lf 990895278289190972) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 8265069182209072152622) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956933029609626) (lf 6789140486433576091660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162371)) (node (node (lf 270363) (lf 1080943082922639376) (lf 270363) (lf 270363)) (node (lf 48933703852101) (lf 882780300131205128) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 846758101054357524) (lf 1892547) (lf 1892547)) (lf 3277117))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 1080977167783411736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523156041) (lf 1004418178241675324) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 8117540261217354580006) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 1597480) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 927853678659469352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 7231871349203642138632) (lf 6510288983) (lf 6510288983)) (node (lf 14020102025499227553884) (lf 990899677409542212) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054252200188107194376) (lf 1008916278633300040) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 8043708267617806041160) (lf 1548449) (lf 1548449)) (node (lf 53332555702301) (lf 8117396131735627300876) (lf 53332555702301) (lf 53332555702301)) (lf 3326221)) (node (node (lf 1269911) (lf 8265042144118633463824) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1004418175020449804) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 8117513229723985657876) (lf 1892519) (lf 1892519)) (lf 3195211)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 963856087935844376) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 1004423673115541524) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 828752496758816804) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 1008895936393117712) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 113260167282716) (lf 16174669969) (lf 16174669969)) (node (lf 101553901283135817486237712) (lf 122609640030288) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130803) (lf 972875381953134642) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 112162400469046) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 846751502105542664) (lf 123709622509769) (lf 123709622509769)) (lf 115457138689183988937637950)) (node (node (lf 51131384569877) (lf 1008923975214694486) (lf 51131384569877) (lf 51131384569877)) (node (lf 112163609419970) (lf 9150593979034708475980) (lf 112163609419970) (lf 112163609419970)) (node (lf 1135030266232406172) (lf 6789140490831622602772) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 11074289796) (lf 15033171992) (lf 11074289796) (lf 11074289796)) (node (lf 59928820162573) (lf 882796792805621798) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 90167201890340) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 117658683621400) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 8265105201110486532124) (lf 1482805) (lf 1482805)) (node (lf 5570600981) (lf 122610311331932) (lf 5570600981) (lf 5570600981)) (node (lf 2040055) (lf 7969903268128231079992) (lf 2040055) (lf 2040055))) (node (node (lf 99516339626117) (lf 16912769148) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916399583387) (lf 131955220676686) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 972852292208951304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034785)) (node (node (lf 121506840682637) (lf 9663873040) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489772093634) (lf 9298239994716249522262) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106390194929471083827036192) (lf 7453313349478921994260) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 963880277192015896) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 122607492759602) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657386792662171728) (lf 7231970444888118886438) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5301985295) (lf 918841536836894748) (lf 5301985295) (lf 5301985295)) (node (lf 12148170901) (lf 16107044904) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748119) (lf 8117233999950018412552) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599027) (lf 891820483728162884) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 7600977391653600460852) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817037) (lf 738667311950757900) (lf 53332555817037) (lf 53332555817037)) (lf 3252619)) (node (node (lf 221207) (lf 109960827043856) (lf 221207) (lf 221207)) (node (lf 12101460473106039095304) (lf 122604673957896) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925283) (lf 8117450179329202356244) (lf 1925283) (lf 1925283)) (lf 3195205))) (node (node (node (lf 79791760605864921497911300) (lf 1335363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 1117010363385823256) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412361) (lf 1004418178778546244) (lf 53331750412361) (lf 53331750412361)) (node (lf 16309182643) (lf 7231952432688632627242) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728584) (lf 107214597963816) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 1008919572671741992) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 747672312182259720) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599005) (lf 990902974870585418) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959660571) (lf 963882483530252364) (lf 3959660571) (lf 3959660571)) (node (lf 140750106329248) (lf 9150548940839411433544) (lf 140750106329248) (lf 140750106329248)) (node (lf 8389369885) (lf 7453367388276404027404) (lf 8389369885) (lf 8389369885)) (lf 3490065)) (node (node (lf 1826967) (lf 8855355968876922372112) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 76973062479884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 6936723459416915230756) (lf 16577781927) (lf 16577781927)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p25117 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40061c890009fd308b47f44f698b5e3da20eac22f03a918d61158634a06b013c3fb503382e240c6416878b90b21e2a817c5f704b5096630082588f3b1e740f6502d8c1a17543454819906620623e6c8590f990a5e39a8297040503b60368601078d03a607680e9004d40ae009823ea053175c00d8fa893f712444fd44af872212ba813c17f0349409639f85a72042128c40e881f10e6219c41488151f9a076426b5023841620d40d287998fb61e62810c1830dba128c29f501f8dca0d1a2dfc5a30b7d2c0e28684fb16050e9602283a4a03b17dc308501b8a2a143427d8a7aa033191432185e4a02f168c39f8fcd202b1ad4809c82d10af216442b4ccf8b46082c2b985ba998f331c667819f03423302667ccdf0336333a691c5f70c19331e66a8cc7033a348a257c67f025612ba808c181094614f2807c38f0c4e17921d3c04b074d403609084b0a017004c00d8086a013005c0434e2d9c5a12ec25a8e2e9c5b39042608e2ca00f16bc2d5852aa00b1c94384500380c2096a800c5ad0b5e12aa7ffc5ff0bf61cd2156c22705593ff625c84bf1a593fee1c88121095d3fe637283489f1b1d147c64ff78e920dfa7fac391095d1db6413876c9fe708ac2fb82569fe303641434fef84260d942c98fea9fdb1b941a54feb831207427f4c627015609d2328c6510c9a17927f3c225012a09b22e5c7510b953f9628e8b7c970f14242818507170d3f8e7f1816b02ce35327f1cd7502ca35527f0cfe11fc636142158d9c9fc73f847f184291b0d3f8e2178fe19b1e36342208d7e9fbf10f421c84271dcd3f7639c86fa9fb719c433a834c886310c42168ef69fb319c433a83469faf089404c826c848708a412147e3904e1f8a7eac6690cce1cd2121c04904853f4e383869080a3014411f4fd18ba617543784f318c023cc27e7c13903493f3628685ba88e316ac07384709f971d5410e837e9f931d542e44fc78e921c227e2c63f1f8720bc42588490cc53f062d18741093a16f2120c22905d609027dfc383086e179c1cd483b812a20ea7dec5e90c32089404a8f7d04d61fa43d34e1b81aa1d0c39a46d18eaa386a361c6c30da21cd27ddc09904d51f1642f87c49ca72ccc3178b50848301341204e1b8b5608742e54e0181ce04323efc7df04ca098c70047df9ca6098470d44b3825612ca17ac37105e91dae3b587de9f7300c41cd4fb7871a019c07883c684b308ac036829104b13ed677584451b213ece05084169f63062c0c384169f5f16bc79c8027030a080a4fdc49d090a27ea3dfc8730f7d3eb62d185bd03463eae415879590ce1e5236fc51b1eb1035637086df0bc90346068800d01a93ea611582589f4f028420c4f3184563cc26c4cd891dde3e747714d899b1210b42158d949b133c042228d889f4b188c20c8415003e1b9c2f24d379a5235042158d369f471b2c3064fa18dc6162c3844f9f830215027cec433085636027cdc63f0cc53e6631f8247050d3d2e2d880f11e95332e6948d41088a332a7cbcf971dde110c6ca4f978882111c6c04f959b263c4c2228eec906320cc4184f93809208fa7c8c371048e18fc14381e705ed0ce636e818306713e3e3768f8d8c861cd20eac67f02560aea0e9c1d303de07527c5c5ef00b60eba7c4c261046e218603f87a98f521dae430876a9f0f041c0434f858c2e3afa7c1c0f505453e0637287349eff3dc43d5483b805610fc07b80b68ebf1d7c41d86329efb088401a823a9ef7185c3194f79807e041c0674f778c3218ca7bac39b0c6e3dce3f08f7190a220ea7b6c10701951ee67b687b89edf1abc0af83068feb1fd47b6c85f0fb93dae00a800d01150e9e22783a69ed31abc0af84ee9ecf082c0f685bb0f3621cc41447858f5a21043c247718fea217c3b84f658d7e1b1439a43a380960e8a7b1c1510d323d860ba8f5f8d763d763c7883310b53d6e1f9808e9eb30dc40a7869b05ee3d4e35d87cb10e6214a0a5c6e30aa905160a5800f0289024604f80ca811f0244005808e8d9f16ac2e546c18d821b3c39a4639871e3d4a31ac5f705fe01a412d45cd8c72173431a4f579e9a05027aac617085e18da7a9c627015610627a8c38b07da0e927a7c09f051209ca7a6c11d0236080a7a5c65308e10e861c583a09e9301ac0134f2d845e0b7c7964f478b6211c27a2c7b50fdb209c3f647e790be1fd23acc7590fcd1fde1c583a68fd3217c3dc475b8fee1d6c3f44f4387160e927a0c7630f793cfe31b87f510be20e23fdc11f02911d8e3b187fa8f67217c3d9423f845208fa3e3c7c70f7721443dd4f3d8452090a080c1011e7720bc3bec84b0ef93ce60ac815d004d3cde0ad8157004d3cd6371818b0aa93cce06c80fe9e6301b412d47678b5a101423847658c7e12443a085a501b208442de8829105e1d9c3b2881d0efa21242a080fd08661982797c50f0a1a13dc53f4f2d823e19d415d4f2b83e207dc0e84f29830e062c20d4f238312061c7914f2783e607e40e84237844208da78ccf191e4e0b041668e169e4f3a541618e269e4b128c4bf4f23823e009c2f082bc93df2dc424e89ee9e43125c2408b889e3f2e1424989f89e3b122c2478477140d3c6e246849108f62de278cce931c3e0b1c7544df780963c626a5c4b7098237da661ccc31e3600ac0178d4a9e37330c66880351981330e01680330072330a78cc44b074d) (q (ReplayFast.packedGroup 6 0x200c41748718ae2083c43850dfa04a3f7286ec15f09e121c6287886f90de16ea3e8c7d110e1154e1c8838f0aa5436e0f380fea1af101486b50d9a1aa05d286bc7210e4a155c0fc8f46a1ab1e2c3c147998f321bea869c047019540de2bc9036a02f01d480b50d1830214fa867c1f90aad05ee05b87770fc90026136805700121ef2098c13102f543363fc875ca197039c32384730426031c70081d308b601041f58f42a11f085c84750c99e9a051a863c0411f76009a862c77d01f1430e7dd8086874301141d050658dc6419284fc20b0a1e04d484f8ccea18306541a450bf8bb61a3285ec817105942ee1da8472a17316342e450b7826a068a85ac81f105542ce10b858f211d42c6251853aa15f083403a80fea15b036c07e50478e8e411a855c813105216fa854c185030e009a853c14f02e942960c581d09ff719cc7fd479f8efa1e7a3ffc81f0ffd428e03c903a9fdb06247f650a18b7e427e81881768ecb060c36e8764a13b1c8c3948708a1371ddc41f50998d4e1cd284bc3f9212b190423046798cf21cd2849c6e30b061c22848c5790e760ffa847c7510b91423603b80fea117412433050898b7e40c40ba50878e8e163482550858f621f92841cf3b0b7d420636e83f90a8141fe79b8308a0fb037c231507b8dde156283cc13502e105ee0bd81a4a0ef1a740aa84d890df20ac42086fa8f3b1e543ce47998f3221ba83ac1830a8141ce2fb80611f5141c62fb8fa8a0df062c2ab506d8c020f12835c1f9021941a60c0856d20cf1b642a05065880a155a831cf7d1efe18da830c4051e95417e1d8846ea0bb04d40d24665876211cc39784f08cbf1994387865ea0b7082c1ff50598b0a172282bc63b0509411e2c89046a0ab1d0431e9053a092198a828c1a71f560ffa827c63d0756118a826c7570fb9412e10d85c8a09341042df5047842e1722822c4a30a7d410e31e8662a08320c4426503f8f0203fa81ec641050d400e2fb9002909f1edc427503b81fe40e63c08662a05f1b6429f5025908220aa810cfc1202f3cec07f5011842e1b3a026c04d1e793fc622d8455080a16627e6c7a110513f263b088289f77017402f82029f7300242e84101893a04047e04fad83da1e927d2c0fd0cc21e063c0884e9f3f191c2394f9d807e032c7cbc015010d3e561d884f09f1b036c07f4f89825619fc15e4f678b463d9a7bac3831ee91d962af87649ec708ac8174f598d3240927a7c50d202d3c8e1058fac90fb00bc7c4487b8a123d8a43cc5a5202121de39f8fcc90eb0c647ac46df86321b7a439cf971f29219e1178f2290cb16948104431886610c242fc6e11f1921661b98ff090a316ac7e4484b87063ee2419c61d1f75209e2d28f9e904b10947ce47db871e3e922dec22d1e9d0a161b9828484db0894136426b844a09aa201c38708050ffe2d185bc875f0e141d742f786e20bda127c223049d0936111824c850f0dcc143428186e60a02157c38707fd0a0e1b982828473088411c4235844208d211dc2210475089e11382ae87370e0c1cd43ad870a0eb2254c389095114f62d2853c8a8316942a044618b52118229dc5a50a751e6e3ed879a8fa31f6c3e847b78fb61eda3c8c7db0f211e063ed878083db20cc0f6479790661e5a402c83310091f6641988248eff20cc3bf478f90661e3a3d8c7d90f611dde3ec87768edf1f643b747c98fb21f22004c8270011202641388088eeb209c3ba484990962122401c84b10051f0642587c08233216408c481190b2204240bc859102d1fc642c87f09083219c432481f90ce207a407c867101d1e8643987a08ec321cc3b0481d90e62072409c87310251ff643987fc8fa721cc3e947cb90e61f2a3ebc8410fad201e42888068ff321443fc477390a21dca3abc85f0ead1c7e43c871e90e321f438f483790ea1c7a3d2c87b0e3d1e8e43b871e8f4321c438f45d1906e17420f6c7a303d91e7e3d081ec8f371e940f647838f3e07b23b0c79b03d904663c1811880131d84004475d8eba00223abc757001140de10585a30b7a20ac43388650db61bea29fc5a50a7d134e2d384d289af169c26b44d58b4e135226cc5a709b1118e2d484629e43123479043fd870e0ff2200c387080116ee2d185ba8b6f168c2db45b98b4616e26a5c4c51a950e961c583a4829716b40a545cb8b56172a802c72b2009400e1159002874f0e2c1d3500f845a403a7f7c0c71fdd40361c8900c9f8308447e04fd78c3a3f5a7d8c38f1f613ece1c78fb2896719fc2594f7d8bd23df219cc36f06713e9e1c78fa69f170e147c543a387160e8a79ac58b1e6908f6114823c88eb16c423a426f845a09ba139c22d04e509c611682709bef0e3c6fb45518b5a15421cfc38b073d10761c7841c882f0e3c20b4415871e1052237c5b108dd11b62d8846c88e716c423944ab872212aa12dc22b04b5095e115825684bb08ac12e4275845a09d215dc22f057512b61c884ac84ab08ac12a43c5871a0f12279c5af09e513c62d784f089df16bc27742b9845e0ae215ec22f057909de1168276878f0e341e343c3871a0f0a1dfc38d077d0f061c683c088330e3c20c441b871e106a258c391096113ae2d784ea89db16bc27645c78b56171a2acc5ad0ab115562d685548aa716b42a945578b5a155a794c38f1e5117162d585c48b8716ac2e145c98b561722076c38d01d9) (ReplayFast.packedGroup 6 0xf641e98ee09a6b34d41e58d2c9b6f36dc908848309362ec2908cdb7140e120450b520f8c3e10726dbc499092e11fc504406780ce080a3d4c7a90932125c24589fe8f531ea450b848d13f91ea624d848f17390b5e16b8db7058e369216bc2d30592386216ac2d705aa073a03ec2610f5201f2906c67905793cbe2d880e7040523062b185ba917f22fc46085e4934b269428189b69777143c2b98df8950f3cbc5438f2f09fa2eea905c64b0bc948262c0840521ae17240f781f30aae1cac7a350ed81b212748768fc0a40f19d434452058152152c20d5203813e09d2900c21506fd47fe31e9198a3e312e426291f0a3fb13dc43290b50b7147ee10581a4a3f308442439114a1571cfc10790ab174947de65f843f194947d67d98c98a3e7121459351f1a00231fa8f7c2e70479440e5d2910323db204c4294c4fa3da309c1698c4ea3db0b2c1648c2aa3d711ec57f44c3898612f46554081805a02028e3c5af0b62471a8f4c3c91e85479e021823e96fb0b5c5be51e5823e011c0a351e3813e09ca8f0c6cd200d477e8ef82c3059a313a8efcc61058e31325d7c571175d477603091db807e3e1a8ecc5ad0b62028420e51d780963d0a8eac5ad0b62112c7d94101842204028e9c01d001a050a43ec05710f9474615f8144a39f117c8da51cd899e31928e5c1c70b5616b48d051c98d361e828e3cc2501da30c28cac5ab0b5a46543838594a38b16ac2d78528a29f453c5d25083890e036c108908301fd470e2d785b1188603b464751c1823e0af28dfcc4501da3242820d0410cc146f633a811f05be0af28bbc5eb22ed46ee35a88570f4546561d385ab03ea07ec2d69035232946e6171823ca36f11347d951b580b617bc1d651b38ff245e28d8c20f235f1cfc8d6d18d0b7546ae0a8820f0a061cec81985ba87cf0c8443d43c18b5e16c403183e7078146a62d685b1234f02ac313841ca34b19d415e51a3889246728d0c7070b31467e00a80caa33b16b42d88417001a1fda8cdc5af0b5a12ca5bec11f028d2dd62d585af0b6229c453d848514f927ce1058fc307fd19f62d585b10b5e19f44f98b7d090e2dd28ccc741093a3f0c7e05197896e2fdc256c5af0b5a12b2800c673200146560e58596895b048425644b3872212ca8c9c063078146463a385912225463e3778195069541b6036906ca31b404c35b4ff986c63fe27c0c7451f0141ae0f7906aa3171d34825424d80b609328a6c0970c2e45328c4c5f50785461e3718550a30b1aac2f251838ba63ea28c0c627083545fe1448fa8a2fb025c21980b6a2f716540c5859ea2f3025c30b8433055d441e3579106a2ef00f411d4f3f812e185c2198f3f055d332601a802f199145ce08b82c7044e45cc11d50f185be43c28bac543201945ce3e287a6a2e310ac30b8636a2df1b34348516d8bb61a228b5c7b3049945a6007801d019d459e00a80cea2cb17543084fa58c5e3e9211ac2351eff3dfc319481b8f36206c5d2513f865e44fa3adc75b055d458e89987bd0eea44d28b0c6731fe93d5637a8f54a2bf08e4842839aa2bb1b24305515b8f720e6a3e6c7cd0f0545667ae8170a2af150c25551558bb61a2a8a9c00b002e051a040c05902ca02028a8c095016d453e40c87a4a1eb10943194f1d8c3a0aba3d4c7a9046d2de687a8f1d16f211f44fb43a587ce0e927aac5e904763dfc7aa514d8f4e1ebc3d587e70eea3dc415780b7091218ca8a5c0990c3a10028a4c3ed0c25451e3398688a28b0fb41cf514387e20e828a0c04b0fed44fe000800304da1f1c113513d9086198a89dc26f2273003411f51378cea0ae289ac095017544ce1978fe78c323f9a898c7730f5544be0908146a25b0fbc1d2512b87e20e92894c6732019442e0218f3c974b142488549f986de1b6c3d049f193f227c45bc848913ed27c624e848513e127e64fc8b7b090e2e12501d085046d19f633e849908fe280a33eca0d09062e9233cc67d0cf1449e3a8904a8a0b1a6428286b4a24b18fc24d8662a247086c2e5512183ee156284ac0df2129438e10880db21c616fa0e8c0c7042607427a4c20302523d2288fc1950dde1552437c73b10dd447607080e3004d446e3a69112a1731d1c85c5119843a214288bc6ad0615445639d856107fd444e10b85c6a223086c36750ad8422121c856510f8d3a055417b510d8af2069a885c1510d32135a812c48514711bf681286fc9ca7394c5a64fe58632053c34d82f6970f2e1c5438a630a0a29ea5c3cb871fca2eea5bfcb4f1652147451f4a678a1a142c5334a7f94fe2dfa6aac19f03423552884d1091696158c55551098ac215e45514a7f8a3229fa883c15f09e542261079088a20b083c0ba4b7fa20a2dfc28d8a5ea20b14042818a6694ff145c27f8a7ea2071a6435b5101830a072a87fcfe108623b9c2228f0a825304a40928202a1fb3c246cd842d1de92ece2b98a1a94331cfc107851b2111282e5d98a1908f2282a5d9c49308fa2eca85dc0ef0c8e42ea853c077214d43ee32980f108e543e60dd8f4c9fdb0d947f650f78dba41d287ac4790926122c4f850f383123fe2878c6750d1943be05a820909264244876cf3b01f91e7e3cf80fc82c708442d180ff0ef21df43b0882f02c616fa875c03f01953f262d1850302a23f242df50e98f061e2c0b650e780ae093a872c133040e0692871c46121c3))) (q (q (ReplayFast.packedGroup 6 0x101423750ff83e207f40865051871a0e2c1fa418d8e560634937834c9fc317e49384577842215da218cfe121fe10c422384431dd115de05a857720a140de28e9036a5ef147497b424f80b6093a97bc07702e541762bf905ca0df0ec42794b578b0a41ba3e7c0db01b22d5a3e0c7c10f9d4b662b292d8a5eb11f45d852398e7e1a642809238a5df04ac25852eb85624bac1a45265a4ca1b3a953c011003e033253acd3f25de3b0a531c72b0e5e4a9a52eca7514ba298a53ac497090229d2937c733024649ba979c0e708dd038e071806e813b01a404e4e7180b2015c73852f19a6a34fc77583cf1df14bbe0b28dee970f17e41df4a7f94fe2e1a958d2b5256148867758f0d09763c3a12ec5e70ed5027639587330e4a097204dc09d0136080a4e9d22113a611e44e852ed814e080a12ecfff04b93eae1058faaa5d707dc18352e982be4acc18552e586324b9296ed2dd0f0d4a6628785732531203e251880e9f9b168c7e688c09ecf158c0c08f66a577054434c8515063e4aea973c47b07f23c02972c737040e145409a92d6a5c7081c83c4a5d890a2972870c5771e453d4e7a990e08a17143c2858a349243248c49085e4a5c317c430752df89324ab296ec1810ec11e4e3c9881d104d4b6e2ea85db0ca94b662d490810dba4b2296bc14f0d36456296ac1f109dd430615b90c0a5a70c1c182815b1f51496e39d81330af2496a35ec6bd1486143c5a752d18a4a4442818d0310b754b3e2b0886e86c306241b082b106914b36115822f06094b2e80986b8a4b7081c2dd882d10561e2c3ca925b02e1203e28a8ba50992203c40a52c9903e20da963c5f10c194b162f8860aa417193c90552c38e6e1ada960c573026a16e4818816ea57f004c01080d2a57b163c82552bb826e456295cc04702854ade2b88a44a56b0e441c684eaa56708bc1c8867f0bc922b645588ad0bc924f649d893d0bc924d649989350bc940ce287820f026a40cc6674177826e05da958cf3909e11af628a850d147d1ae635e870d0d7103ce0798202a55f04e426452ad93c611fc4ef528789e24a1c27552ab814609ca954cff50ab11ffe84087ff212d4a9e2ac81f709e547f60a791fca54b1cec84452a38b1641ba8acd1590d6d4a860998faaa53f1cfc2df529d803a005c079529b8a3e172a94cd0330b714a5e0af830aa52b087485c4fab86ae3eaa3c1c17f0f0548862d9849324414a4e23c89e082ab055426b46fd8af242441ab86fca52304d409b8a94a047408c1ff528f893a4a3624289e2a21f083c10689d48fa30dc434e87d1221d4a2e39d85710b754a2625184d6a1171214107908aa50f05642585285829e422293ec51d02a249f2941c2b11ff14a060fb830aa4ff053c870527d875649ee34c84d8a4f31d042df52778e8216da930d2610f0d49d62c18556a4e71a6c18c86baa1171d0484552718762195286ad0d502e149be09382028fdb1d0424b87eca46748cc3d3526d8a361cfc7b0526b82be0c22934c03d047145ae8b587a69e77005c0444a03807a280a07dcf3b01f509362f7824ca4cf3d4c887526583e213c2931c1f10d9d49863e582f68677049c19d4a039406489292fc48515b9497601a925d22a102e601a80b924bb44c411b41d988f22bea0ebc6d30c2506ae09c8dc6835306a40eb81aa82ef1af442d878f02e705dc0ec8172a4b7077c0d24fab8af242447d581aaa0371cec80d524f93ae274c855c48513a938c6034825a836702740d94d5f88a2033a6accd591c6210e46af4bc9894642aa544d24f1512143c5e45259832a0d3292bc06d1f513d7e34d8f5f206d285e02b876a9413282450b847913fd493e927850d1509138e03584e307890cee19d82bc94cf143c53352558db221c2929c20f0a361a6c39f9238a4a3215c35b524f8a362d32926c00d002a0232925c73f041e146c2df519f8016467a924c31f1599491e24489e6836706cc06547ed8a3242223dac7b50fda3e2a922c33f04e9490e18c8321159d490681985bea47f0eac26c523d959e2b8418c8a209f9b1b747e6523b803a032a91cd18d0b7d48de3668530a46b2b74510850315b102f634d86ba817302f400080b8a467044c3ab476b80621daa918c3eb00c64622917c487167d1dae03f876b109548b62268fa6a457215c4234d59886e10fc6ac5229813e033a909c27923c501f6017807c846b17a411a51738cda45ca8a6c4252299428610790a09f93083c7e450cb8b26432a7bac5e71ee947f628c9212a21b15748fe50e3890e438a853c20b221921c639d8870a06f08348534f598a023d6280dc353206d230610588c0950f406c54350ed842243b2913c10721d542ae28090aaa2e3179c8b8509781be425a840c1832101413e240904e90f315a443c48778b4621da7ccc3731f311b7e39f86dea44b17ac9124cc9807a332282cc21720b142461059090a0cb161c832485184322142419c22510653cd62d68f34a44b00f41cd5223925224cc23f8920a4432bdc2438af884d7025430c826aa43f150c20d521d881203ac23750dd8d5e437290dc6c907e6407290cc5f10be61cd290bc67505b21a328bfc5f722fd438634d82f49b6f0ffc8708462940b28145c089f5090e2dda4f8cdb713e148560c585548b8b085c2e24a05940a12642418baa940b284423f8a04a42701ec18a9104a423175c3054d359a6a) (ReplayFast.packedGroup 6 0x4e724afc38f0ce6150c2f285c3130525367a3840508e60ec41cf83bb0b4232044a68c7d09ca153439a494d8b424d4c25a8c850a921cd4351868d26321a222a3cc89197212dc2608cb10a8632f2273c5470ce61cbc95a864b0c9e139c2f245478e5e44849cd44e78c96193c397801104563c84273841f0fee151c88890110d9e4a9c0f884f108ca35fa2a3c22b0ca6191c32785a3129a257c4628fa3121a0c541238c3c89cf1cac2d1854703ee07c43678983080a139c23745478022191c39785a309e213bc7ca84651e86224c90489771366126c9ce889f04323cbc2a3810708a5224e4c1898712de444424d8892a74b1b9c39a8f470d4e10442f253498e4a1c8c9a453a38ea21d3430553a18baa17641dd939e831f063c013538f88164e3a9cfd20b08da11cc20881fd26ba17929ced39d19020f645f1539d87ba0f5c5eb51218e56119489084ee88cf07e42338558a73713b427581fd0e5e11ca7afc3191ebd4b5699886a325a94d0e9a185e497372e6c2478a12a73304d405a8beaa72f101c2f2539588da11bc397939383fa13ca9c8c1f90ab14e3e2c38450a71b1b8c2ac50cf88da11bc39590cea29b45347be507b832a41ea9c5c5a30b4a4e045834b438b4a169c5a1538986d20dfa373c6e70dd617929c3d387190a10dc65e5387886a10ec64453858b4e168c5a2538180f64e029c1c0e708e54e061909380877f17d41df53818e3607740f587111ec14dfe397846509e54df621c8bfea6f700440118142a6234c444bb53798512495a9bbc74d0b85201e40387ea880716a42d280990c3a100a8c2c6a723094dd60068086a6e7028406753718a3e1b421fec5a90b4a0ff29b7c1c521a54db613c82a2a6d7041c0665369808a0fc404543fd812e0ff29b3c7510b850ab633682ac8803185c20050e78f66439a85ec63d0ae627ce24289f289b349e485e84d8a6cb1d041ff423981be08e242ec58322311ede3db885ca6c71a0490553618d4a1cd27afc51d1ebd0f9e106807507cd46060559180878701b41e1535f8c061792300c011003e033a1e1c60107854d7635584f0a6b7174c30853598cf20ae233dc67b0cee1cd29abc6a70e6a19ec2795355900e1f829a9c6710cde1cd281ec2e10d963f4a636c0df20791a8663682028d3f1a8434f85e4a6a31d3c1949346a69f18f4244903aa69b1a6428486baa6971a8c9a4c3b11f2a07f42394771a2fa1dc48bc527b82a2142493d534786ce48027cdd0491f354d1630380d48fdb01ec3f648458e824d1237cc3b121f51ad6423884510ae210435c86b5061a1c4c7e5834f0df14d16108849d0b7d4d0e00f841aa6671a8c278424385ce090a915c5fd0e69425611582988b8b163c2e245058c7e48ac28247858e7a198a11cc641212a4ccc143413b807208e43c2813aa6830e3c1c58450a67f19cc2554063811601740318472a45748ac331533d80c6022a99dc62308294ce630280d48f8319043e053378e7a125c82953358c060352999c8050f854cc63a686cea65b17d41f5860e93e71d044f9515d8be245726c4c38d1b113d662ae8f58a6071b9498152758dc649d293fc31924fd430637790c0a0fb190483e52d18e9a4b42951c6e3254549ae357926aa4af180492b50f386ca43ca7a4c38d1e91428e24d90a2a65717c498c5305a60a49e26c7ce6b04be38ba6c4c5f90bc935fe6c48d799afe363a4d2c9a51af210dc21f8d709af335cc2228eb0934b3b1475b84391af1267e39f85ba9193267c4d288c8933f4cac4628509133d4cae28d8501117d2c9651b8b330a322c9251dc4f70a1e28ea974c5e5115a24d4281892ca3e72cb4599848516693ba630f84149b1f363c21384391dd1363e6c384211b1d3c869748f6888ef47cc790847708fe2e2a991c5f10ca9497e1d890dca3e73c845ce84779e42122c23b8bb0a3d7018499151638e561cbc27981f70aa9457e2f5803d22bd410692f8ade83b30764995849123d533fe3338cfe9f33037c7cc45fb8bf6095a711c19b22c538263a0904107fd2cae59591f3165133fe996932499db33fc7118e0919d933fe9988e0904be33fa998cd1d04c23972704c26504c63822997c14f2533082c09a9298a65b0ca496341d996020764584525fa4be2b5a6bfc825087e10dc6bf532b95f2121457b5329887e10946c54a6594ba29925b6cb6d16e53c7604c8f1ca64f121454f532584320da47fb4fb980b63ee2484c8a91212140c4865085a2ee42149124d3b9a6e108421b8d3aa64717ec7d453218bf60a447d444e789ce156298fc03d1ee921861308860a63b10dc12e531b8fea0aba985c26126154c663438610a62f346471082611cb14c5624b8936a6271a1480c4f1b9e362dc2988d3110916125c4c35311930612344d9530f9a7e38ec1308e729caf395c67cd30f19f2339a987c26304ca380a72bce571c3e098468a4cf984be33e2986c47916f5218602b8860a617015c2f48860a5df36940b28e2090c300bc43082388cff19fc97753098bd208e2737c05900ae39ba983c68524154c163a08fc2a6070d8c1a5530186324b5a97fcb370a3628da069c011003e034a78dcf1b17092dfe0c0856323f5299e5338b7ea5fb17ac5014b6d890a2db253fc4f114fd298e2958a630b2d1f063df828685070bdc3e08282977704d45dd52fb840e42da97cd22b0cb949c6424865ca4df)) (q (ReplayFast.packedGroup 6 0x156226fc7550091104e2a38cb9196240d425c8c20855b012433985e30bc2175439287210e4611ac1d884671e8e104c20282ad09de3ce49d1839f0e061c9439085a10b3e3d94339869114ce04fc65484a9990212fc60c42ad8d8e1704156446ba72611ca156c3b10a61052e1939200809316942d3804908d60ab4823814b10ba2af20a5c46b2232052c23582ad208e01242d285a70b0616344ce899b17224c1c2708b6482970ab4235814b0d6601242d285a10b4e446442e93530b1a1c1c3468b911f960b9453c813509bd0ab60a586b30b421a24338866f0e6a169c156804908d616945db9059158648245cb814b0d661a4438d81dd03d61c443238bbf092a283c540904b0a2a04d48ac84df061a0ba47e542ad82961acc344866f0ce619c433592070d220afc23580490e361c5c2d287110b4e231482c865d0a8a15ec35a8647158218bc24a86f7196231744e38869022e444442b84a909ea287c35b880d06321f2415646b58b421cd232ec14b0d661a2433786710b421cd423586d111ce13d423586470296012438e871b0e2e07940ee81eb0e22169c26d8a7d0c5e1ad432e48e789ea11ac46292090296012438d871703ca07740f587110b4e136c53548c580922d0a26dc13509b645641a7830d1f95224e1a787ef86463f2a2a2c5a50b4e2af49048aae8a2319c4339921489cb1fdc6bf44e18272051426fcc21087e10dc5f583a7181d13760ca86ef0691052e0a5846b80924e121fec04b07663d0a0a5c04902961b4429285a7168d052e02480638da21b2429640498b4a168402481f303fa039c0a583fd00c61b3c28f85210b922e0c5098b9b093616345e3864712dd018e2d285a10b4628445e184031702126c5e0864726a61b2420186a309de12c40078f430c8e018c9ce44038d46148c7ca43fd829616942d183fd0806145454144038b461694024814b07fa100c5c083b101ce284438d85a503ba07ac38885a3150613745b5831908d51376883867f1ede0c34235cf6100ea2c1a201c14b07fa14442d285a327162a0a1fec6b3009207cc367851f0b920ff4201839f089216348a3939488070ff402481f30d9e13d428f814b01ce100c23584dd0796023c5ed44dd811e2f5a235c3d907a631ea201c71b0b4a07740f5871114c227d42018f6100ea2bc21fec04903e61b3c2e486b30b4211ac27093530e6a1bfc344414b809207cc2d0814b26a60ff436785210b92160c34443fd8092052c1fe84df0a8a1374272846d0a86104435586a30b424d4c2d1895f0b461e643f7838f273d1fbe4db851511891e6665a8435087a32046fb8bf88a8b052c02483fd09be13942368411071e1aac35185a126a6039c2d186890bca3cd44c1889f118a239c9bd92a72731139e5b889f7092a2e12272c72909ca119a26fc0e703fa168439a84e7071a0eec1d885a309be1b9a273c4f30a9a11b226fc98312ee123c44f43fd829601240fc90650b424d4c344814b080a11b41dd83b1071a01242d0935303fa1a8c39a86eb13521b24277854508a1052e02481fd0e5e11ac27886c90e5e01240fe846b09e619cc0fc814b20ca1a220a5c72f009207f423584f30ce60e44278864701ce052c28f92c48297192c32785a30296191c2d1920b1366125444f414b93061792024c71b0e2e077438885a307fa13d44a684e7029601244498523076211bc7cf8473071e1014208898314da2e7c26f86730bc9137e883916316d2156c18c92d70d6e04d442a8ab310823cd45d08e530ded0276364853080930ff436489750296139c1fe85310b460ec42378f9f08e601242f189b30d1a125467f889e80930e3c024937f0ce6482a024c413071e0ec487d83c90dc6169c0fb84df02be027479c85551e6a00a43839307028a0fb43cc8437087e31ec6398c3f181e2fcc7c5803f00921fbc5eb8c2d0f620984169930892eb107c0a584e707fa224c29183b10d2211bc7cf84730ff225d46fb90350d1219cc8b1937f0a96167c0f88367039525d6209838f083e168c9c3854326fe3ce472987988ff3178c34447999962322425f84391842011c5ff44db8afe1e6482e414b89ce0ff428f852112ea160c2e481ef0296136c3fc847292eb0ff428f85210ff216844b7d3530d11139e1fe84e712de3d1c23786470762261c4ba49a99e8600442f249878a424b124bac64b0b4a168c4d48d8892df139c1fe85a50b460e3c449851f076226a4905847288070c34201831f16ba087416d837e929b193c1dd847291270ff436487f908e60eec1fe880b8d921842273c3fd0e36169438885a30ce6139c36491648ff3191c96244e789ea147c29183b115062f0c87d8f9f220e2d645e08b6b06321adc42987bf0f963e445834403861a0c647b78b6687fb16942d385a309ce224c397864b0c8e194c4a6866b0cea19cc9cd84ef076211940f886cf17022f04541848d0a26325c6548c57022e12a440587f908060ff462491e317f1253639792b50c964a1c1d883bd129a3d0c0088d88929b2534905489389ce16847a3847326a60ec41dd83bd112625341c785a10bca188c7b28610929b16942d1801112ea26a49ce91110111224e1c78f43073e00449cb44e789ce3d1c239840507620e7c2a384e71e8e101423983b1073e224c21b894c912711cc1de83bb07623d1c202838f0b424e942d180111126260c4b791230112) (ReplayFast.packedGroup 6 0xe82363c5d50c191ad645d88b9004d19f62518ba4887b10f421d8d86844710dc111466f8872111471f465b9d6a3b1c25f8dc48cb33ed421f84371b0518de01a914c8b8317049948efd086636422e0cf111b36109c78445a18b422e5427e8a6e8b4313ec28a8a6a8a8f174c30645458bae1832293c5d90c19136e116909489a3437492b926a85670acc18143c18bea0f9430840338066066c05d4223872621cc21c84351b39013630c8636808b1344643804518720f04800804d0445134602280511871089611280950ead0fc636485268783011461c82eb2002088e60f84bf195d043e1118fb88203124459e4045821e01140808c870b5616c465283cf19220f045f383f1020e27c21e7c5af0b620f941df43c18202321c0228ca523aa326c2d785b108be2cec0228101190e475464d8ca508be0f4c08785ab0b620f045d883cf16f50f060228101190e475464d8ca508be16ac2d88b3d0202321c65283d30782043c24e887d188a17dc30783cf87da13dc65b410f821e0f062f48cbe821f195c0228101190e475464d810f194a0f045f3802f046e1eac7b88cbf0c2e43d21e0c101190e011408783cf194a475464d85b107820fc4648845f15dd0f3e0228101190e0f248eb410f808a0404643804b23d204046438045194a195c8ea8c9b009632fc21286170c6620e441e87591012043c5f383c107e2041c648808b08be01848da8c44821f04046438045194a475464d85af0b62098462280ed1922117c24f80751471040602285eb02022f9c1e784d10cae043c4258a030fc209847b88c45197e3ddc3198c4b0c2a16f2268c04509a2043e0878ca489a304045f383cf0bd6280c1308265188a31bc253c5f71f45043e2d685b1083e10847d98c9a820301140838545194a16c49188c9100e217ac01e8045179616ac2d785a10b5a043c64d91a923b23ecc6258615083e32fc7ba839b0fba1f843ac8f711eee195c32d865913e20fcc65b8101094e12145068a11099e134436c92c90a75129e2d89231192246d48ee8c448203011405785ab0b6204041c3c4891679043e2a28ca50b6248c42a38c90808b043c5f38045070e321a0a9c01526e904667b88f76808b043c5f3914308ae043c5f38bfd006a450c20f83f1008a16c49188c91070a08842d585ad07ee46a46258cbf194a02542f486190b823df433786571eee20e441e87e90eea09b405b80bb01ea05fc33e808b140a015436e87570a82136c1548153094e0464410466f821e2f9c1f885b10b5a197630785d3249a10722e0c0950b5616c43d787ab0eea3dc405b8f7701ea195c4f84389893a2bfa1c3c5ab200232bc25b8cb707e602721a5c17b1095043e08785af0b62015c02c91be821f2ff48fb8bfd0e5a07ec1c38c9b2352312c04a865d190e400465783890b82043c26d81170696307a1c3cbfd070e025c32e8c870b82136c337434b98b6013c8de867505be05241a583650d1d170601a82210eba1dcc2e0466f80e22ff410081f50b62307c0278f4307ca32940868c9101ee117c4f1465d806a17ac1e7884b0fca1ddc2e0c0b701ee32922a3c42108be48943ee87590fce46d462285f700c23ea478e828918950f3e1e485af0b620f3c1df8c908a8b16c465283cb07b232449188be689cf0f947a144e185d2051226fc4212636489226dc1130222316c8cd8cae895312449b2446ba2d608da233c56710c9104e87981891fd647940e743a58ad243420f5c6a309d5079640f881483bb0ca49c44193a5ba05c2024c5a9032601242d28413074a169c5d1851f16ee13d42908bad14e64e0457e4193874a064c2c091188327064c88c83a48327104c36483a50b4e1c440f581dd03ca16a438b871b0092104c2c2858308ce13d40c98aad143a2aec9c08a8e83270e942c28583074a104c2d3871103d607740f285a90e2e1c6c0248467073e170427a85a109521a249a9846b032512a65348b8f09b62e320c9c0d1032511ae14d82a125b5119e27a851f0a4a2ea455a8a7109b62e9a209c6d10749064e209937d1911063e0c9818e882710fc21b8bf2874b01242d485a316790ab616e83488093104c024872308ce4ad49a484df074a0ab439285a3274212a423593110bca10447a380e70f52139a235c049055a11aa254c049074a0ab439287210b42435c3818f650d1111ae3a587450d11119e26f9384882701243638412874b01241d286b308270ab43a48688874b137c02487250e4216942d085a31eca2f0a156c0490eaa0ab433985e30bc2012439287230b4a169c2d18bb508d60ec45c0841308ce13bc0fb81f103fa05645418f47081213842d0851319522f8c1d290c7095113862d285a300e201dc9ce8a111bee43fa233c5a3055a169402487230e4a19cc2d38bb509c211aa209c5a3055a169402487230e4a19cc2d38bb508d60ec45c08b99091a19a45e042ad8ce6012439287210e46169c2d18467080a0ab42aa921503ee137c2a2841309de1e6455f857d195a12e425b8c1d206a3212209c54500921c84392867308ce1014156855503f211cc20993868a8b137c02487210e4a19cc2338405055a15540fb81f908e61c8c2d385a3172613bc270c3b10d8e14c2209c3e3073d0ab602487030e421c943398467080a0ab426f875308261b1c295446788da119c7a344138b4e168c5dc8bbd0ce62e4c8bd862f0826)))) (q (q (ReplayFast.packedGroup 6 0xb5e347838f1da60e2c76786f322e23b720a4c7bd085a0b5c48c82c705a60be491287e11ee205241fdc5e10d1d05260128013071e1bcc0a48de922e237ea1c0c6d10b310be61c580131d321fec6ee42d78f7a10b4012838b00260e3c17c82d71dca48943f287b122ee0b4c0a38de885f300941c5801307223bc491287e50f6245dc16981471be90b5e3de842d0bc2219c16b893912a50b5e11085e1004a0e041c5838d071e0e4416682d314fa2e0c6ee82d71b8a378c2f59225057a0aec3ee87e320f6441c17c8759130225fc6d684a50bde46d41fd85d094fb178449cc5930d1d219e2a988670a6a24c2433c92300360e2c0098ef3244a1f943d89177058e0b4c7528df910ce402c0e889268f7b00842ee87bd1c22200c13947bd92720e441c78e39071610b42f08025176e1ef47eb832d057a38641978e291c5a390c50e8a7c976f0e3c71c861d01320e3471a8763055e117c71d4939871e38e41c58e2f084238ea48acf0f08423c1a216cbc1057e17842ee85d7071a0e3c2168e391c6a38ec22f892b16862e6c5b4846d08de245444589390e4a07cc3ab86cf126910b601080130bc217742eb838f072245dc3d787e3244a107c5db842d019e4afc5cd86d1125624d423c8f0f1e1a071425f8dee977b10ac5de4bc187160e3c772838d1dc23bac22f892b16862e6c5b482a2977f17bc2354bbd888a362a5dcc617085618ca491c38b071a4bc4491485d85620c14181872910b9287601280131439248e8288922976f0e3c1c8842909763c0a5dac63f0c7a2ec64a28b4312f92eb62f386331ee6212a127c5ef049d2ea601085dd174f09cc7f64ba38abe1ffa5d0c58716cd2e6e1c6838f25e52e3e1c7839127192e1695f8d7e96d30e341c78ac295df160c5b348038536200a46ac38b071e031c2c9845890072bbc401829d11aa00840098b690b1e033c5c24b699116156c5a18b9a92831cf406d934e91ef0c0412d480391ee222c0cc80210026032c1c5838f100602d45b44803968624ac06d894104120e2c1c7829d1272122431e880316d3115449348c3918641ec459459b87160e3c22a859a91ef2bbc14e8b8f1116156c5a185e10bba175c49a820916d217842ee85d7125624e445688f701b6405c7e04b9b973624e48ff892a973717842ee85d712691e76104899512da231c2d480db06de05fc5cb879d216d2e5e1c68391029e05445cac961220e26825c8c97f10ca441c4ac4b8f83320084009858d019a16345c2c38b071e35fc493488f911e441c44d4b7b83de0dfa441d24b11052dde7e185b695df2ddc57749bb96f626e43a089ba96f71cf439f89b496ef17845bd8b8116ee0d9c3474b83804a004c0a34b81842a0dac7fb4b7b86ea2dde14e8b7726a215125bbc0250026051c010838b00260e3c6af81d296d710ac77f4aef8042004c0658aee96d3121c24e899691b3236488388e296cf0e3c1c8918696cb124c23e899495df0e2c1c784590862249a46ecaef11b92d7635192b496b342cc010838b00260e3c0658452968f145c99b4b438ca60e341c780f108e92cee0fb81f1039d2c1e0f98298960b0e341c7864708e92bf61c583911e2a3bcc25f8df895df229c1e4801b0716004c442808900ee2bbc5788d2f097e337a578c4bd0976335a577c38b0722336c6a284c71a55154e0c58552936315ec2b289b09587191c23642df85be3fe216ac749042a0b549a3415b864e1a94183830503fe056c9908734958308541b381ce957f12443178e08957b4d5424f4abb890a2bba55ac0a9083903ce28d814f0632441204dc09b01e52abe3ec853a955b150c2cc49e993d248bc5a64a8fa5fe2cca541cb01090e2c22095c12b1ed129f67178e41097e3692507c159141d29ce33984b094d31a042f24a618a1a13dc5824a1f8d461abc1954a1d838e0522509c439006e0e6a508c43f1ac905ee01b817a941f1a8c2774a0d812e02da502c47d15fd280e01d839a93eb3b0c21b8eca93e31d1c2c685c293bf3b542108ed2885b277c210842d1b21277e77e84391b15271e36889e6936f4b4404343df892e49e441687f107bd1d363a68521222126ce3a084970a323e6a1efc49707bd1eae108929e8def1eac37b49a9935226cc4e6807b137d26ce03c8077144126a656989df00ea28d24cdc6af252d261e1d8938293070b8c16e8f6e92df111421f896f1d2d25de055862704e519ee33d84b092eb152499d496f92de10fc20f90351b6925be20f896f001e1fda4b7c96f12ea10fc2198447097225dc750894d1d3525de21f8e9c92eb107c21f8433088e176c3fb800d12de12e47508e9b243e3a724b7c43f083e451474f495f8ce625362a184b08f9b053c3e6927e834f05fc1aa81a6877b191c1de847291cf176c34748c5839e0e9c0e548238b5e4262401c7391f49076e1fc86dd030642042a0882303b6200c23048bb851e3ea2274c4e9078d22e610981ce90d7039c33283b121fe0fd422592f290d30a248c185bc90cb0dc40a7879a90bb07dc1a4480d8abe0fe42a0c3ff216a1502404c5250da11f262ad91188aef124c2bb47aba4e221aa0a5c74f02951e6613780a325d91dd6191926a8e671cac399872524323e8a3aec5190b7d1d5e31f87410e3b211424e8fc28e37372425f8eb68c6f17a431b47178bc21a22388c5d30bb60af496943ef966e0c7c58b43a187de) (q (ReplayFast.packedGroup 6 0x26ec0ed8433136a26b47ac89a30b36200c4a88641272a265a2cdc38d07223d644d1910712c61a6c36e85a30aba0dbc27c8fcd0f4223ac414887704222354451443383b624c44dd836f135e0e341c885a50dba10cc49c88cb0f4a1f642cd8961220e2684251859c8b3716944dd88cb135e24e43d0878709f2166c4638319029e4b8a2cec3a50b37107c476934082ab128c0aa4433937610cc2cd8b9b0b3a18f44dc459d937610cc2cd859d090a157427c8b768b3b2e6c1b789af09f23d64447869b1f9a2354470459b8dba16941b789af071a0e3c1c88f591136167434d859b0f4220a44418485272a22622cdc63d0c7e22645a1888c8867060c36e836f0422127488689af09f2211441485a50aba10cc2cd869b0f4218f431f898f168625222cdc71f233110ce27c8845106a20a4108838d072210cc38f87a10d2613cc0a6879b01b2036c2cd471f8c7a18fc2cdc88f1686166a219c4f9108a20a434d87a10c7a18fc401838d071e0e449ca894683b726ec1b789af071a0e444fa81db130a26245da8981112a3d642d1855d0dba3f044ef897e83b726bc1c6838f0722076c4c88433136a26b47ac9395134510ce0ed8991168626ec1b789af104a169436e87651272253c46588a10e3e20dc2b280d9092a1df4424881f0cc241d421980fd041a231a3b2c6dd0b4a2d0c4dd836f135e13e41c6838f0abe12442db88310eca25e43d247658d321a6c2cd87650b39209627c89ab12961d5c44e41db937613e41c58803143a18f423d81db1356252c44e856f0422438c8768e09015e209250ec9b5135a254423c8ba293eb2e6c4c889f51006287431e864112a128764dd81db126127d62d489bb06de26bc27c838d072226144c48bb513023d642ae84850dba25fc93b89dfa20e20a48e4895883b7277c2af847903b5277e1b789af12724b624c8c9bb06de26bc27c8995132e26444be85a31eb212442ae86dd111e16dc34d88310f4a26e631f8803128d26be2f085dd0bae24f24d3d12716b126761c6838f0722379c6f6845f1bc126660108013208e421c065498b841e490249ac38d071e24d246bc0db01b223845a188d68a0b1cf4282497b840e0834442414986ba05224b9c5e10bba175c1c683910d321a6c45f91071161256e18d83211639254e81f912492872da45b24939871a0e4434c869b1729238e2d385a513391fee06d80d90ff5230e1c78391118522de1c5838f170922961aa9026911f0e341c8895b220e263a2cec38d0722223a2cdc38d0722250c88389488a2f0e341c886990d36236227cc4f909ea145c5ae897a89f313d41c683910a2e13b40f884f9256a1c8c2e38b5d118e14544dc458f8542228228bc4f909ea17842ee85d71272145c45f89a10b1e446c4c5458f8a2e238c2ee85d70bc222fc27c80250716004c1c88143026a352c6ef84b51bb5145e27c84f50b364ddc4a944f989f2145c4a9897289f3145c27c89728a2f13d42f08b5d0a2e163c8c886888b1f13d45ae859c8a2f13d41c6839109da07c495a87230b1e00841c580130d9e145c7b683f48a2f145c27a8b5d114a22da4c5c515134d0b5e33682d692f7143c4c549398b6617842ee85d712a624e24bcc63b08d924d6073847492330dcc4bc4915875641f2465c63d0c7e1fee4ca8b43129d163e2c7895309f2163a27dc0db01b22ec227cc4fb09fa13e445b44fb89f6266427a89348b3713ec4cc458f89ea25cc5ae87fb0b36167448c858e8b3b167428a850d118d16764dc850f1195166e1c684f5256a0e3c1c884ed03ee1ca42ac81990b3a24542cd49799006253a452c9790a3625ea2cec0250036008400988a50b1a167435a48a589ea2d744d747fb92e6107c3fd84f5071a0e4427681f7071e4ad4394855916ba277a3fdc4f5114a25ca2cec4f5071a0e4427681f7071e4ad439485590ff616724efc595135f1fec463898b8a1a232a28bc4f516ba145c28c851d1371145e27a8b5d118e145c46549739316268427a85e10bba175c45f85150a26269c4b98935a5a224d24c5c5e10bba175c49c48ed91d2164c4c2458f91da163c4c5499989fa232a4a9c4f709fa231a49cc50f117d24d61c5838d20160fd248cc515004a006c0108013114e163c35a491589ea229695a8723071a0e44437d26309d9219e186837e8ff70e3427a839109da07f41c792b50e5e11d40fb87290ab21c8c5ae80250026145428789af133226e48c8858d2222050c476898b114a04d405a83f91aa11fd6276872324c51f1e0fd87348f7b0e2c1c887bd15fa12f42638ef085d30ba450e47bd87160e446ee8df5097637e2252c5eb24d110b6352830487f71ecc12742d7822e0cbc11387c71fad07261e5845f14261fd48bc408da05602320a4c189068902360a483c91246006c009808c82930e2c1c78149094a072416b89151de50b5e2a985e10bba175c49886d10abe24d20e4c42d0392246207dc493042203ec2dc41c985ae12940e281490f7a0e2c1c781c905a637746f4842b1bf5072616b84a503920fec0a442d782920e2c1c782d6894b05241c5838f05ae107c491802100264daa22cc9f51d690fee1c5838f13be3b3a16bd0fd177a3b942198d828293249c0a4842d05ae0dac1fd42d7885a17843478149124600841c5838f0e0e489c22c41498f7a10b40a4838b1d9e48943f08f710bc20b5a17cc20f10dd) (ReplayFast.packedGroup 6 0x33428b8025235903360ed871721e60a94009801b135e13e40f2871f03b6062438b90f30dca03341b089590b260b520f2c73f0d36053c7a941db8326004c00d820f135e1cfc0448717019a076c27c896511b607945d0859312d6157443b882d0f16215c10b8171025e1ef429584cd017a1e6a10bc717061a2e020f2c01303b6053c0a8879a832700844d7801b0e7e004c04484f9071a0e44667882d10ae40cc84f814d00e2248c29584f30d261aea010c8030026076c4d7830d06320c8418f88ff20520b7a00dc01301121c5c06681db135e13e44c2896d12322e5c5d089ab0036228410687fb0e920d7c0108193061a0c6418f837f12c225540f792828043200c0ed808912da1c5c01085dd174e23a20c9c5a50325006e0448717019a26145d089ab03b625b47f788e90302004c09a8207173626542d28b97123213e4401894f0e920d7c10c80df06fe0c3486a40138112231c4d7801300361c5c46a88a7041602245d0802512e63d3a009c1db11661c5c233871700362e840448013004b00942ae857311c9009647485691355004e04489af0026231c27c873f10ee333c10888848027009400981db0946230a012c1e5105a215c4d78089118e1cfc38b84f90bc200842ee85d7071a0e4401241e583b622ca009c1db116620b442b80890e2e26bc27c85e1004217742eb838d0722004c463873f004b22fc4b9910711621adc18988030e920d7c457886703de09cc981401383b6230c41684f9102e26bc34c84d703be20a440e853d0a7e186c0f284d3099a00941e480890a5613e40108013072240ac7868e4108be032c26f80971b2d079627c84cd01120e2c1c8852b1de100962eb861080370334012801b0042004c35a40898e2e0334012801b0042004c04484330d6902261c6839105d21c5c3a381e50112147c43741e5871a0e4417491070e2e03340ed89af09f2421c4b281e512b21b9410b85a506e21a6c0a7831911be081c09a8569030205c486a87870f121f2c3ca82f5034a0a941a7834903ee13cc397893512fa037c401894481130e341c882e9220e1c5c06689af09f202242c6859103ca256444a897b11be16941b8814f063213ec0c9c1350325022638b80cd011210cc4b840898036004c044836f0e2e03340ed8025071648444d38965112a085c03b814306ca2bc409a8cde86df1c5c219836e86cb0094009814311b9085e1b2859121e6085c0c490f1039d0dbe1748717019a0e341c78391208e4e541cb42e98e2e0334219904705d20dbc1cbc97d019a237c012801b0042004c35a8143026a26721b7c71708660794066904711be0604174897f15de238c4d7802500360084009838d071e2d0c979846f128a225406b837304121ad40a8881a85d3033479281e485bf240447d835b10b9079606681db071e0e444b2907b130103362f086890a8a07945b4841f03b60e3c1c880cd05be0ba483d85971fda1d9401085dd053e09ca174c96d08f2259a16fc1e5019a0e2c1c7836f1af1033617481e50a8a107c010838b00260e3c7ef82df208e449c0668d8d0842361216fc1e507160e3c7ef82e90a8a2da420f81db16ca0e6423c896711320e5c2108d85257e0d940c4821308260b7c45c43978a8a07945b4839908f2076c4b382e9004a004c1cb43998a8a2da45b382e903b60094009896d0b6e0e5e2c790f121e6050a174c55b0ade15943e48b67135507960f281db0bc20e2c1c783911dc63bec1cb8399097e12ec6f28eff0d1a43c417582e91d3638dc8b98ed083cb1784344845303c90dbe2c8841f257d07960f2855b0b3a2d9c1b741e583ca076c1c8838f20f6247a0f2c54503b62da40f288bd07f2230a0f2c9af0a8a2da42db855303ca0fe45e4888e83cb13e41c6839112ba441c0f245b793560fe44ca4553935e13e439f85b7105a215c939436f883e0dbc2bd855311dd1e6e1c6839112d2441c4ab459d8ade15944d5446790062ea20f2c52b011905560aa81e508cd154e2ad85531361076e2f081db0d110dbe2be857f1319076e0ed8aef17422d9c2ad836f0b3a0a845cd83911e6a4afc1c5838f053635fc4c2897d128a262432089f28b3b076c5b3855b171e07e41c88f3517422bbc4d788e911be1e6c2ce88cc8f370e341c7847908de23822cec73f09f216dc41688570e7e145c27c88a706421ada1b7c1db16ce156c5c7817907223cd45d08aef06de26bc27c859d11d2237c442873f042216ec249883511ae229c2d1838d07223f2443288d88b3b00840ed8ba100262e3c0fc817915de0dbc4d784f9004a006c2ce8985112a1cfc1058ccf09f620d43cd86b50b460e341c88fc917211e6e1c6838f090e11bc4be476596ca228423c88988b3b076c5b3855b171e07e4577832d135e1d9439f89bb160a16723b2c71f0722076c79a8b670ab62e3c0fc81ef0dc62e8457785ad065a26bc27c838d071e1d241b4837f061a402c4918a6308ea1cd42ce8693231a333a38fc5e10d19167645080b50f39166e39e8f5e8b1f0e2c1c783911dce3c1425f8dea83b7076c219892703b6114e2199047116d10ce1c5838f0b1a266422941db9262076c150858f135e076c21981830dba1cfc493888b092608444068b691255163e21981db130a1594401894f16d226543ff89430b1d10ce0ed838f071611442c984550042004c15080ca83b726bc1c6838f0722))) (q (q (ReplayFast.packedGroup 6 0x2c6072822b045a091c03a8cee8117022c49980b10b462344105822f045a01e480f891d02fe03941b98453065e0ccc23388ab12761cfc28d8115061a0c8c48d869b06c21f3413f87a2822b01e41178229071e0bb2058c9330b462344105822f045a01e480f891d02fe022c0728373045208ac08a8dff1c2a09f413d8149126e1d0414f80b112350526114801900220a8444488f3071a22aa08ac93311a2082c117822d00f2407c48e808b01ca08ac08a81491c9e0cdc1508219126e3fdc31f8741061a15cc0d287c3050e079c2f185df0bb240cc45641a58fb21e5c4188741041608bc1168079203e24740bf822b095239940d285bb124a161c49784b9074905260728149045e08ac4cd892d054224dc3a0859111e622ac49d825f04c221ea08ac93311a2082c117822d00f2407c48e808b01ca09a410f811483db07b448d421f81ca07b40a4c149123507b6117822b133624b42c888f3115624ec12f82610e7e21ea08ac011003e032c44488d1045e01e437980230456393c6b180b51cce17a483182bf0596167207cd36d01c902c62c8852681170394117822b05060a8449988f31112036404587c3050a0a0438782471236266c2c8892d11560f9c49d408b80f223cc15088890a7a039406c85a311a2082c117822d203e24740bf887f06e6178c2ef821f04561764418877f03da03fc07c8493093202cc05889210c1224ec2728e491cf6022c12481152099139639f88d1041606842dd851b11550a0e479822f045a01e480f80e504f208ac1518937043218fc7fb828308a639242728517848e246a141c30d01ca119c19188ab12760a0c48d408b845a08a470680190022145c681808b26d20f249128e848507091c0a7869b050516de114822b1cc6389c1308d1f22863b642158ecc87570eac20c4433806e44d21a2c66d227e45ca0a4c24711e501e6072822f004608ac116801100f20a841a288f3127e091c219814911a2163c1ed891706ae04cc2cec1411b5110ce03c80e5068a23cc12382a1045e08ac48e858f0866245c1538e4e8b1f119c29343458b1e0d1448d458f923603942c7863f06e608bc115899b11e624fc455891d125a1ce436d85a70b2224ec34c87a310ae0c849a64591845e08ac2c844e5845208ac2ec822d1c92383412f84e51cf9163e03c8347854224da1a2c22f045608b41a383450e524a022a9c7230a8b07c41bf44f9848e1b7a046c215214901e60728279054613e449980e506e608bc00c8229045608b400880790a8a23cc49f888907b61cec06c8211010e154c2c7891b048e053c6708cf119de0b1c1978917123a119c0468149127624bc468851b1ecd163e2f1822f0bbe08ac2ec899b125a163c49e8591864e10b22c7c15106421a64936455381ca08bc1158cf5048e182448d893b13360f9c4964545911223cc29ec07507b5145e114822b045a39241308e0c87b7178c2ef85d9115901e628b83db00f2240c03a88b480f3145c1ed807900ee22a21edc88707b6224228bc4f9126624fc39d80e50bc6177c2ec888912420364108849901fe1df4417875d115913e627c893e89f71b4c36844f99f96039413c82a3111223cc10e85d90da21b4c49d86110e6e4a6c49683e711551396193860c89bf098c7024467a6a208bc114832926f60bb2229c917123a0d444684433922e24fc1a9891c872308bc115899b0bc6177c2ec842d11910bce3a0863d207242b2072c0e511e50a7e19b82f105e63eb2072c913053a244c219893701ca0e4414f84530a4e0ca419380190022021c1178889123a245c48d88ab054e01d46854453803208a4115801108cd0e46219893701ca0dd426f40e581ca244c1c884e508a6227a272c0e512260e4424e84891325137e0728913072208a41158e5700e22224494893309b7036c31e8741042240ea26bce171c3e0b146d14467810e395a229c485112d10ce14d8912882744ac22d43db80f201ec44040e58eaa039214fc22f045a0d141a381f90e56136a072c0e512260f6c14f83ed0da10a7e1ed829f0722149c2f18023003217640088525136e170c1fa8581078e12c496a43db853e176430743ab8b02107214fc391003e177c115822d00220a7c324875121660a6406581f30b92160420e83ab1e8611521d5c01f0bbe1d442e48581083a1b3c1f6845481cb244c0728924873308a411582df9ac2355c1308cc481cb03941c885df0c02007c20c801109c903962ef8391003e106414f80e509b61c94395839701a6041c5ab904722220b7c1cc8937074318bc49f4399845208ac2ec8ced0da6183216fc5df003e1064487890712160b7c97343978e4a086c888810d074235fa1c8c0f10ca6136a0aac69d02a90e3e5c0937a871b021c03a8ce487170a84293408d832a02321b8c64d05310dbe191934686931ca4391835b16f60d221b2c3ab0ffa204c2318719247d0d8634d925085eb0d241a2862523c50ba69a691ed24f50b7e482890f0c5e244210bc49d092227820f2d2f1042e07941eb83cd1a650b5600986e90dda4d7a10bc1e51a4a0f4469441e587aa0f741ed8ede83b700c47ba41938ad215fc2b98bc4819b35ec76b819d1ba10236117822d0dde0d32044d06b0395004e27c808d0d92004a012c6a50611008639d85ba80370d74900401380420e441c781db20f6064c009801b041e26bc39f808909f2) (ReplayFast.packedGroup 6 0x3d141264013802629a21b0c0130dcd0d360099184831f004c0c74347802642a219cc01326890cde0099334866b004c34f4333802641fa198c01326c50c9600993388607004c98942f18026482a155c013223909a600986508497004c863422f80264062104c0131c3505260098fae81ab004c06a410f80263cda045c0131e71009e00980268033004c2f24011811601e400c822b002208240a4888906ea22ac0438315021d052610485e30bbe17640a48315115908a620282488293022c1258269123a0824072807904560da41ba8367054224fc46889370a4e1b6c31f8739029224b4114892f0ada396c3a6859884530a84125807906d224fc49b808b04d2247436d822b06ea39741d08925045a391c1178e4d066a0d9c46882bf069e0a9c4998579045221b47ee42a987d2183a153c58110a108a63cb8831045208ac6fe8079069e424485384850c6e24a42028e5484d30d6c03c424b8412245c187808b00f2178c117822b06ea3934153891d06be1a3a104c08b045e006411580111236082448b8303085a22ac18d838b1112021c08742098456246c0458079003200441ed824b12760c8429382a11112021c1ba810f80ea33ca045c08b021e01e41b4893e821f08241ed8269021e0c84304893a841309a4150808b01ca091c03c822f04560d9c48d888911a2266c1258209125a22ac49d80750e6e21ea134c08b01ca091c48d824b0a4d043e04585d90c22043c125c22f04560c94216410f8a2e0392045c08b01ca091c125822f003208a411585d9045a004443f891b122e266c4968303085a0bc4455893b12b62474284838b010e22241cc931700ea18441f683e91a0234246718d1104d2025415582a9199208cc087408b81ca091c48d8331060608ac11785e3003e0044216838b0196022c345433180f208ac11780e5048e246c00f8011060610b41c5836701950bc60728279045e08ac2ec822d05e10c0e1ba807885e30c0c96981f70e520d32058c0b108a9087e287821e82ef14540bb41c98bce07220adc74f02b50bb6107875c8567083c4d9429f8a464d2a143c5fd09d10a0e07783bc83bb1d3c0ee428182ae0aca13fc049194103a6009827901ca03a213ec20b2045087e10392c082ef0c7c0bb41ed872634ea0d2c4771e35060e1e492de82db0d5c92d414d840e4a820a5c73b0df905262d387d0822b18f484540f9863240da069c31f24a502c622d85890839022e1b5807880fb179c318407991e6004c03c80b101160a8444490471266034c49284930e8a01f42f185df0bb23e849a185b700f2022c058904712660a84444821100fa08a41158e25043e3982069c0b1022a01f4045807901ca0dcc117822b0b260694069909d0b4a060c07c888901b208440a580af029224a43208487215a1e7c3bc814d0f7e1f4c185885906720bc448d41498296022c05880f9111201e42c987450e121cac06985e30bbe17640b68499124207b40a4827b88960f9423641ed816203e444480d311e6084403e8229045608b472481ed1c190526058807901f22224069816d093223cc07281150422107c03e86f3045609a40a481ed1cce4c7c72f41ed81ca091c0f6416d816203e444480d3042201f4114822b1c4e087c731414b80f2022c2c980b10e8a1c243958fa1003e177c0088f270296107423984e708b5052e03c808b0b26115a07cc2a1016302c408a807d01ca08bc11588f3048e393c153858f122d02c6045891b0296149a03ec0b1011609ec492807d018e03e203ec27b124a022c03c807d208e24cc05885e30bbe1764911892121964c5207cc07d0162022c03c827b124a164c0e8906b00e2074c0978f2b02f2411c499804901ca0dcc2f1822f0bbe08ac2ec88f31156083c07c899b1236091c18a814f02da43a43c380df0f9624a47f28403127903e600988ab0162022c03c827b124a164c0e8906b00e2411c2f185df0bb224b497480f884f7022c03c807d208e24cc0588491068d03e60a8808b00f201f48238933041e08bc116901f123a012405880e506e608ac2c981d11e56074c0bc818b025e24bc0b786dd0f0e1e2c3b080df1252432c49b863f0e821e8c349869d01f101f6058808b00f201f4063859303a2104c835407d924a09f4117822d00f2407c48e80b101ea022c07283730452007c11590471266168c3a0827f06620cbc7288ea31c2e09ec2f4896f1ada3de4685805700fa21f41078fc90eba24b441a899b10ca246a13fc925045a0044746827f1ad611143fb8e8684ff08b41148e0f0456392c00f8f791a0a0984479427d868e02c2124c0e71e8d069603c874501163e8449740f98616246a069c08b216624ca058c88911e6022c03c80f90e8a3e845c08115034a034c49d892f0b4a060c07280d906e600640088087016222aa069c0e501b20c341b9822f045624ec497891b0b4a060c4cd892d01a622aa0d2c08b022a006400884670296021c48d80e5045e08ac123891711560a9c03a8cf0822b08bc1168079203e2472058c20d0f9a0cbc05840d38a120544106807521b1022e468808b00f2069484380d3002601e484389250bc6177c2ec82a104920454494934301ce0e5c2384249924a08bc1168079203e24740728937022a11ec497856b0ffd06960098011003e032c04580790bc6177c2ec9295022a1b449a18925228a35fa08ac7472125)) (q (ReplayFast.packedGroup 6 0x7fc2d585af03ea07ec60582eb0bae1a821f8c01526dd0bae2568c6b022630a417584b718c50bae1198193008a468c1d38c6718e22fc431b8c68822746e410081ff03ea07ec800811318d60fc417585dd0d9e302a1f8c113237208040ff81f503f6177435082cf04820fc2089c5dd0846044c80091b9195612cc12084b4896708cc2d785ad149e128c52644238226400417585dd183632ac21191b905d6177425a8c1b17ca0b9c63c81f50326011410081fb074e23145fd810d1946066c3364423897e320a089c193008a16ac2d781f503f616b4543811302d6090416782e70d0e16647c981ca859f08cc2d585af14a213dc5264113848240045f084b9179d04460888113098610ac65942c5982230542158c228583175434642a5888a4bf2119c2c10466138436582a50b5616bc90b8a8718b108ce16082a5057e08cc5e986750ad508ce16282c1054a1b2c1199217184d08ce21182cf0466098427a82c10d960a9415f8193008a16bc2d88691242e1a343798c3b18be459407683f523460e9c62985671e7e2fba167c2cf08470b0436582a5242e478462c42cf85821b2c16742c1858216b42d782a5189a12cc6358423181607ec10081ff03ea1b72211c2c1054a313410081ff0b5616bc0fa81fb21e21b2427486a0854b0b0415f82a505920b1c25e8423181512f63659007047a1b2c2d585af09790a9615282bf0d3a1ad411e8c4e8d6b1a74160820103fe07d40fd86b5200231ac36ec5dd0d9f12e435046b5832640f4022469d8582064c022869d0d6a40f460546b5832601140e391d08d3b0b0463091e118f218c62d585af0d962a1a167c5ab0b5e2c0c5308b0a85830b04162c2bf04790b0636785dd0c62064c0229001058a0c340ff85af0e6216c416786dd0d6a1a7416682c1239631dc18484cf01da31d234ed001059e0b1436e86b505a216bc2d8869d01da305c2678c128dbb16c4131825f186a2f44267923118610b3e162830f06360c340ff85af0e620b3c122830914a90b3e162831b061a064c02285ab0b5e16b42d886cf059e0d3c3838a7b14f229c454086d90e761bec436886310621efc8fc8c6d13860a6c52346cf861a064c022872703ea472c1bf46b5986a133c8e342c58bba0b1480085af0d6a30dc61a86cf238d1ad62d785b1061a1cc40ff86b5061203b41838675057e0b343478193008a40042d7870718f231d463b86cf899e2b6235ac2c5200216bc2d882c10d3a03b480186b51836305c6098bcf099e05ac51446b5858a0b0434e9003061a40042d782d1186e30d48e381d1099e28a234ecc0505a23092162c30d057e064c022869d059e1c1c16282d105861a7c60442c5861a1a741678193008a1c1c15f8c03058a309c34fc6750d1d1a76186873103fe091418482c1861a064c0228f2d2396477c61382c1185519b607b89bc8ca33e4c60142cf859e194460582cd1819194616882d318c10b3e6148c03059e30aa320c2c304ca457a1fdc3fb0f4d12d610081ff03ea07ec25a4631986e0b4460d45e58bca2f941e98ca2828301040a0461b8d964072300c5f70c1d17961ea83d117bd0d161978344877f16bc2d883be8a5f133c7c5434b81ee0d2a270c3f30b5616bc369852e898716bc2d68c530966325225eca87186d12d63508be502ca306a211c24118510fc62d585af150e1b2c0e88c0b02d62f3a0e8c16702d22f520c9c19303a2156c39687270b5616bc3848423097a12d426184e107da0fc2270c4e11835159e6298c5508be3142261c423097612f439681930e4e156c38481d109c23042211c72d03261c9c2ad8709200207442118c7f098e130a211d00103260744211872d0e4e156c38484c389c2305a211c1d10bca400421184c3225a2f8464f856717ee112c0258c951e86117c1f18c8c8acf08042d581f50b5a02bc0ce80f7021a272c2ae89c8832707442d585ad032618042ae8567159118062d685ab03262b1c2b88ac48bcb17942b485ab0b5a16c455b8573175517962d585ad0b622ae42ae8ab68bc3003400e814683a307441b585e50ace17842d58b508bfb1b4c29545e58c0217860e885ad0ae215741b58b4a83a316b42f081d10ae215745a541d183a216ac2d785ad168a128c5a441d183a2156c0fa81fb039e12b464f41d18bc2156c0fd842303a217942fe86018b5616b45a445fd8b56159c5a845e58aba16b42d885e5090e2eba2f2c571142917862ad872d0e4e1c222eec5ab0b5e175e364852a884716ac2118b330b5a108c2ae8b308b8713dc2878a6a888f05444c544438ae61574558443b8016459a211c443084610ec2178c92884732742118ca6888716b42d88fb3233a110c645844717e9110e2208443180116de2868cce8b4b15fc37d459d8b06412a2a2c64f0c96163a1a4c32306924bac18387210a89164601f90c2855b0b9c156458f8d06006215dc2bb02b213b22bcc7a7261115b63a086628ad71b2c346453d8022241228bc01111e513a651d8a3f09fa2d12033c06b00cd139e303801889cb1d0482d44a981de009a233d2571e960f0a229c18104161502209c49d04224082201c48921550aee27590dd0d4e0aea1edc5e90fca1f843d88f7122ee013415f86f322a90ef62ec85f70bea01bc01343a5a23e48b483d43a1818204321ccc575157d0e5e1068077207e1e121c7c7b5049d0e362fc922a8717) (ReplayFast.packedGroup 6 0x1a2e211868a8e4317ac3b5412b82563dba0c9c11303261c823aec62906991bae394875c89671bac25942718c4a09c23aec6290d511d0e377925889c3115422d840b0b3106ce01f81b309c106ee00a81ba8e6b00ec1e34271868209c2398c74f07e11cb601d83c48e4f16ac12a42bb8d52044a12dc20304b507560ea82ba8e431ba400c471f90461aac00c47199fc633040b48ccc8e2f150c8d3470f9fc63312356c59f155a1152354c6ad0d520062378c9fb0de11bf631181128de3124c50442c58a2a4b0a0ddc01d02c104de28a813702e506be16281bb035e182a375c33f016d1b9e1b086710de10bd604f82f504dd1b762ff88f68d9f1d0c38446c384b60d1c08780b68d83179c21b86b5957a212a350c1f903e6073a34ec1bf036a02da1d2c09f0c4e3fa41d2841c893f201c24f467b8cea403a305c161016d14fe0848103016d134e4168829102e207426984d50e26077c29f42b9a34a0ae40ab860a8307060c33d4679811613ca2aac18f0aa9182e01283090be6182a0c1c1830cf22c9a0c1c18309062cf233dd2ad13cd19e62438b28806b00d450645e58d361792336c66725c11946311841c8a9f153c3e3455786c2155a16ac2d5022518de31b82d1058636d231bcdc105963a4a318c0a90835186e75881691bb11796123831724cd1776155810c8b8f083c03d83de86cb12041b2913c8b6316c42e389cf15e64e0c55d45c7892e12044ea938315fd16c657a8b0913ae11fc9c18b0088eb0d34958434988221bac9c8847485630ac41ad83488b5f1d1c2c185c681d303a414c45ad851225da2d5c06900ca02da1a5c1f91f623ca43258472835b00c421c834a820311ec080416582ca06b405b4591808205922b5c51520f1159e28d873f24e63d74079452986421ae20b5c0db0c7a428a0b3c21503120d740e5406780ce14a40b581671b3d14a6671816919a1019e9778ce8807700ec03344e1807616421c6c03b0719133e01d9358813700ec04d44c3807619ea25ec03b219112d601d86c0896700ec3cc44ad80764d5a252c03b2419108e01d935287e300ec9b043d5807648621e7c03b1fa90efe01d8f8085d700ec33c42cf80763d22162c03b21f104a601d8128849700ec125429780763eea119c03b052d082601d885e840700ec7ff420180761b0a0ffc03b0411074601d8f64832700ec7c7416580763d5a09fc03b1e99044e01d8734816f00ec1014093826a14549804007a68e08f2001c007000602da01dc03b03fe17740b240458b9e0aba01dc1130bd604fc01d8439006e08cc2ee804507361f943d89176808b16c40499231027e044c1e583d7191d00ee01d8113008a2fb48cb85dd17f5011601d813f0226024c2d881d12462011460a8c1308420f2c22f8193244a1f743ac87e7239e3c746028c0700c221a20c9c03b0ca1059601d8113040212dc61b4045812600fc0c98045020e0fc47c3403b822612fc2d8809324620594089803b027e0e4c1758fbf0fba1d641679001191a32548e78c41243647c416242cf83a246a4089803b02ca04fc1758fbf0fca1ec43bb82cf046640046238bf7012a3df40198c3523de31da175d00119650b3e09f811308420b3c8008c94859f044c09f8439086e074460042c5a00232aa0ffd1e701250596089813f012616bc2d883c907960f5c8c985dd191d04fe09f8ca302ca04fc8e28ca283f7282c5c68a01090e2e7a0fac03f020e033e7cb80ce82cb0fcc049413b8baa183a089c1ff2256024a088d1cf08be46cc3f5409383260114049811317b204441d38bcc8227024c2ee8be5200212dc5f041118126044c1198193008a46545f48bdf0c6e11245ee40938126044c1328233032601142d585ad027e044409d85dd07aa320c8af841f0b2e071465d82a517f504ee0c98045009e468c1d38f5104660592088c13f022608cc0c98045027604441d39195089217740b2ccbb19322fec31b8ca2827716ac2d783c90a520f52088c193008a4004049811304ca08cc2d581f503f616b40ff85eb22be107c2ca85970e0e06640e581d1058a0594088813a83ff04fc2ee8c82827f16ac2d784e88227024c0898193008a16ac2d785ad17a2177461b816b03fe300c1008a87059e1a1c2cc813f096e30bc1e78f430c1230c461984cf16e907fe08985dd186e400425c8c3483a3064c02285ad0b6246da049c1d123c2074417581ff077e320c6518be5022630dc0178233032601142d685b1084612945fd80f7095a326422484171976024c05b91311ef912b61198637197512960ff83bf1906064c1d380448847064c0228423074e2fea211c43f19750efe65183d517ca044c61b8233072617ac1fa83a923860984430915f01ee12b45fd41ff822630dc5f28233032601141df87af0846320c0ff8bfb1efa32ea211c23308461292256c5ad0b62107c21091f4877f328c0898c3717ca0f543b683bf0847098430d8c42877f0efc6478059005e08cc0c980450b5616c403f80f501ee2de45fd915f03fe320a1eac3c9077e179464743a387ea17d430642eb8c620742100cc35095a300a0ffc44f0745074610081ff03ea07ec5ea81d10792471435083d5077e31920e8c1f503fe0bac10085af03f6108c8e286a103a2400452f8c6b077e4732211c2eb040207fc0fa81fb0846318c1f686a1200212e46354423897e400463542eb8402))))) (q (q (q (ReplayFast.packedGroup 6 0x10b614882b884a71a9410c87a50536094a0d5c1ab085a193618788db145d06ae35f82550c0e182432685170e221a045c081ff113e051413482a30f4a1c1c2878bb30356286a388c23d04aa181c216864d09d20cf428b860919da143c5208a450c5e28dc38889bf05724adc31d91988e2321ac8128e568c9b10b412a8607047a28fc274833d0c9a2e04948814500ce369c1308cd28c9b181c19e8609169a24cc11e868f11ce0ae433981eb07623f8472b8b3d0536491a216c42d04a9158613482a28a33182452086070daa1ba41b08a33147a0d4c2b090df222910b609584e882af055c01243918b5641c219dd071002e1c42129d07125a616ac33a833a82570e4493584d11ede04ac7b48253234a193437481d0867b3cc4718933285731b1435f842c84ab231419e8acd15ba2884569851911ca08f412a82b891cb2b4c51085191a3226a41508adf092e3b0a19ec50b11ca0a844d4833d1a312396285833d047a180498b48e384ca38ea462ca67115e231468c48e19ed23cc427584ed0bfe38c2338d1650d1910b60ff84230d1d0cf611e833d0a2e10b433883370d1d10b635f83ce867b0cf4300881a867b33a413186011c090ae64d486c519d219b416682d1058607442118d2119ba343419e91c084ab0a8436286bf25c2044c150860f0bee04ec18787a5085a0cf415c415d89a2095492b825702ba4d72462c8c5135122be457895b14860c7451748df8bea183a46ec8dd061f237c18d830f1461237e5108311159d137e26f8ce891bb28bc56688db862a2c5246cc7532401048e09182bc91af1d3c90047a584321d3c1bf44ff89fe1e92459c95b063a22ca46ac2f108d913fe1e484fe918b0a84309487388b611542a48650878b23141e2477f93e21a223b6c77f08a910f622b85990d0a1bfc3b642cb9d2a0b2c6e8422390e6088c21e48cd892a4bd221ec43d1dee10fc6c248cb8a464372464c5232665231e74c8ef11dca0b5c74445c38b862e4c27e8a6c8cdf356433748c59fa20e32461ca8709710b561d98407003107060fb82d4836f07040db80b6917f4bf46d240cf807e033a45ec2d322ed1bae39786ea89872c742618b1d15ce0c6451148b9a4860c5459148b788f22cfa44fcb190a1e28ba2a7c3ef144d130e190889e824f153c2614123824e048c05b48b58dfa106a459c30f14b122c64ad831115d922be57092491441187e30f86230402151a337ce2b0cde356a455c5812315229e00985988dc71d2437148a3a5b6108a37ec61f0df92266451889888ff299452e8a7708fe2a12451c9fb13fe121c5c5489188ee22420b9c173041e40c20bdc17b1425096e1f8825a91432c5c56a831b146d227e18b8a489137226c4bb489d9dae364c0cd8df08ba736640cd8df88a0f174c30744ff89fe141c536489ba1f618e244cc9fd171212245ce4217966a085c59948979bde36440cd8ed489e313c4275815912bd22564ee849d164122465b68b708e2f115438b845a911f3b3c8428e28911b2b8c5108ae1159e4b9454544039dd6421471d4389a49e2a0c92784030711222e178847291133f441014887801e40222b1c8331e82452a16ac1f10395081e3a582d4835b0f640d64093840e024a003c753000d111e281844688a7158c22945c78afe4aba2d2c3570b490bce24282f28b3b11144434137863e04da1d0c5190b8d038607083a08157189c05543498c960d22143c7470b3901ae03582868def1ce437b48878c322eb23d7c73d20850c0e03c83028cb3274c57c42539ede094c95944b98cb23bd46cd84391e2102667448ee51cd63b8404c8eea87570eac6dd84b91d6512de70887af1c7508be28b822e875712dc2628dc2815702ac1d547cd8f9a1152442c17f21c90c1e18392cd021d1d863b0861086674b34199486f90de3e14765488389ea29fa440ceb51d7635d47658ec303923afa43fd17d21363dea437ceb51aea3b2c75f85e7006e18cc84d917c87a3180c2c743cd87a23ac41e68eb88a0f141c5c9479f811613ba117c22f0ed9029e0538276898704a426144ff8f3e13fc28c8a6a8f7b08bc089471f8e3e044a1b1c74506c61b9438482d90f7a3fe2433c7450e1102a6054841690cb16ac7d44863884a349a36fc56704c21b7a289cb21048e2c42285c50b147e144c59445b78e7e4b2c2db486188461a32371c6e3022515ae103856a90bf4b44274485d95ba21462878a20906f33546d482611b4120d6521813515511d76394875c8ebf18543af4825907a1f8c425922519c5208e3ef8d0e87a30f5c1e88eae9037099412f8cfa9027080c12b480d9336495c883480784360432401c1f7015a043a39ac1bb016d18c60c786308c1741ac7008734852f0a5c30547ff88862e642b48ab2888715bc22147fb8ae615bc54647eb88461a2219ac33505a91f4e03c80128d830f6436047d18baa1a223e6c41d0a96116a3e1c3d90f691e9e1ec87a68f7b06542cb47b58bd6098450b47af9c0a38d404c8e388eb7022c08787188c3b146c8d8449fa39e117c24f40998c3a026422f875b239d1e9e02b826126391e965b8879f96de140c52d479d80321aa417592d28f3718940894799a272105a3cbc00b20e11c662f986b08e1f1c643874789814e49123bfc45b0b02469a3b6c62900311bb605382748dd31bb437484e68ecb0f547d14761a03a445a35dc73d0d75) (q (ReplayFast.packedGroup 6 0x3b492b8f3104b23d2c070c6a50d0e1d3c158825b0dfa1b9a039c0550c12000c26f8adf14422b741e4851700360afc07083e500e603d40698ad72082045469f81971c7501ce15189cd071209e469f8e3b1e223be47398e6f00e617a45df40e18006137c05e8add00aa182456f86070792006c15f83f501c203d40c78ad5092234fc71d8f11032f4c2c739418f95ba2b7c3a083c90a2e006c15f841f26a2100c54590410a8a09241fb84050d0e2b6c57188c1216a41a2070c51705463edc0c7405581c217dc02a860c82ff2cdc1908a3680ab006c15f800301c2065c1f286670cd20a842fb8255017a145c14e86c1268e3fcc838879d0562002c02a80172176176c0ff8ae115ba288456c89cd15962a2c5688ad70e7e0dcc06c817f090e3f220ffcff50286330c0ff8221064229d45a7838f13d5088651f8a43137e28e439f835283ff3b2c7108e831d7635d47638dc5044217a411d8095070a48ca0cbc31f07e9038605e85170006006c26f8add15b2089c00184df15be288457083c900360afc07083e5258e07fc69f8e3b1e223be473981972615038656f8a2115b2054456e873f041e1a6400d83f5075217d417484d92486410424e849105020ed44e68ad504321b7c06280e1004d089e26f8a2102a22b8439f820f0b460afc15086690cce27340ae83a9032e121c2498ad715aa43ec239846d080a2b2c06b8adb268e0dcc7b38a8a832f137c7618d3f1c763c44739831900e617a41fd823a82bb0a844e68a2102a22b84174927b2486205c14e934705622b2c5458ad106e603643c140bd8a2e000c05e860702ba047419e88e104b23dbc33f83610e61057600d86870a2e065c30482bf09be28845718adf15ba0f241fa83b115ae410408a862f080502f605e85f702ba0a7430640bd8792000c00d82bf09be49ac5708add14422b3c39f9243017a21d42b38ecb1c42216c9858831108a10b456f40ef88e603bc83840038a16000c28b801b0d7a13a40cbc6070c120f94351811d266607c40fe818f21fe012c3fb80e12561063e0c782a28007142c00183f4831f163c183837080071af400d84e90c0e000c3a9851702131a0c4c1858f05ce3cc418384af04d216d2001c50b0d7a181c28b83f5032e0fd400186bd0c0e1d4c28b801b09d21a8c34386830d8a163c9a886fd10ba063c2cf810908a9063e1138cec82130ee435186070b3e16641b081d104d20a8c0818109018a03043cf818f059d089e28c84511ca5000e35e86070ea6145c00d83f5044e000c42e422787ea1af43038517032f3cc4036825909d23dbc470867f06c2065a001c3c9057e33b472b88230bce10dc8428ce310961f743f287c50eee21ac16f81ad01ee20ec00180971c1638747f4900f065a19ac15b82271c2521ae1e48437057e421427483b9076247cc2a984c51b3d1d4e3a986bc903722e4521831714611d4e304850a8d3f395c45c869f14850e2615190fb07111c461ea801889bf137c98b46df8c160fd2086c21902191a9e32986a68db70c6457546c185421d4c14e9347233e41c2353c0f1053109d628b85db0d4e064c13a46a9862e3d3c52b4255851245fc12a8015056209ba34fc321062e295c4e0848714a5154e023811b027a030c01344ed89d6154c276438d82260e3435846818d520c122dac74f0f4a0dfc58382a28a7f43ec151451999f216d428c8ceb04be33f228cc26504c6381a257c7a505450c4e27383078c4218940e841978e9e096a08ec8cb0679046e95c91d3023a046c29f90d28077065c01d427ba4ae0fd212ac2891fe5056e03a820d128104668b084af001e007400b83071ec5034e2a293828037095400d80d30cae0a8445783131a32056c01782310a324c5c3338ecb1d8617a42b0868100ea03dc24384931aea28e451b827b02311a06457815b04623b2c2f48ec3262e346401782a10cae27ac4df89db0e7e1b7c10789dd0d02278c949841f02320f9486e92bb13c904661e48eb507ea0e6c9bc87e102323a0a340cec30c0a195c22e90bb0d823ea475a83e521f5158651f807513cd146600d88af0626056c68c80d304aa2b74216c2a1139a0f2476180f7090e124c6ba8ad715aa4bf4333827b1d690e3e2438b4086a7121c4719082863f0a7492b41ab853a1342069c01b115e034c11886bd02b5034e00d88af01a60c7c51040d3803622bc0698a8903562b7a069c01b115e09541e480d3063f06ac189c01b0d79034e5708acd15ba083c28d860d258e348c2fa8e591d7607fc0699239071d07fe56e9041093a4e0c4e641ab9a464c5a0adc23d1c4104ae0958a2b06262892095c31f1161006e12a86070c1206ac4798acd15ba288456f820f00360c3c352812b03fe2b3457183530d3e056a1a9c8f30c0e1b54374836115a22b6c1a992ce825704ac91a401b83562b7451082550c122b7c56688f30c0e10b435f86c5003607fe5c081ff066205b654590bd15ad006e571816d1516235c00d834f15a21b6c438442d83562172129ce3b04ca34fa0d5c2530c9a094c12a8607047a06ac98b822b085a3fca129c2550c0e182411e81ab0d4a4b34388886b09be094c28c86810ac207fa26fc81b09bd1466304889f145e29144df8a4104221d5c24e8a2d0a3207440ad867504d1227e18d8b1b13b601d424e8d3e90d72c6418d8a3e8e231a9496686070c1208f498b82530546) (ReplayFast.packedGroup 6 0x387c8428eb0816b02d456a4205841e081214ac29525550d4e1db84ea86870ecc327846c867b07e4318846e85e30bc47a3431d8fea13aa17fc7a905fd033618e80cc865b003c79d431f8e8e412a18ec19f0342354a119c63504660e42165c2cb05a60b1c6da42ff85fe3c7c24a849113ed06960d2889109224c3216fc44305bd0bf644c86f106390bee0fc81f30395048e17d82fd02461f1c05b42c98592368a18ec8cd140e11ec504431981d612a217fc7a913de2dca167c88f059e421446341bd851e0bfc0de81b1016d0b5e4cd82d7220d0c5e7158e6904c234a2179c73d25f21aea056c0ad0115048e05b83430245043e087830a85cf22247d442df8ffe15942be8ac4824f495c12b87270bf617fc0fb81f9024e13ca16bc67f231e3e22167ce411c2238e416b8e188443088431942b786c2156201dc3c5002a005c01d42818bea202a13fc00f247509d636d8a26846b206c91e41ff9ba210dc6eb4003846a000c3a8821d0b923f2c0ff8fd282ab2b3c5718ad115b6055456c41ff846a000c3a8866703fe3f2a12ccaa5138a121c54f42538e96145c10384a48007000c11ac6c901c108be30c81aa83cb079456e4227871646d2003c79b2405000e0038531000508867b9839a842f07f440141e5890e2b5a0c7c7b9142505761f7854f14960c74537412b96662cb424389e0800f0384334866702ba04ac7c9823d03ca14ac935800706d2063c22d8216840b084410589bc83cb057407083e90cd2199c295926b06fe07c425686050a2e00641bf82050d120c947e382090ab61a4c91e88b90d52290a095c15d01c219a4333852b24d607940ff812a842f088c08c412b825622cc26141ff86d21faa0f2c15d01c214ac93583e90cd20a841bf81f31f3e1a7c91e416d82da19620bfc17f15a905760ae823f0052003c7c986690cce0a748f781e4831f145c0c7859f09c21c7a0f2c0e10a562694120823d07d218141e4851706fe07c425680190c2a079434482dd0de60c947e3822f129a07fc10b8f751b763a4473f8e231ae1085e38d8ec883ff3a9c7ba8eac83cb145c00c837f03de08f489d86250559057610b86690cce0f240f286570fd61bcc1b5815d03fd085e070852b01c20fa430286690cce0f2428b865706fe08140f884ad00321a2437983251f8e08242ad869302ba2b847a78adc82bb33b44118e57086e05720ffcae115ba16dc54541e589ea03820d5c5e91efe08ea095c12b0985065e39f90150f55063e3028517064a0d842cc416d93a628144ea415d99da208c2e685e71049046659b8ad5062e2c7a08ac9e1146e2cdc56a8b3502b62cb2084c20310c90386368800281a708b4183858f057101b62fa872c80ab09c41bc801b82260f5432a400380aa01b430980030a2e038400d810911be034a084c05500da141c30980030a2e038400d82a3023243ea036c0030a2e0154070845d00360afc32b82a10cd2199c4d48d191a9234fc084811500a233a40ae83d10c2a176c0b684df00da222c87d806520e105b65698add091608d2036c06d04b6188c233415d80a245941e08611203a222c2f984df03fa2b841849242822b0a844d48d3f0cae145c15f8d2d0bce10dc08a83d10c2a176c3198839107e1f9c3d8917719d23e4c11f8241199a003c66e9179098e3ff469c8d47129a350a08ac2a1135234fc69684370bce195c28b935b22ca0a7408a883d107e1f8c3d8917719d23e4c6668019142617d40f241159eee3dec68389771a71042651f8a35093226fa070c10901ea0a8408a815d00a24b8430785f70bea137c2d88add15be038456b415d822a042415085070c26006c0ae8ec31a7e29d41208e3b04ca2b4c08c81e482bb141c309801b165634d408cc5f50b1d045608482a1144228d423f8ec31a7e09941318e3b1ce601441e181e4821326a4076c1831a7d0386107905480e72b740b68ade80ab01541208f9300a2000c00d83f5097217d4039860d01da038453a810904323802084c5170546085c7a584070b1d038602a805107ea17d4039860d0036145c076854500063e4c25c874f01c103b602a805107ea17d4039860d047e002c28b801b02120f1a039c05500a20fd42fa83a900063e4c25c827f04820f2400d82a10cd2199c30480730762038453a80ed15c22b7456c910f0e7e0572076c45d0cae12e428b80ed11720c8414e8b370f3a101c22a40ed9a323b2c75a80750bce1ad2070ca3708aa101c21188ac80e7182433386690542015402883f50bea08fc006800b04823e4c1e48003078e06ac0398add1442273456b848714e901ce1508657097201cc38788b91a323b2c75a80750b3a21bc7418275201d01ce51f8a43137e28e45188487062e3b0a033ce21210a3ad202ac01b00aa181c039806705361e947f986a505b64b4a05eca3f204a2902033c0ed07ca006c039825500aa182400182bf054609e487d806715ba2b7c4e6838915ae38ec7888e8b1f7a0bca033c0ed07ca015430482a321f6000c08a818f04a6000c02a860901da0f9415190fb022a063c18a8073052209e400d93510e9e095430380bd0a2e27a444a81010d4a09441f880e123e61a1c1b08119087a16642a9806704ca341c69c8d431a8e14d42b1418f9a323b0c2b08075251a27a208aca3f148226fc51c8741093a420c4718ec281db01cc02a8607017a145c00d83f500da))) (q (q (ReplayFast.packedGroup 6 0x6c00f80112256041c07a86cb004b3b2c72c8ec31aea3ad475d88810bce00dc1e58a130fba1f943ac8777236a454422e802482bb00440aa853d0216007c04c9331003644ac08282a102ba0dd40b08b6115d22d8c5258b5b029e1fb40d78067015a222a0b0c15d06ea00440aa853d0216007c04c9331003644ac0828161035f0a840808ec3079a0d820aec09902ba063619487a482c31514239415d82aa004458b41558132006c89581070d96269204cc01f2256041c04c84b902871b4435e41299626091c59140b19cd2284473640998036007c008807105421b4459b8b35146e2ccc39e8567041e2c7c43d90dd165d009631c8e8280370a6c00880b1061a0a8400d815d0c1a4c943e8401ba0e60044058853d061a007c085810505421afc362801b004a11cc979888b0e5617c432592e10ce60494042808303d60cf42aa8297003a22d2012c0250216007c99880b1003e004489582a123ce2cd451b8ad5161e0404599831b0566100a012c10b003e4cc400880b10a7a0c3408282a10f4a02b44458025013102b633981eb0b850266008801f0162042c99886c50d7e14f415088a30b862c9402ac01f020e021427386fd0159006e362810b003e4cc4058830d002244ac08382a10252006c3d288a30e0e170c0f586ad26a21a3a012c6bf060e015200dc6bf0d8a04a400d81d10dfe1b542ad80b1061a042c00f933100221e9451b8b3916660d3c17c401b803e41cc00880b10a7a0c34895810705421cac970932300360f240428621013200948f384b7061e4212094c011016214f408284730a8a2282058c01f002244ac0858105020e088c6bf84b9053641cc05893310d7e13c42744125a59a0c1433a801880371bf400d40b1861a0a8430986c70a8e149c30692c71116481420c84d70be60d4c4ba80b70376044c3408703240d009e9cd8a8680470a84233401f85420fcc2334011803e0a841f98613249a0044895810710e64b8425a401fa256041c22a81290162008c008810b024a007c01393310c0e229c09fc6bf0d8a1bf2013c0110252049409f80270542007c0418547083a00740858105156a02dc0b080b102861bfc38192c70575050e09480b100460e0209fc1290162008c3838380803f177c00f841c824b0a8432e402780f204fc99981eb024a042c99880b10252008c0428607004e1f4c2cc413f802204a415086c70a8e107400e84b10542151c293834d09d504a6895810708aa04fc09480b10b0e0044150840b05360de499181d10fd504fe03c81290162161c008912b0216041408382a108aa1034205854b016e0a6c991813f06fa080418c81130d8e02143ad413f85421e943638688825302c489581070a921152058d12b020e116a011d12b020e116c0828107002244ac08582a1004602dc0db818701621b2c3d240238b260a6c011810700220a840e08367094902c62a380b08047008c020810b020a04fc0948367028504a6020823f00460044895810702aa0b9436882bf083e0a843d286130d8e0f2422d845522ea13b40948a870806410405e832116822d3c2428b5282ab0a841f9861303ae1e92094ca8700cd009e1508507081e020c0134023a256042c0828107004616440e3845a804744ac0858105020e01e42f0813f0b22092c0d8845a802344ac0858105020e0a8487d847325e649bc90e90730e5e1c942f8864b0a160fcc04280832222143419992c70022008c2c89129027e4e6c01381af00f100462c7868700f20044454890d121624441a7925480471cbc19987252222107c07a8f3d0046009c1168011115223f447c831108b61384278890880471cbc19987252222008c09492b100260eac4bb818d09d219340aa450d85421cca285c10508e60a8497044f3869e1e92270cecb1c423ad46ba8e830bce497226fc7b30af110be7778ee3085e3bb2220c44116d5136604780e089af04a44af44c3a5964a2a12ac255047912be2c981d2825b07e409643018602095a08dc5ab0db9031e063811a87731894139419d833a35542e9419d9baa35f40ce8eda84272a6c24b8aa681c706340134089818e0222045c3b90115022610980888117022c07140bd854202f2256c6c909531b1c34644a5a05a1a3c36288a287570eac32d44959116069223bc4770ae615c4555448b8e061bfc3e3447f87da475a23bcb510afe2a921c4cacd07122a2a233c6c90c25110e31b84d68153152c054443d8bea182a14cd06d05321a9c5c344259d1e3b6c7528f171c863c541a2c61906890c6610086128597109478e4101a3e6040445b8b4c85930b2c70b82c91c4d04b60fe812d063109ee839827a885b19a437e43ef93ba27ac34d83ee87f7144c56e43ef87de26fa102c205235d0fbe4f3861d13d50f4601c81aa878f218c69843b39b2a37cc0cd8ed883ab43740ea43478a2e009c1a380ca856f0b84365902c815b02b499942778d06139a053c7d1228e0ada051c277014e028c39a42178766222a052c0a51115009610b8024868f0d1c09641a588ee06921a9c6ab06a50a56310829486cb18f41b243c584561b0a1e1c72f0eb90cd63a5833482cb011c0b2439789360e5a1a2c2c706890ed628685b687230f6498e438f93d20e1e947838713cd0e2e102899e815b07dc0fe80ac83430e140d0819f1a990e261a88ad0819b033444e43859b723aac0ce8d6e86c3) (ReplayFast.packedGroup 6 0x4c0458aa51436026454f86470c9e2a9c24d848d138a2a7410d91110e9a412c07390871156004427a8aa10ab62aac551846f02a2128c1d4872d09aa05e440a881f205d026624184810131004e062808322ba004a071c8470cc5004e00986d1154903160098aa501062a6c31d82a10c8e19244e28a9f1526036c50d8077041a3e343bc87fd122a118c55083a90a424ccc0f89330802716cc0098a1a81071c9431d8a1b0026031454f85a90106042c553873d0a2a04345558121138a444428f80e31542156c0a48aa30b022a7423d862f0cc2211c0adc85702b314a454541498d321b642518ba5102a205c40f87a303c640ba090ca1b0026031454f808302162a9c0ad8a8a821b286c0098121138a043454e858d01c504860418a1b00261c948888cff0a3e0a1c071929115422a8c2ad880e821b286c00980c5153e042c553847b0106043442687ae821b286c009863b018a2a7c041810b154e087406d847b0e562064402846107ee0fe455185830b5e154428f84a1174a2a82085c2a11436004c041872f0a2a038c0858a9d01a204342c18aab02422a8428f929b03e213bc2a185c082431cdc15081491389043650d8013018a2a7c15089c502162a7423e80830a2a19245498aa31dd20fe484b8efd1002147c40b867d1541042e50d801301c61604551858d1436004c041864915260dcc0628a9f0b5218ec55587370db2087494d8aa10d32128c8a740e394364464009408381062aa2062c0c501c5020e50d880900272a9404180131551020e552851b01062a9c3238121153d020e107863b168e2a6c04189c5093a042c0864083841e18ec1508013154e2aa4545851b064205640b08a9f01ce0ec482f9305015a2a749378aa30aba020a0b0c74102bb121482487ae82b32a8407193272471038e55085a70c76191c3298aa715260dcc0718aa50e820564056849d153a27140738a1b00262aa4545869906424d3430e82e910b6214c1d488190f4249bc5d285371545056655381590d32140450d924b105a2a2c42b83210d75056655480131435038e3928a1b0c8e2a9c550863b10122aa439e86990a1205544e2904b01ce2a2c190934d05e60ba442d83a9103211bc5d280e309462a74551862f0b062aaa0aac73d02930f9c54540c587620312086ca1b153e194c5498647154e1cf47e2924a821708440868f8d0216286a09ec859152504363be882f2496286a009c0130b6623440868aa7090a2a7c327864b0b1e143c2d9810d154e04f44e28485153e02b454e808b11a20cc45458a9506364a4407385b3155611dc8d5808320be2a82086c2a10c8e0962009c50f0b66052455382a10c8e004c4e28a9f15561cec08641498c761d04107850f20a504f63a0863b0e39004e552850f11a2191c3218645153e04840098aa882430a844e2873f021b420c085c0751515038e0088aa9080a2a8c2328a1b018a2a842518ba5102a446440f855b0b1a048455540c58e4a1cbc28f926480230044042c8091535004688c8a1b08ca11a43298a930c8e2a9c226858d15561ce400889c509360364106807712a50046008880681071014551865312ee10241fb8a1b041e039c3238aa70e82234428785bb1052207487b8a99018a0214041810b01c503162028aa307ee191c55387411436083c28785bb1052207487b8a9901ce119439587250e5e0434062844d027a2aac1af8708827b1014551840907ee234436c81210a762a84250867881172a6c1098499011504ee55280ad153a04ec2028aa3023e2a9c3a0849d138a4e0c4c38a1b07522a8410785030b76128c269413b954a09244e2812f893a2a9c08fcaa50542271424c80ad023e286a090c3f7080a2a8c36c90b0823f0a8412c8a9b154a048415082590c8e2a944e2821115362a7427a8a8b00ea0fa423683f7080a2a8c08f8aa10a462aa439f83210aba21dc0b9882d10524a443c5881d01e643dc093ca9705622a6208fc2a1154a2714545811f0c122a6a090c64715160484550829f0df2497c5548a9309f22a5a090ca8b05422714304811f95521cfc1f341058c122aa205fc9c50aea1cec056821107fe20bc424862f0cbd02b6248849301332a9c045c2a11389007e00d801f06ea01e40568219011602fc2ee408b803e0dd403c80ad05560df414d82190542052404c81470646049c04586128133007c04c80ad853604f4090811f101a0cac369801f225e3da41958a0f028d0266194814680ab0ee4089401f803e01040238219087a007c1508055076e3e8a02ac041008e007c00582191c02462200fc041008e086470082a1003e00963658612803f010402783f50da6007c172832a803f010414d800d0542013c1fa86d30a8e09cc005907106ea0c8c16b86d3008e0df4027800d025e17f488c81450ab6161495e84171afe28dc59b8b31101e2cba00dc2a1265a042c08282a10022007c00d80992662055429e805521ba0c9c012813b09fe1254761402580aa02641938107010600440aa80550216026407a801b0c0e007c86e933122561b142e18025110241cc148825b21f61f6a02ac01102aa042c00f8099266205842e181af02c2479c0ae82bf0022055429e810b003e0264998810505424ccc0ac81d503ee02b44458055249a0694125844280ab026436286a30022055429e84e7060e01520d7c6cb0131058680181550132)) (q (ReplayFast.packedGroup 6 0x1c82086c7290e46080c1804069851221a4032806906ee12ca085c44504b90416309901d000503e621c80f70f8503c600d83eb2679037e00d80dd87d6023a06dc18f04d5031600d8f5a817f179c21b83d9044102ee00d808e815b02543dd87731ee23f9c05d83550099026636480830d11022e5b18b6116be47fc4f640858e061bfc34383d50c19020e38186ff08461c4203dc1f9030a0ef203bd2030f120732036d09b0865018e0e9819d002101260c090448077479c070401194362a2c0318aa700262a9401d8aab0e76083c008804900da271405f849d00ea2a7403b8a9f01e23d1c3b383f71546442436c854103c2104a03bc013154a00ec555873b0a1e420a036c29b0093018c5538a930c7e2a2c0098aa5041e01244e2849d00ea15b43c080828093018c553803b1556004c552820f152618fc1cc8a9d00da2aa454580491536004403b93050ada13d4281884315421efc04c8987152e3e6454f407780922a6c0318aa70076004c5528011090a2a7c09d80e70ece4422036c03b15562a2c0098aa5041e146c19084c28093018c5538013154a01b4159804880db004c5528063154e125c1e480851515018e0098aa500762aac39d811f00c62aa43048a9b05da20bc3be82a1138a01dc107829d0105018e009811f054227145458013154a00ec555873b0a36083c2df882f0efa01d419090db254900ee545803b00da27140098aa50a1e0044468807500c62aa403d8a9b010a022c54b814f23fa0c543c392850f961c3417b8247053a2a4a045c749066e0fc2042ca9b138a01d40098aa50a1e083c5538741108a0f7c7e2816b07522a4c87d8a9e80f700ec03680631552271403a874900262a94287801111a201ec5538741108a20bc3be90af03ce422418a8a9706720fc203dc03b00da018c082406d938a004c0978aa480c70c8401d89c500ea004c552873f0a1e286485081e703be07a40b1403b80262a9428782a1154e1d040318a9b01160bb4416885700da2aa4298803b24e62a8454b90dd15160ea41d0406d80c62a6c0098aa5011608641508aa70e82143c0ee8a8b152a4a4403d831b2141018e009806d154a0a8455387410a1e08640318aa903ba2a2c54a929106360a6c4c58447029e2a8454b8523013101b61508aa7154a00440568485153a2a7c09d80e70aba1d9c5514063802200ec5508987153e004c55282a1154e1d04287820f02b900ee0098aa505422a9c3a0850f041e4aec54a829b264a0c8c5498a8b0bca2a5a009c0131542018c4e282a1154e01b427e803b25a2446455487070b061cf47e58aa3061a128c881403b80c627140369087153a0a84553821d00762a4c0098aa115360e7c24683950a0a2aa40ee9291028a3762036c063138a0a845538aab0e7200ec54980131542054427e806d153e037c04292d106ca2a6a042c013154213f403189c505422a9c555873900762a4c31f85a715521a4434c8a8b0a52214c2f289f9024d01b603189c505422a9c39c875500262a8400884712222412c9c183a900da2aa406e82e880db156c1fb80110d9a12d47e586d50a920d3c7ee8aa310da128c5574063802600440318a9b010a01b405bc755084644643f5868d0c0a1bfc38381130fde1ac2042c08500c7004c1e4806280db3e0c01dc0c5053a2a9c01d8aa900260554550403b853a2a9c3aa821d00262a840a88011151602dc54f80f105362714106807509f63f2c36884f50a4a2a6c24d80db153a43ec3b390b900da00ec19f829881b70e541f087f30fe21e44423816f0cbe4a443178369155502de545829d154e02dc062c29b138902de0098aa1041a01d406d848901fe1de43fe904f0109026619384d08027004c55485210da1004e00993711535004e0098099153e14741e48011043a1b4488c855b018a2a9c24d848d138a2a749c180e708e2421c2c083bb09c602dc1fb8aab154605e4833815b1041031688c855b0eaa026454f851d05420a7414189c5091e01dc1068a9d0b1a16045558aa30e6e1b6406e80c50d362a5c0bb8a9505620b9c3ba40dd86422a2a062c7370d6e3d8442d8855029e1e3c4208a97026e1bec4498a9480270f2400980c5138a01dc10680dd154e0a7454980d901fe1dec3c580f9152e04dc54a8a8b011e0c8c1908d1481bb0f2435986570c2503161508aa70c7e012614d8a928027004c4e282a1154e1e1442388570091004e03b820d00262a5c2cd80f9154e1e3414e877d01073ccc54940138eaa087410680770022004c122926b13361dd41758a950246035c07f877b0f1604da009c07700260364549829d154e2a2c3c28321109e099a009c20d00ee0e5c07f8aa70ef20a743df813c802318ec0418a9b00222aa400980c5154e0a843238649138a2a7c5498a1b00ee08347c6877b0ef21e2c40b87bf01f249f442c8a9715420914935830d25ee1dd494840c580260044554863b01062a6c3c2884710ae286c024c51d02b1004e0088aa901062a6c392863b11a6233c024808b01322a9454f86470ca62a9c549849b091a1cf41b989c5153a086c888904b210e14b42c084f50ab62aac55186d923761bdc34b869b0d2a18ac3168a970ba2057c3b18f2f02f2004c42d88530fb21efc8338f1d055e037482b401380222aa4041808b154a1c9454d8099153e191c553849b138a444427a8159143500460418a9b0e4a) (ReplayFast.packedGroup 6 0x6bc3ee85cf0c2e18643ac8dbf1b5e02ec1f983eb1b8a36f402d83ad0a5e11740b08dc284870f241e583d71b7a0a046e240f99b920184839917f243609e46d78dc507ae036a034cdbb006201c40348657000619a433385171b9217dc6e0823707b210dc30a81ae80d301c46dd80e10d921b1c96385470a4e348c6e080991b4e03e46e38d4d00e203846dd82431b3e17ac01886c9020a37041e483e9086a0e6c6de87dd0fca1f843d987b11ee201a46d7824d1a46195c7bb8dc8849b36ec2f582311b4d01a603880691b4e000c13085472426093212fc5e704be0e6a0c4c2150311097e12f841f2282353421f8dc084bf36ec21b8dc0840f17d415441d78d7e1bf411b4157861a19a49a38156836f39cc12f8e3a82af22bc33486670c0609b428b820726a20c3414e81b702ae4b4c46e41578cce145c1038669099e055c0eb426d8542182404786670e52058a0a8c151251109ae3a28fa081e70c8434d80f3029e091c93042578df20a8a0b2c1b902c906de12b81b70f3909a608e842e842308443484263813e43aa12ec0e100360a8a12dc67505b61a32125c24b242e2e0212cc27901ca09a2129c01b01c1092e3658b8084931c1438081128477288456e932f159d060e0c182a1165508de2118018846300bc1308236845b4d6c8b280790d121a34995808283f3031436840b183f202c2110c5f7043b1b2430641cd856e1c140e6421384261a42022c097084e01120c4c18906ba073a06ec3e907da03741f9800284370d444424213895208463a2886083f307e421c84451ce907e66b484371acd02a60fc80a9240a176c445420fa13a401423686e31169080e14891ea8403459434441ff845a0c4a0f4c20d2119075e3338252839b1d9438082b6835b1a1400c413b85aa0bc2000c32f058e17a437a861906b21f543eb87e90f5a09b4000823a823b073478084291e2503be87d89770275037632390fb01dd01fe2f3842b22b620ca002cdd1000a335403f83d7018a375203fcdd71ba2001466a807f20e609e4030917f1b62036c8ee8d4e81b7179c06d407f800a33548f38da900fe37342f7805b023a368406e87dd0eb20ebc2668dd1239e373c0d68005018a33520d6cdd50a5e374c6eb8dd1086e421415f8673267e1a3c34691570a9a1b3a06ec03d03ae375a03fc00519aa01fc06e411d800a335402ac3c90175001608e80551b42375c2f381e91a9e111442587e50eee374407b81ad107600146d8839104aa083c6d441e980aa3e4c6d041d79f7e374208fc07101c10156118803100e2375c2f381ff1ba20f647df87e11ee2075c32b86670cd2047c13288371b7201547bb8db080ab45fc1448015021a01520ebc23100e2075c1328837094e36e20ebcdd107b2047e0ff92fc823b0f646e8410b8bea0f94307407f9bae01fc20f8dd1087e10dc6a791411b9501fe6e880f503ae006c66a83c90216368403f8dcb0f6a36a415085f7023a0fa46e68059023e3e8c6dc411d853609ea03fc1e903ae006c66a810b1b4200bc1e480f507ca373402c811d1b5220dc03f87690eb2473c100411d83ae0fb46ea83e50542348c2fb92d1023a13a20f4cdd7021636842f481d7003633541e482a101ea353c87f906b10fa36a40f48dcb01ea075c00d8cd50792042c6d08dd70bd221f46d482a107da0f946918dd52666217a0f4cdd71b4217a466a81ad012a07a46d8410b83ae006c66a83c901ea375c0288dcb0bce212c3f287771f26353c41d8db104aa36a402b820f021508066fb8dce83af0804150801b19aa18040eb8dd507ba014441b8ad283af0a843008da903ae36e413182031b9a0f4c56942038542237a100cdd71b96179c100801b19aa212c3f28777054203d41018d4f20d620ec6d881e91b521e9c02b8da10ed6083e13191b91b71080e00d8cd5054203d47c98da10f6a18046d442019b960f6400d8cd4825f049c1514109851209c41bb8379025e0422027c04f008e116a0f5c01b21fd07a62fb828910ca0864151406d8bce01b47bb41e38c3206ba0a4c48b22f5038e10a81ca810f006c04340cba30213747f44013861a0a8456b8adf1442052431e80cb0da213ec570873d03ae147c56c869902a2038c3c588570ad60b14009904715c5032e5108add041e0a8456f863d0a1e4c12016c0cb1b4600b4673414985422b7c56b863d0b52288410c904108f61204368911915aa2b4c2ad90b9054e147c4048ae315b62b645708739029107763578208825717a41a2410182020a84095412f83f204ba09bc621026d07562f38bb8809315a402441cd886e11020cec5710339071e8dc803a80cb019445d41bb8a2e1d143de41b786763fca0d8c6c90fd506be2f38220823b148c08e41a58c8e21820d0c1e10aed0676107850f004102d600880b51399029620d80a50829063e21b843508423c2a0c2c1a1070a35dc0cd8dc682ef0b348af40cb805e00e466c40298052032c661417383161014228855708ae0ff4867416f87da03820b5c42d0c3d058e25a820101c1058638b863882bb00fc9b940cd819a00420adc2e5246e0514823916e808b1f9c3ac805908be01141d641599f3a03820aac751222504f690186ed039504ae095813d13ce11e44f1413d88fa124c59e413b88da0a542374137851a4c8a097c1f70965049e3a4821906fd048e163908482430a8456f411f84ca)))) (q (q (ReplayFast.packedGroup 6 0x2b3409a88a515a20d6c158818d1119015656e82a115be1d0451080110ab60d5c0a6813304fa02bc0bc81eb1e5e01ca01ecadd0ab60a8456f84e510561e543a08a210b0e2b5402a8acd043600f456881df06be4a64186812680ab4c94191830d04750126008855b15b6166402489cd00aa288201ed0e502660d3c87080af0079015656e82a115be1d040c081350a1e333c415879525f62dfc057834f007b049c10c803d002501262ad8add00222b6c2cc809315be12747e0882f0efa20a440e882d1022205c2cb805515ba2b7c7e0801110522074416881701ea28840248ad90c26095c0394055809e03d4510850f00922b6402a8ad3135207a40f3821e80ab107c2ad83c90a461a1c11e8055117e132a024c0490e260472049c5990e8a004456e820b11e6156c049849903ca2b4c3238609064a2b8408986931e9d024e0088599009e165c56d818115ba082c2ad8103023e288428785b9105220ac40e8795009247ec56c834f02822b8439f8093028a0c0c45783b481271abc0498ace828b1d1437f811282830d3c35181410d0e0e220a0c209077e19143e9411f809e082c385853907fe20b440888510991040e0278745041623cc08180af023e0ffc229882d10521b5438a8811103a21e456c8a210a1e438c2658ad70726191c22a84070e3d047e105870b104e2074414810f90a216e2081c18104163c8c0d1870b0f25013e09a8a20808f1b2c17281b9008e12f4081832b038606e402384bd0bc2013c5be8079038a1a4484e811f021d000653389a91a9233a46a38d0d1a0e0004690404f8d9606e402382e5097a051c0278210826f442c164411b823608ca08ec4fd02a104560c7811c80f707dc03d401d801a0072055c609017501963338136809f0a84055401f85ca05148b786cd06ea411c2958a1f003e092c195815f06161d247d09129220e0b04032816502b641bc92b829d037a454c2f0837b078a013c1f190bf083a10c408a413d8b1205ca03bc0770279029e3fc80a680f7061c03d41238baa085a083c1070365047e14782a2821720b4415878b0f2a05c40ef81a281f31d24900812701a103de1b1824b21e503a602b839e819b14fc17e409f83a6033200ec01d013e03a2064c03b098a00aa002c2d1059a001205fce69049e3b7a00cc605003102e6333823680ab1a1c2c98144807b006c7004037800617dc68782a10cae038468e8d15086e02e401e8cc5006e0f24405403d9a3a0a8468780031a2a02e468084370cce195c7c98ce3007a015411740b98b5a4de48bf8d131a22467c0e48cc4806f340401b81e31a3902ae324864725390246364868880a70324029407f91aa11bc3398675025901b620388d480d31b241f6839f10161f4494a853080ab0afc02a406783a6331c008405b887205ea01dc11f1a3200ec8958eb48077047c68c801b1d8600ec99682a321f61b441c7403b823e346401d8e21007a0e4c22c8ecb00363b0c32b80691aea016c741861900da08bc0d7813903320afc1e4802b065a050202dc6670cd2195c710803d0bce0e4c28b805b142606bc03387e10c2a185c15f8f711d7e17347f486f3066a1a2a034c6670cd2195c08f8d190076388401e8ecb0bce0e4c22c801b1d8600fc0788ebb07963efc3f08f711eee3a0c914826301de17147df87e11ee2195c28b81af03aa060c30a8ebf0c0a480c80783a50cee064a02dc3c907963aec2fa80d30c21015e895816e80ab17dc11582b9042501162b7857b161900e601c82d31ea900d613f809101d100ae6e080351b7600ac6a6912b08fe0382015c02b19a600d48958dba8057372402a8d9f0bd201146df843f006a36ec07b802b00e202bc07083ed00b636bc4bb8fe904f2015c1448da704c202e456a84490309015e33680710212369c1a0805704c211ac0b185ed0c21016e6e480551b3e17a421f80f7107649743bb8261107e369c7bb86570c01015601a80511b7501166e480351b7601140288d9e808b10fc07b802b006a36ec2f4887f0ee2195c22f810b1b7900d66e4843700aa334c1ec85e710961f943bb87dd0eb200d432b839300b6367c11f8f930076002c0068d4d040e20ec6de8daf008a45fc07781371b7e369c44d8f8b0eda21cc26681630a55016e2f38cd310961f943d882311b4e08840704055806a10dc32b801b00aa479c1518d9f244a1f743ac87e700b6353401f80f11b7a43ec0348dbf239e117c6d382cb051236ba034c15d089a44641c3405b80aa10dc01a91e71b3e48943ee87590cae006c151827901b6016c6d78da7265a36f407791cf071e36fc055911880b7367c01e851700c2080c2fb907322fe09e46d7807f1b7e183436281d6806b372402d8daf006a353421b8f931b3e00f40348cd307b202fc97e861504c216f46d34069806a353402d8daf1f26367c01e8437013e00fc08390eb01e236f407783cb035e097c84286150c2e1f8415f8dbf1ee248b48d385cd0176144437981ff0d21016e02d8d9f007a372421b8619048606ba02dc0351f26353201ac05b19a60f6401a8daf0b3a372201ac05b19a603dc1ec8439072603e46cf87b5244a01a46d387e51b7217dc3bb8123006a36cc33d8dbe81f3016c66980f707b210e41c9825501c208f46d38003040e36f4077849f1b7e3fa48d381950dde0ab202dcdc90bce10e401b80af072603e46d382431426) (q (ReplayFast.packedGroup 6 0x18ca002c059000a457a02ccce71c6602046d14037809a00e4019803100f200ac18686c907e60fa41e490f11e32179c8428ce7006e212c2fb8d230fc2021c32b875e809b00e401583f307da34a4715826515a900e6019803100f200ac18686c907e60fb41e48f930482027c02a86570cce19a40018605046e06c410882550c2a1bcc16e85cd107220f43f487e300723b3474b8e872266360201cc5e703b6280c66c4033806200ac1f983ed079235047778ed9006638fc7c98241013e0ecc02a8157002100ce1328176806300ac36483f307da0f2412d91ef006235047778ea30c8238fa018d1ef00561b241f983e907da00c401982451a4600e451b8321053a2e3411c8b5480732bdc11c829d15c900ce12d83c919f200cc2f392fd006f33e46738e331c06385c42585ef05de439c3ee403399f200da018c02b061a0fcc1f683f70062000c01940379a5238ac7348e97005e0bbc16184df017d00ce364821d258e17cc124804680631b2411585f71a46042404386670bb618a4192868880571b241f983e907da0f240488039006e3ae402c804d1d7a185c0158ea923de019a015c6171d6200c42f3839b0fca1ddc0338f93048235cc01580970065019e75880310bce0e6c3f08f7103b618cc1b086f30cae0afc81640398a7a01f41e4801f00aa073404f8f9307da019c01c84ad057e42146d184c71c7900e66ec8e2b1dc63bb401c8ecc80fb007c1f983ed0cae199c3348605046e18548dc802d00fa38ac04982bf0355024e36490be80fb179c00f83f3079200b41cd87e11ee201f437981b081230fb41e48ec51dde007c6f98375237238fc91287e50f6222f476c404d87da3ac401883830c723a041e486c90bce212c3ee87e11ee2013437991471d8202446b98f931f4e0f6c70f4091844a02b408b8ea904b63a4a033c61f00aa007c0e68fa7013d01360268e80806f03840338037012201a4057409181c2019c01b86690cce1b2405a81b100ae024a01bc6670cd202440d891450e0e236401b40918542345436484f501d2041401b800301ba423c122816d03f6099c3db86b880cf038436486c701220384364914900aa02bc6918cf30c260f2410e85f3040e344468792c71a2a3474124812f04f203e466280670222036c8788d1301963402057c45b0172113405740b988a202d607080550cce00dc3348593036102be68a8d1b1a1e130425d84c70076345c01586c90ce6451c7fd900d018e04149c7851f080a145c00c838e81570dec85c8530814f34dc0f683c681271c1c116408f81b20834123814f19ee05d421c90c50f19023636687ea8117044c14e810c810f19a405c407181560382030c1bb1a45010e14e8ff280831a74875403f950e0b3a013c3c30dd61c62007c1f903ea037c007801b228635fc01385071ed600fa013d143001e35fc00d80270bb6054c01fc53f0831009e8a1800f1afe145c013813f09cd009e007914307e612e41118d7f0036151c0a9921f004e1062007c01b0126003c043806100be006c04783c9018a03c403880410d964ccc2e18ef91ce600fc57c8afb13a2136c3ab82268083003c00d8153110e0314078851722861b1c2a38a8f09521a2423a808522c2488201fc08d0075003e007801b011e0f240628a37008600fc0209143014e022c30d81691be6354c6d182a506364212045c01b011e0f240628043007e450c7758d911c763c4404682a4801f010c01f8041001e031405d83750116004444b86cb151d022e1ba809f0ab60dec1f5801b02ce072c17d834b08de02bc04585d51f4502be1f983c922860afc9a88a8f0805022e15e81370115029e0648eb081270bfc1f580cc811b02341e4912b010e010c51b831b0805023603091e7036d002e005801504a20cca039d17b014e165202ac4ad010a011a028ca8724d608d2027c6bd0075011e36487d10439011609d888a807b01440018797047d00862ad8021008a0dac5c0803d208e2b6c2af8adc808b1f24022403d842a062c0468047039d00862be80210f922a42010c41f0ff500262ad8add0092002401e8ad50b0e0084057804f139a0a8456f9041092e1014979822901ce2b4c82f801b0bf20864305404f804202bc56e803d15aa126424e81e515a62b7c2028ac30c120f047f8402195c62b7401e8ad50022082c02789cd093212740f28ad315be101456183a907622b6427b8021105a20ac40b88110f2a41dc0d38acf15a20ac483d8acd0942171a027cae315ba00f456a801104160a845108adf208204d4287819d092e1014073810b10562b4c82f801b061a1e5407081a909e614aa01ec493092204844e640098092004456e820b0ab600f44e680090b0e2b5405a804f00aa03f40f080d921c22b2c3a0829d15bd0156105877d105e043a004c03d139a0124299801115ba082c47888f50ab62b8c39d9091105220ac41787bf0ffa1e54420877d00aa2b341ab901b026201cc56a85a502723f3c38a86d702963eac0f0817d016603fc0048acb0126418456b409388c236dc20080592199002642c8009050901ce39d81a121dd015656e803d0092167c510801115c642444158795041623cc2ad8135114a2b441ad82b10dde065486084dd111a2b3c15a8329029e087c03889a901c2148c954840b09cd00f6024801115ba082c2ad82a10432288456f84e510561e5401e8ae300aa) (ReplayFast.packedGroup 6 0x18c2ed86cb0b3e165c3fb820901ee003414e801104de225c01384110201001e365860d0fa20df43b2801506461b2c30685f50be617b42a392c70d8e348c17282d9057e00041bd801f000a0dd400180850dc61b9494384ab004a0a8c20f83c921f6018c0038035003a0e7432882ce804b003c16f8d471c863c5c73b8e71005e17a4130842508d609e405140218646010a00fc6cb0006050a002c6cb06ea02ec002861300060a844d4822d26ce299c0764005804a0a8432b800505ca0b6417182bf0d9618442fa85f30baa02ec80e837500f20004001888b21f603bc06b81f303fa03ac2e588830ec200a44d480111a4200ac66e8d0719d2352467d819b033e08bc07d83fa8003000400ac6cb09520b0434690bf0bc6021a002c6cb0ce1000636582e1000a08b400a82a1000a02ec365935b05ca0b6417182e10332000c0aa8215031201dc00040158d96184c002c2e105ca007c0e986cb0042007c30280150c86176c17082e505f607040e98005079201e416c82e3057e1b2c00186d1042a0c8c07181672202062c0c38a73053a09bc018803702d613bc6bf803e806f1b2c00186b10786199420b40318d960f9405480270291008636380850d11007e00282e50d96000c00f800f0c1a0e8c02583a700f62b0200fc6050542001417080790d96000c04386690cce176c00f8325005a09ac104914103ea10ec0da81bf07ea00847d9806b004e1a74145809a80430ec41b7838c803f1b2c30282e100f200c200bce9f1d163c347888ed5025638ea002c2e505c21b2c00f8017000a0b8403c86cb004200ca015c9c7139a26fc4ec89dd01e627aa010c0c305c2164c84e900508a205ac010401785c201e417282d90d96000c1f2839d22560224015844f1bee030c59d86a100661a1484e92a3250e4cfc1a3801700de0ef406a806080671f448b680870c1900ae17082e50d96007e25787d122da183400ac2e100f2021a002c2e100f20b9400a800507ca0e7403f84490896074a00ac2e105ca006c1f590fb05460fac85d8f9f23b60bea002c2e100f204f400182e505b20b8c365805307ea0ec41d186470cd2108c022933f0259000e034803307d2005400286c90006015410e80470be6114422d80a10055000e019801f0d92199c33487eb0a2e181404386e1000a000c0ee92950a55000e0628003053a204a00fc6c90cce19a43f580150a2e181404382090d261b841f48005084601b410880c509ea0c3400f91b905c242742ad85930b1a022c29581dd053a0fbc01b82050f9e00e201bc835169e2d04243803680731ae4102885316222cf41fd87c080671b2410080c5000a1b2405581048057145c0118325079d008e9638547054643ec010c6e3083900561508207000a1b2401183ed00aa0874963854708b611442f993830182107437187d0800b001440586c90be217649ad85d50132446404e800587d2145c0158033002a00e4002859f0b2e1bfc381854306920f5411b81ad0c8e12b2002c033000a1b248b687d10a2e021c02a400587d2008428b8033007202a400a90fb0ab600ac00283f307da1b2427a86ff0e0e1c0c10a8b81061a46e408d8055003e191c0d283cf0396108c1b7869322d2253401e805907de013401bcda319b236ac130803680b3016401b83ef062e01d425f8d3c80b30fbc026c49316222c8456e8075011d00f601e83ef092628fa01ec3ef1486065c51f403987d20054015851711aa19cc9ca85d6802b00cc00a8055006600ac3648073000a00841f68d7f01a21bfc38183d50e0e145c0da824b0cce021c314829d05e9005600a802b020100560198975002a00e4019802b0b3e1c0c02a8021000a0fcc1f680d11996199c004803d0cde099413089a5011602c201ed1b9053a00f201cc03300aa181428b86c90b1600c200ac03300aa0084015800507e60fb436484f50b2a10547d984170412332c00a87990d2619bc01b826504c2269436e80b0806f2b8456e8197139900ce01980470c0a00cc28b86c9006100ce01080330a2e0c941f680050446219c30280d106da024c04340338056008400283ed0d921d2410e92c7009a088c2f982690dc6028445a402b8a3e1b2488c80550cce02da010c021054200ac02a831e80570a840234021854200141f983e907da1b2469192c70a8e01549c182231f4e029c08a802b1f261f7c01081d91dd900ae1118fa7022a3e4c0098101062d0016019802b0d920014150821d258e17cc1248126800b00e401b80330056001402680dd020101363a486c90a2e0fa410e92c705fa17cc091824901d6083a01cd119006f00cc015800500aa1c1c06e8fcb020100ce36480470c0a145c018d16d010d00ae0188047006208742f980550d921b1c2a392c70a7a00141f4911900564e0c08040318a7a1b2433386690c0a08dc01881b10066147c05b403384121a4c2ad830d146e2cdc30e8b328063199c302853d0cd208dc04982e1011a00b684e820880570bf423686e301490016002802b1f2609048f7809f00aa46e406e402b87d20014364853d00560244016821d258e151c36385f3068602943718046805b01f406e402b8a7a00141f986c9061a0374691821d19f217cc0918ae103fa0c2413a40058d920fcc1f483c9005600c403c8033007201342f38037005a0e6c3f287e10ede3dc40028cf90bee348c04386570c2a))) (q (q (ReplayFast.packedGroup 4 0xc26c40078002000c03880070002000c12e40078002000c0068001000e1afc00580130012000c00780e08027000400191db01c1002600080570c0e115413c80e50d7e1b1400081d70dfa0a44092400784f2039400080030026001c37481d104b20a3432986751fb63f643a181ef0322483c0708057020e115400740078012001c99690fb001e44ac001800104a6221c0a986bf0d8a0ddc083887308b611540e886fd09e20a4c3e682968013004c3038007265a43ec00e9003001e44ac001800104a6221c00486c511ae20241bf815903e207cc1c7845b08aa232400a895f226e13a400b401d80ca034a00ac27901ca1a0c13b81ff06e1004e0008003001b02ec07040098006071a003c00100060382002c0570003000c36891b9000a0a6c00286cb05424b1c30685f527061b1c691801b003e0dd403c80010006004c9878011017a1a341728323006602145dd813507f636b2002c01f000a0dd403c80010d960c340018015057e0b9400386570c0a021c30a800d083e0094191829d0042156c004801d1c0a39e41e88dac803b0fec00e8128804b176c012400d800203440064025805a1a22006c00300020dd400f801505ca1b2c18680630ab6003425c8b33166e007635c901307150036001800106ea007c00a82e5000e00143028079010e) (ReplayFast.packedGroup 3 0x39147088d5d035e179c04a80b300b500568d084ec8027000c00380010cce002c33484230efe013a006c2a102a6114422a91db00be0174020400b8016001400a8d7f05420024001800101c20fac44380070026007400b800c803b0464547803a802f172c18e81ef228e49d453940138006002400080e107d64374006c003001600140048001000e004c14e86d104f6003200ac0030542145c33486670846002400c86fd0016000400280e107d6221c00380150e3208d401d89a5151e4d9c4af831c802b1abc009817f0da2230a009c03b134a1682006c051097205fa005c0030002038415080ce800b0014004c2a10002)) (q (ReplayFast.packedGroup 2 0x1c2938033000a000400180e1001e006c0a980070c1a17d42f9861300ae151c96385270106008c2284005800e00040018657054219a43338517084600241e480190c2a00140708153110e0fac005841f0efe0034313840b038e0a7413d801302ae43ac22d886112be0afc00a8a87009200442018d8f210a) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25117 : (runProg 6 (evenMask 217) (s25117,get4 s25117 0) p25117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h22 h42 h76 h84 h86 h88 h96 h104 h106 h116 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25117 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4874,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1896,(R Z6096 u118 118),Z1896,Z1896⟩,⟨(R u113 Z2636 113),Z7178,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z165,(R Z3974 u76 76),Z165,Z165⟩,⟨(R Z1150 u24 24),(R Z5046 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2036,Z6551,Z2036,Z2036⟩,⟨(R u122 Z2992 122),(R Z7427 u104 104),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4208 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1376,(R Z5289 u84 84),Z1376,Z1376⟩,⟨Z2248,Z6781,Z2248,Z2248⟩,⟨(R u122 Z3210 122),(R (R Z7801 u104 104) u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4604,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,Z5779,Z1659,Z1659⟩,⟨Z2376,(R Z6994 u104 104),Z2376,Z2376⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1925,(R Z6163 u118 118),Z1925,Z1925⟩,⟨(R u113 Z2739 113),Z7233,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4036,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5082 u22 22) u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2083,(R Z6635 u104 104),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7614 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4274 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R (R Z5348 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2274,Z6834,Z2274,Z2274⟩,(R u127 Z3248 127)⟩,⟨⟨Z691,Z4680,Z691,Z691⟩,⟨(R Z1760 u106 106),Z5813,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2401,Z7042,Z2401,Z2401⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1941,Z6272,Z1941,Z1941⟩,⟨(R u63 Z2826 63),Z7278,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z277,(R Z4100 u76 76),Z277,Z277⟩,⟨Z1289,Z5180,Z1289,Z1289⟩,⟨(R u42 Z2147 42),Z6713,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u116 Z3105 116),(R Z7667 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4312 u22 22) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1482,(R (R Z5395 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2319,(R (R Z6867 u104 104) u118 118),Z2319,Z2319⟩,(R u63 Z3272 63)⟩,⟨⟨Z713,(R Z4738 u76 76),Z713,Z713⟩,⟨Z1813,Z5863,Z1813,Z1813⟩,⟨Z2492,(R Z7111 u104 104),Z2492,Z2492⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,(R Z5016 u76 76),Z973,Z973⟩,⟨Z2001,Z6452,Z2001,Z2001⟩,⟨(R Z2883 u24 24),Z7345,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z4160,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u122 Z1327 122),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨Z2223,Z6748,Z2223,Z2223⟩,⟨(R u127 Z3152 127),Z7736,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4456,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1532,Z5555,Z1532,Z1532⟩,⟨Z2351,Z6920,Z2351,Z2351⟩,Z3325⟩,⟨⟨(R u15 Z732 15),(R (R Z4790 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1844 u52 52),Z6008,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2537 113),Z7139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4880,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,Z6120,Z1901,Z1901⟩,⟨(R u116 Z2690 116),(R Z7186 u118 118),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3986 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1156 88),(R Z5054 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2040,(R Z6563 u118 118),Z2040,Z2040⟩,⟨(R u122 (R (R Z3012 u106 106) u114 114) 122),Z7448,(R u122 (R (R Z3012 u106 106) u114 114) 122),(R u122 (R (R Z3012 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4230 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1392 u95 95),(R Z5307 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2252,Z6806,Z2252,Z2252⟩,⟨(R Z3227 u118 118),(R Z7810 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4612,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5792,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2383,(R Z7009 u104 104),Z2383,Z2383⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4931 u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1929,Z6188,Z1929,Z1929⟩,⟨(R Z2750 u118 118),Z7243,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4054 u76 76) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1241,(R (R Z5086 u22 22) u86 86),Z1241,Z1241⟩,⟨Z2109,Z6655,Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z7636 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4282 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1433 96),(R (R Z5378 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6841 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u127 Z3253 127)⟩,⟨⟨Z696,Z4694,Z696,Z696⟩,⟨Z1765,Z5827,Z1765,Z1765⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7057,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,(R Z4966 u76 76),Z923,Z923⟩,⟨Z1955,Z6331,Z1955,Z1955⟩,⟨(R u127 Z2841 127),Z7296,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z291,(R Z4114 u76 76),Z291,Z291⟩,⟨Z1294,Z5189,Z1294,Z1294⟩,⟨(R (R u42 Z2159 42) u58 58),Z6721,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u122 (R u116 Z3111 116) 122),(R Z7676 u118 118),(R u122 (R u116 Z3111 116) 122),(R u122 (R u116 Z3111 116) 122)⟩⟩,⟨⟨(R Z510 u106 106),Z4348,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1496 u95 95),(R (R Z5408 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2329,(R Z6876 u118 118),Z2329,Z2329⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z717,Z4763,Z717,Z717⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,⟨(R Z2504 u104 104),(R Z7116 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R Z5021 u76 76),Z1038,Z1038⟩,⟨Z2019,(R Z6468 u104 104),Z2019,Z2019⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7355 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u122 Z1333 122),(R Z5226 u84 84),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2235,Z6759,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z7746 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z581,Z4492,Z581,Z581⟩,⟨(R u96 Z1539 96),Z5621,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u42 Z2355 42),(R Z6930 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3351⟩,⟨⟨(R u15 Z736 15),(R (R Z4796 u22 22) u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u116 Z1852 116),(R Z6024 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2548 49),Z7147,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z6132,Z1911,Z1911⟩,⟨(R u116 (R (R Z2697 u84 84) u114 114) 116),Z7197,(R u116 (R (R Z2697 u84 84) u114 114) 116),(R u116 (R (R Z2697 u84 84) u114 114) 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4010,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R Z5069 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2044,Z6588,Z2044,Z2044⟩,⟨(R u122 (R (R Z3017 u106 106) u114 114) 122),Z7568,(R u122 (R (R Z3017 u106 106) u114 114) 122),(R u122 (R (R Z3017 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4250 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R (R Z5323 u22 22) u86 86),Z1397,Z1397⟩,⟨(R u42 Z2256 42),Z6820,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3235 63),(R (R Z7825 u104 104) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5802,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2390,(R Z7017 u104 104),Z2390,Z2390⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R (R Z4939 u22 22) u76 76) u86 86),Z864,Z864⟩,⟨Z1933,Z6200,Z1933,Z1933⟩,⟨Z2774,(R Z7255 u118 118),Z2774,Z2774⟩⟩,⟨⟨Z249,(R Z4072 u76 76),Z249,Z249⟩,⟨Z1262,Z5160,Z1262,Z1262⟩,⟨(R Z2134 u106 106),(R Z6667 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,(R Z7645 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z465,(R (R Z4296 u22 22) u86 86),Z465,Z465⟩,⟨Z1455,(R (R Z5385 u22 22) u86 86),Z1455,Z1455⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6846 u118 118),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3258 127)⟩,⟨⟨Z704,Z4708,Z704,Z704⟩,⟨Z1796,Z5832,Z1796,Z1796⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7071,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R Z4975 u76 76),Z960,Z960⟩,⟨(R (R Z1971 u104 104) u118 118),Z6416,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R Z7325 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4126 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1302,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1302,Z1302⟩,⟨Z2197,Z6731,Z2197,Z2197⟩,⟨(R u116 Z3115 116),(R Z7705 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4360,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,(R (R Z5414 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2342,Z6893,Z2342,Z2342⟩,(R u127 Z3298 127)⟩,⟨⟨Z721,(R Z4775 u84 84),Z721,Z721⟩,⟨Z1823,Z5964,Z1823,Z1823⟩,⟨(R u49 Z2524 49),(R Z7121 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R Z1071 u86 86),(R Z5030 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6488 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7365,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,(R Z5272 u84 84),Z1355,Z1355⟩,⟨Z2240,Z6766,Z2240,Z2240⟩,⟨Z3175,Z7754,Z3175,Z3175⟩⟩,⟨⟨Z588,Z4556,Z588,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5757,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u42 Z2360 42),Z6972,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3372⟩,⟨⟨(R u79 Z743 79),Z4860,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1860 116),Z6056,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7154 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4899,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1920,Z6151,Z1920,Z1920⟩,⟨(R u49 Z2707 49),Z7222,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4020,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1181 u95 95),(R (R Z5076 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2048,Z6612,Z2048,Z2048⟩,⟨(R u63 Z3024 63),Z7592,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z429,(R (R Z4260 u22 22) u86 86),Z429,Z429⟩,⟨Z1404,(R (R Z5336 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2260,Z6824,Z2260,Z2260⟩,(R u63 Z3241 63)⟩,⟨⟨Z671,Z4644,Z671,Z671⟩,⟨(R u42 Z1730 42),Z5807,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2397 u106 106),Z7027,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z888,(R (R (R Z4944 u22 22) u76 76) u86 86),Z888,Z888⟩,⟨Z1937,Z6220,Z1937,Z1937⟩,⟨(R Z2779 u22 22),Z7267,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4086 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1283,Z5168,Z1283,Z1283⟩,⟨(R u42 Z2140 42),(R Z6683 u118 118),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7653 u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4304 u22 22) u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1470,(R (R Z5389 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2312,Z6858,Z2312,Z2312⟩,(R u63 Z3266 63)⟩,⟨⟨Z708,Z4716,Z708,Z708⟩,⟨Z1800,Z5857,Z1800,Z1800⟩,⟨Z2476,Z7107,Z2476,Z2476⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u84 84),(R Z4989 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1975 u118 118),Z6432,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2862,Z7338,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z308 15),Z4140,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u122 Z1318 122),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2214,(R Z6741 u104 104),Z2214,Z2214⟩,⟨(R u63 Z3127 63),(R (R Z7716 u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4436,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1525 u22 22),Z5499,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2347,Z6907,Z2347,Z2347⟩,Z3318⟩,⟨⟨(R u15 Z727 15),(R (R Z4784 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨(R u113 Z2533 113),(R Z7130 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z3884,Z160,Z160⟩,⟨Z1129,(R Z5042 u76 76),Z1129,Z1129⟩,⟨Z2032,Z6516,Z2032,Z2032⟩,⟨(R u113 Z2953 113),(R Z7390 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4198 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,(R Z5281 u84 84),Z1369,Z1369⟩,⟨(R u42 Z2244 42),(R Z6772 u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3199 u58 58),(R Z7777 u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z618,Z4576,Z618,Z618⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5764,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2364,(R Z6980 u118 118),Z2364,Z2364⟩,Z3392⟩,⟨⟨(R u79 Z748 79),Z4865,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,Z6083,Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z7163,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4877,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1897,Z6104,Z1897,Z1897⟩,⟨(R u116 Z2678 116),(R Z7181 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z174,(R Z3976 u76 76),Z174,Z174⟩,⟨(R Z1151 u24 24),(R Z5047 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2037,Z6552,Z2037,Z2037⟩,⟨(R u122 Z2995 122),Z7429,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4214 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1388 u95 95),(R Z5299 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2249,Z6782,Z2249,Z2249⟩,⟨(R u122 Z3215 122),Z7803,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4606,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5781,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2377,Z6996,Z2377,Z2377⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4923 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1926,(R Z6164 u118 118),Z1926,Z1926⟩,⟨(R u113 Z2743 113),(R Z7236 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5083 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2084 42),(R Z6636 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3050 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4276 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1421 96),(R (R Z5350 u22 22) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2276,Z6835,Z2276,Z2276⟩,(R u127 Z3249 127)⟩,⟨⟨Z693,Z4684,Z693,Z693⟩,⟨(R Z1761 u114 114),Z5823,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7046 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1942,Z6276,Z1942,Z1942⟩,⟨(R u127 Z2834 127),Z7283,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z282,(R Z4104 u76 76),Z282,Z282⟩,⟨Z1290,Z5182,Z1290,Z1290⟩,⟨(R u42 Z2149 42),Z6714,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u116 Z3106 116),(R Z7668 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4320,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1492,(R (R Z5403 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2326,Z6869,Z2326,Z2326⟩,(R u127 Z3291 127)⟩,⟨⟨Z714,(R Z4745 u76 76),Z714,Z714⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,⟨(R Z2501 u104 104),Z7112,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,(R Z5017 u76 76),Z978,Z978⟩,⟨Z2002,Z6456,Z2002,Z2002⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7346 u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z4168,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u122 Z1329 122),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2224,Z6752,Z2224,Z2224⟩,⟨(R u127 Z3153 127),(R Z7741 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z569,Z4460,Z569,Z569⟩,⟨Z1533,Z5556,Z1533,Z1533⟩,⟨Z2352,Z6921,Z2352,Z2352⟩,Z3326⟩,⟨⟨(R u15 Z733 15),(R (R Z4791 u22 22) u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1846,Z6011,Z1846,Z1846⟩,⟨(R u113 Z2538 113),Z7140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4881,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1905,Z6124,Z1905,Z1905⟩,⟨(R u116 (R Z2694 u114 114) 116),Z7190,(R u116 (R Z2694 u114 114) 116),(R u116 (R Z2694 u114 114) 116)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3988 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2041,(R Z6564 u118 118),Z2041,Z2041⟩,⟨(R u122 (R Z3013 u114 114) 122),(R Z7469 u104 104),(R u122 (R Z3013 u114 114) 122),(R u122 (R Z3013 u114 114) 122)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4234 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1393 u95 95),(R Z5308 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u42 Z2253 42),(R Z6811 u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3232 63),(R Z7813 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4616,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5793,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2384,Z7011,Z2384,Z2384⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4935 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,Z6192,Z1930,Z1930⟩,⟨Z2755,(R Z7250 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1242,(R (R Z5087 u22 22) u86 86),Z1242,Z1242⟩,⟨(R Z2130 u106 106),Z6656,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z7639,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4284 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5379 u22 22) u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6842,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u127 Z3254 127)⟩,⟨⟨Z697,Z4696,Z697,Z697⟩,⟨Z1770,Z5828,Z1770,Z1770⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7061 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,(R Z4970 u76 76),Z924,Z924⟩,⟨Z1957,Z6336,Z1957,Z1957⟩,⟨(R u127 Z2846 127),(R Z7300 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4116 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1296,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1296,Z1296⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z6724 u104 104),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u122 (R u116 Z3112 116) 122),(R Z7680 u118 118),(R u122 (R u116 Z3112 116) 122),(R u122 (R u116 Z3112 116) 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4352,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1497 u95 95),(R (R Z5411 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2330,Z6884,Z2330,Z2330⟩,(R u127 Z3295 127)⟩,⟨⟨Z718,Z4764,Z718,Z718⟩,⟨Z1819,Z5938,Z1819,Z1819⟩,⟨(R Z2505 u104 104),Z7118,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R Z5023 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2022,Z6472,Z2022,Z2022⟩,⟨Z2912,Z7357,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u122 Z1334 122),(R Z5238 u84 84),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2236,Z6760,Z2236,Z2236⟩,⟨(R u127 Z3164 127),(R Z7749 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z585,Z4496,Z585,Z585⟩,⟨(R u96 Z1542 96),Z5643,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2357,(R Z6939 u104 104),Z2357,Z2357⟩,Z3352⟩,⟨⟨(R u15 Z737 15),(R (R Z4797 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u116 Z1854 116),Z6031,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2551 49),Z7148,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4896,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨(R u116 (R (R Z2699 u84 84) u114 114) 116),Z7215,(R u116 (R (R Z2699 u84 84) u114 114) 116),(R u116 (R (R Z2699 u84 84) u114 114) 116)⟩⟩,⟨⟨Z194,Z4014,Z194,Z194⟩,⟨(R u88 Z1165 88),(R (R Z5073 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2045,(R Z6604 u104 104),Z2045,Z2045⟩,⟨Z3018,(R Z7571 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4254 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R (R Z5325 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u42 Z2257 42),Z6821,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u63 Z3237 63),(R (R Z7828 u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4634,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,⟨Z2394,(R Z7018 u104 104),Z2394,Z2394⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z879,(R (R (R Z4940 u22 22) u76 76) u86 86),Z879,Z879⟩,⟨Z1934,(R Z6208 u104 104),Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R Z7258 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z258,(R Z4076 u76 76),Z258,Z258⟩,⟨Z1264,Z5161,Z1264,Z1264⟩,⟨Z2135,(R Z6668 u118 118),Z2135,Z2135⟩,⟨Z3071,Z7646,Z3071,Z3071⟩⟩,⟨⟨Z471,(R (R Z4298 u22 22) u86 86),Z471,Z471⟩,⟨Z1456,(R (R Z5386 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2295,(R Z6849 u104 104),Z2295,Z2295⟩,(R u127 Z3260 127)⟩,⟨⟨Z705,Z4710,Z705,Z705⟩,⟨Z1797,Z5833,Z1797,Z1797⟩,⟨Z2454,Z7095,Z2454,Z2454⟩,Z3498⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z961,(R Z4983 u76 76),Z961,Z961⟩,⟨(R Z1972 u104 104),Z6420,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),Z7333,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4127 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1305,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1305,Z1305⟩,⟨Z2210,Z6736,Z2210,Z2210⟩,⟨(R u116 Z3117 116),Z7707,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u15 Z525 15),Z4388,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1507,(R (R Z5415 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2343,(R Z6894 u104 104),Z2343,Z2343⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z722,(R Z4776 u84 84),Z722,Z722⟩,⟨Z1825,Z5980,Z1825,Z1825⟩,⟨(R u113 Z2530 113),Z7122,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,⟨(R Z1072 u86 86),(R Z5031 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u104 104),Z6495,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7378 u104 104),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z349,(R (R (R Z4190 u22 22) u84 84) u86 86),Z349,Z349⟩,⟨Z1356,(R Z5273 u84 84),Z1356,Z1356⟩,⟨Z2241,Z6767,Z2241,Z2241⟩,⟨Z3177,Z7759,Z3177,Z3177⟩⟩,⟨⟨Z589,Z4568,Z589,Z589⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5758,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u42 Z2361 42),(R Z6975 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3375⟩,⟨⟨(R u79 Z744 79),Z4862,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 Z1864 116),Z6063,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7156 u104 104) u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1922,Z6152,Z1922,Z1922⟩,⟨(R u49 Z2717 49),Z7228,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5078 u22 22) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2049,Z6616,Z2049,Z2049⟩,⟨(R u63 Z3025 63),(R Z7605 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4262 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R (R Z5337 u22 22) u86 86),Z1408,Z1408⟩,⟨Z2261,Z6825,Z2261,Z2261⟩,(R u63 Z3242 63)⟩,⟨⟨Z688,Z4674,Z688,Z688⟩,⟨Z1735,Z5809,Z1735,Z1735⟩,⟨Z2398,(R Z7029 u118 118),Z2398,Z2398⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z889 u22 22),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1938,Z6244,Z1938,Z1938⟩,⟨Z2806,(R Z7273 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z272 u22 22),(R Z4088 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1285,Z5170,Z1285,Z1285⟩,⟨(R u42 Z2141 42),(R Z6684 u118 118),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3096 u52 52),Z7655,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z480,(R (R Z4306 u22 22) u86 86),Z480,Z480⟩,⟨Z1479,(R (R Z5391 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2316,(R Z6861 u118 118),Z2316,Z2316⟩,(R u63 Z3267 63)⟩,⟨⟨Z709,Z4724,Z709,Z709⟩,⟨Z1808,Z5858,Z1808,Z1808⟩,⟨Z2477,Z7108,Z2477,Z2477⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R Z5012 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6436,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2873,Z7339,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z309 15),Z4144,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u122 Z1321 122),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2217,Z6742,Z2217,Z2217⟩,⟨(R u63 Z3128 63),Z7723,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4440,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1527 96),Z5512,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2348,(R Z6910 u104 104),Z2348,Z2348⟩,Z3320⟩,⟨⟨(R u15 Z728 15),(R (R Z4785 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1833,Z5995,Z1833,Z1833⟩,⟨(R u113 Z2534 113),Z7131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1141,(R Z5043 u76 76),Z1141,Z1141⟩,⟨Z2033,Z6535,Z2033,Z2033⟩,⟨(R u113 Z2955 113),Z7412,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,(R Z4200 u84 84),Z375,Z375⟩,⟨Z1370,(R Z5282 u84 84),Z1370,Z1370⟩,⟨(R u42 Z2245 42),Z6774,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3200 u58 58),(R Z7797 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z619 15),Z4584,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5765,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u42 Z2365 42),(R Z6985 u104 104),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3394⟩,⟨⟨(R u79 Z750 79),Z4868,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,Z6084,Z1885,Z1885⟩,⟨(R u113 Z2633 113),(R Z7165 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,Z4878,Z758,Z758⟩,⟨Z1899,Z6108,Z1899,Z1899⟩,⟨(R u116 Z2679 116),Z7183,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z180,Z3980,Z180,Z180⟩,⟨(R Z1153 u24 24),(R Z5051 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2038,Z6555,Z2038,Z2038⟩,⟨(R u122 Z2998 122),Z7434,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4218 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1389 u95 95),(R Z5301 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2250,(R Z6786 u104 104),Z2250,Z2250⟩,⟨(R u122 Z3216 122),Z7804,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4608,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5783,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2378,Z6997,Z2378,Z2378⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4924 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1927,Z6172,Z1927,Z1927⟩,⟨(R u113 Z2744 113),Z7240,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z5084 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2095,(R Z6640 u104 104),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z7623,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4278 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R Z5373 u22 22) u86 86),Z1424,Z1424⟩,⟨Z2285,Z6839,Z2285,Z2285⟩,(R u127 Z3250 127)⟩,⟨⟨Z694,Z4686,Z694,Z694⟩,⟨(R (R Z1762 u106 106) u114 114),Z5824,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7048,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R (R Z4951 u22 22) u76 76) u86 86),Z917,Z917⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,⟨(R u127 Z2837 127),(R Z7285 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z286,(R Z4106 u76 76),Z286,Z286⟩,⟨Z1291,Z5183,Z1291,Z1291⟩,⟨(R u42 Z2151 42),Z6719,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u122 (R u116 Z3108 116) 122),(R (R Z7671 u104 104) u118 118),(R u122 (R u116 Z3108 116) 122),(R u122 (R u116 Z3108 116) 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4336,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1494 u95 95),(R (R Z5404 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2327,Z6870,Z2327,Z2327⟩,(R u127 Z3292 127)⟩,⟨⟨Z715,(R (R Z4752 u22 22) u86 86),Z715,Z715⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,⟨(R Z2502 u104 104),Z7113,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R Z5018 u76 76),Z984,Z984⟩,⟨Z2015,Z6460,Z2015,Z2015⟩,⟨(R (R Z2885 u24 24) u52 52),Z7349,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z4172,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u122 Z1330 122),(R Z5213 u84 84),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2229,Z6753,Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z7743,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨Z1536,Z5572,Z1536,Z1536⟩,⟨(R u42 Z2353 42),Z6922,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3335⟩,⟨⟨(R u15 Z734 15),(R (R Z4793 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u116 Z1847 116),Z6012,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7145 u104 104),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4890,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1906,Z6128,Z1906,Z1906⟩,⟨(R u116 (R (R Z2695 u84 84) u114 114) 116),Z7191,(R u116 (R (R Z2695 u84 84) u114 114) 116),(R u116 (R (R Z2695 u84 84) u114 114) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3992,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R Z5064 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2042,Z6580,Z2042,Z2042⟩,⟨(R u122 (R (R Z3015 u106 106) u114 114) 122),(R (R Z7472 u104 104) u118 118),(R u122 (R (R Z3015 u106 106) u114 114) 122),(R u122 (R (R Z3015 u106 106) u114 114) 122)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4238 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,(R Z5309 u84 84),Z1394,Z1394⟩,⟨(R u42 Z2254 42),Z6813,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3233 63),(R Z7818 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4620,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5794,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2388,Z7012,Z2388,Z2388⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,Z6195,Z1931,Z1931⟩,⟨Z2764,Z7251,Z2764,Z2764⟩⟩,⟨⟨Z244,(R (R (R Z4060 u22 22) u76 76) u86 86),Z244,Z244⟩,⟨Z1259,Z5149,Z1259,Z1259⟩,⟨(R Z2131 u106 106),Z6659,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7641 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R (R Z4290 u22 22) u86 86),Z455,Z455⟩,⟨Z1447,(R (R Z5382 u22 22) u86 86),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u106 106),Z6843,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3255 127)⟩,⟨⟨Z702,Z4700,Z702,Z702⟩,⟨Z1788,Z5830,Z1788,Z1788⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7063,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,(R Z4973 u76 76),Z940,Z940⟩,⟨Z1959,Z6404,Z1959,Z1959⟩,⟨(R u127 Z2847 127),Z7320,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z295,(R Z4124 u84 84),Z295,Z295⟩,⟨Z1299,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1299,Z1299⟩,⟨Z2189,Z6726,Z2189,Z2189⟩,⟨(R u122 Z3113 122),(R Z7690 u104 104),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z512,Z4354,Z512,Z512⟩,⟨(R Z1499 u95 95),(R (R Z5412 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2338,Z6889,Z2338,Z2338⟩,(R u127 Z3296 127)⟩,⟨⟨Z719,(R (R (R Z4768 u22 22) u84 84) u86 86),Z719,Z719⟩,⟨Z1820,Z5956,Z1820,Z1820⟩,⟨(R u49 Z2510 49),Z7119,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R Z5025 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2024 u104 104),Z6476,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7360 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4184,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1335,(R Z5245 u84 84),Z1335,Z1335⟩,⟨Z2237,(R Z6762 u118 118),Z2237,Z2237⟩,⟨(R u127 Z3165 127),(R Z7750 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z586,Z4500,Z586,Z586⟩,⟨Z1545,Z5753,Z1545,Z1545⟩,⟨Z2358,(R Z6964 u104 104),Z2358,Z2358⟩,Z3357⟩,⟨⟨(R u15 Z741 15),Z4817,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u116 Z1858 116),Z6032,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2594,(R Z7152 u104 104),Z2594,Z2594⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4897,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1918,Z6140,Z1918,Z1918⟩,⟨Z2700,Z7216,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z4016,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,(R (R Z5074 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2046,Z6608,Z2046,Z2046⟩,⟨(R u63 Z3019 63),(R Z7581 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4256 u22 22) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1402,(R (R Z5327 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u42 Z2258 42),(R Z6822 u104 104),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3238 63),Z7833,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4636,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u42 Z1723 42),Z5805,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2395 u106 106),(R (R Z7020 u104 104) u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z886 u22 22),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1935,Z6212,Z1935,Z1935⟩,⟨(R Z2777 u22 22),Z7260,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z262,(R Z4082 u76 76),Z262,Z262⟩,⟨Z1267,Z5166,Z1267,Z1267⟩,⟨(R u42 Z2137 42),Z6675,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z3092 u52 52) u58 58),Z7647,(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4300 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1464,(R (R Z5387 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2300,Z6851,Z2300,Z2300⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z706,Z4712,Z706,Z706⟩,⟨Z1798,Z5853,Z1798,Z1798⟩,⟨Z2465,(R Z7100 u104 104),Z2465,Z2465⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R Z964 u84 84),(R Z4985 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6424 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2855,Z7335,Z2855,Z2855⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4128 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1315,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1315,Z1315⟩,⟨Z2211,Z6737,Z2211,Z2211⟩,⟨Z3124,(R Z7713 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4408,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z5479,Z1510,Z1510⟩,⟨Z2344,Z6896,Z2344,Z2344⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z723,(R Z4780 u84 84),Z723,Z723⟩,⟨Z1827,Z5984,Z1827,Z1827⟩,⟨(R u113 Z2531 113),Z7123,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3598⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R Z1074 u86 86),(R Z5032 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,Z6500,Z2029,Z2029⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7381 u104 104) u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z353,(R (R (R Z4191 u22 22) u84 84) u86 86),Z353,Z353⟩,⟨Z1364,(R Z5274 u84 84),Z1364,Z1364⟩,⟨Z2242,Z6768,Z2242,Z2242⟩,⟨Z3197,(R Z7761 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z590,Z4570,Z590,Z590⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5762,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2362,Z6977,Z2362,Z2362⟩,Z3378⟩,⟨⟨(R u79 Z746 79),Z4863,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1866 u104 104),Z6064,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7158,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4913 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1923,Z6155,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z7230,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5079 u22 22) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2050,(R Z6624 u118 118),Z2050,Z2050⟩,⟨(R u63 Z3037 63),(R Z7612 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4266 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R (R Z5338 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2262,(R Z6827 u118 118),Z2262,Z2262⟩,(R u63 Z3244 63)⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1751,Z5811,Z1751,Z1751⟩,⟨(R Z2399 u106 106),(R Z7032 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z4947 u22 22) u76 76) u86 86),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1939,Z6247,Z1939,Z1939⟩,⟨(R u63 Z2814 63),(R Z7274 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4092 u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1286,Z5178,Z1286,Z1286⟩,⟨(R u42 Z2143 42),(R Z6695 u118 118),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z3097 u52 52) u58 58),(R Z7660 u104 104),(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨Z491,(R (R Z4308 u22 22) u86 86),Z491,Z491⟩,⟨Z1480,(R (R Z5393 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2317,(R Z6863 u104 104),Z2317,Z2317⟩,(R u63 Z3269 63)⟩,⟨⟨Z710,(R Z4733 u76 76),Z710,Z710⟩,⟨Z1809,Z5859,Z1809,Z1809⟩,⟨Z2478,Z7109,Z2478,Z2478⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,(R Z5013 u76 76),Z969,Z969⟩,⟨Z1977,(R Z6443 u118 118),Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7341 u118 118),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z314 15),Z4152,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u122 Z1323 122),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2218,Z6743,Z2218,Z2218⟩,⟨(R u63 Z3140 63),(R Z7725 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4452,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1529 96),Z5546,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u42 Z2349 42),Z6912,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3321⟩,⟨⟨(R u15 Z730 15),(R (R Z4786 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1836,Z6000,Z1836,Z1836⟩,⟨(R u113 Z2535 113),Z7132,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632⟩⟩,⟨⟨⟨Z162,Z3886,Z162,Z162⟩,⟨Z1142,(R Z5044 u76 76),Z1142,Z1142⟩,⟨Z2034,Z6547,Z2034,Z2034⟩,⟨(R u113 Z2956 113),Z7423,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4202 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1371,(R Z5287 u84 84),Z1371,Z1371⟩,⟨(R u42 Z2246 42),Z6775,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3203 u58 58),(R Z7798 u104 104),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z620 15),Z4592,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5775,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u42 Z2366 42),Z6987,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3395⟩,⟨⟨(R u79 Z751 79),Z4872,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,Z6088,Z1893,Z1893⟩,⟨(R u113 Z2634 113),Z7176,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4879,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,Z6112,Z1900,Z1900⟩,⟨(R u116 Z2681 116),Z7184,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3982 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z5052 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2039,Z6556,Z2039,Z2039⟩,⟨(R u122 Z3004 122),(R Z7446 u104 104),(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4222 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1390 u95 95),(R Z5303 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2251,Z6788,Z2251,Z2251⟩,⟨(R u122 Z3222 122),Z7808,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4610,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5784,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,(R Z6999 u118 118),Z2382,Z2382⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4928 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1928,Z6184,Z1928,Z1928⟩,⟨(R u113 Z2745 113),(R Z7241 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4052 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R (R Z5085 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2096,(R (R Z6648 u104 104) u118 118),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7633,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4280 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1427 96),(R (R Z5374 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2289 u106 106),Z6840,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3251 127)⟩,⟨⟨Z695,Z4688,Z695,Z695⟩,⟨(R (R Z1763 u106 106) u114 114),Z5826,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,(R Z4960 u76 76),Z922,Z922⟩,⟨Z1944,Z6328,Z1944,Z1944⟩,⟨(R u127 Z2840 127),Z7295,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z288,(R Z4108 u76 76),Z288,Z288⟩,⟨Z1293,Z5186,Z1293,Z1293⟩,⟨(R u42 Z2154 42),Z6720,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u122 Z3109 122),Z7673,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4340,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1495 u95 95),(R (R Z5406 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2328,Z6874,Z2328,Z2328⟩,(R u127 Z3293 127)⟩,⟨⟨Z716,Z4762,Z716,Z716⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨Z2503,Z7114,Z2503,Z2503⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5019 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2016,Z6464,Z2016,Z2016⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7351 u118 118),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4174,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u122 Z1332 122),(R Z5222 u84 84),(R u122 Z1332 122),(R u122 Z1332 122)⟩,⟨Z2230,(R Z6757 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z7744,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z580,Z4484,Z580,Z580⟩,⟨(R u96 Z1538 96),Z5612,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u42 Z2354 42),(R Z6925 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3341⟩,⟨⟨(R u15 Z735 15),(R (R Z4795 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,Z6016,Z1848,Z1848⟩,⟨(R u49 Z2547 49),Z7146,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4893,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1907,Z6131,Z1907,Z1907⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),(R Z7195 u104 104),(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4000,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R Z5065 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2043,Z6584,Z2043,Z2043⟩,⟨(R u122 (R (R Z3016 u106 106) u114 114) 122),Z7479,(R u122 (R (R Z3016 u106 106) u114 114) 122),(R u122 (R (R Z3016 u106 106) u114 114) 122)⟩⟩,⟨⟨Z406,(R Z4242 u84 84),Z406,Z406⟩,⟨Z1396,(R (R Z5318 u22 22) u86 86),Z1396,Z1396⟩,⟨(R u42 Z2255 42),Z6819,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3234 63),(R Z7823 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5795,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2389,(R Z7014 u118 118),Z2389,Z2389⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,Z6196,Z1932,Z1932⟩,⟨Z2767,Z7252,Z2767,Z2767⟩⟩,⟨⟨Z247,(R Z4068 u76 76),Z247,Z247⟩,⟨Z1260,Z5159,Z1260,Z1260⟩,⟨(R Z2133 u106 106),Z6660,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z7643,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R (R Z4294 u22 22) u86 86),Z459,Z459⟩,⟨Z1452,(R (R Z5384 u22 22) u86 86),Z1452,Z1452⟩,⟨(R Z2293 u76 76),Z6844,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u127 Z3257 127)⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨Z1789,Z5831,Z1789,Z1789⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7070,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,(R Z4974 u76 76),Z941,Z941⟩,⟨Z1968,Z6408,Z1968,Z1968⟩,⟨(R u127 Z2849 127),Z7321,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4125 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1300,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1300,Z1300⟩,⟨Z2191,Z6727,Z2191,Z2191⟩,⟨(R u116 Z3114 116),Z7692,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4356,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R (R Z5413 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2340,Z6890,Z2340,Z2340⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z720,(R Z4774 u84 84),Z720,Z720⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R u49 Z2514 49),Z7120,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3577⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R Z1070 u86 86),(R Z5027 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u104 104),Z6480,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7363 u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4188,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5269 u84 84),Z1343,Z1343⟩,⟨Z2238,Z6764,Z2238,Z2238⟩,⟨(R u127 Z3166 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z587,Z4554,Z587,Z587⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5755,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u42 Z2359 42),Z6971,(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3359⟩,⟨⟨(R u79 Z742 79),Z4859,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1859,Z6052,Z1859,Z1859⟩,⟨(R u49 Z2610 49),(R Z7153 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4898,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1919,Z6148,Z1919,Z1919⟩,⟨(R u49 Z2706 49),(R Z7220 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4018,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,(R (R Z5075 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2047,Z6611,Z2047,Z2047⟩,⟨(R u63 Z3023 63),(R Z7590 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4258 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R (R Z5331 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,⟨(R u63 Z3239 63),(R Z7844 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,Z4640,Z669,Z669⟩,⟨(R u42 Z1729 42),Z5806,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2396 u106 106),Z7022,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1936,Z6216,Z1936,Z1936⟩,⟨(R Z2778 u22 22),(R Z7265 u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4084 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1268,Z5167,Z1268,Z1268⟩,⟨(R u42 Z2138 42),Z6676,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3094 u58 58),(R Z7650 u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4302 u22 22) u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1465,(R (R Z5388 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2301,(R Z6856 u104 104),Z2301,Z2301⟩,(R u63 Z3265 63)⟩,⟨⟨Z707,Z4714,Z707,Z707⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨Z2475,Z7102,Z2475,Z2475⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z965 u84 84),(R Z4987 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6431,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2859,(R Z7336 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨Z1317,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨Z2212,Z6738,Z2212,Z2212⟩,⟨(R u63 Z3126 63),(R Z7714 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,Z5484,Z1519,Z1519⟩,⟨Z2345,Z6905,Z2345,Z2345⟩,Z3317⟩,⟨⟨(R u15 Z726 15),(R Z4781 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1829,Z5991,Z1829,Z1829⟩,⟨(R u113 Z2532 113),(R Z7126 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3602⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,⟨Z1075,(R Z5033 u76 76),Z1075,Z1075⟩,⟨Z2031,Z6512,Z2031,Z2031⟩,⟨(R u113 Z2952 113),Z7388,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,(R (R (R Z4192 u22 22) u84 84) u86 86),Z366,Z366⟩,⟨Z1366,(R Z5277 u84 84),Z1366,Z1366⟩,⟨(R u42 Z2243 42),Z6769,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3198 u58 58),(R Z7764 u118 118),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z591,Z4574,Z591,Z591⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5763,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2363,Z6978,Z2363,Z2363⟩,Z3380⟩,⟨⟨(R u79 Z747 79),Z4864,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7159,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z4915 u76 76),Z811,Z811⟩,⟨Z1924,Z6156,Z1924,Z1924⟩,⟨(R u113 Z2738 113),(R Z7231 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4034,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R (R Z5080 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2053,(R Z6632 u104 104),Z2053,Z2053⟩,⟨(R u127 Z3045 127),(R Z7613 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4268 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5343 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2273,(R Z6832 u104 104),Z2273,Z2273⟩,(R u63 Z3247 63)⟩,⟨⟨Z690,Z4678,Z690,Z690⟩,⟨(R (R Z1759 u106 106) u114 114),Z5812,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R Z2400 u106 106),Z7041,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1940,Z6255,Z1940,Z1940⟩,⟨(R u63 Z2815 63),(R (R Z7276 u104 104) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,(R Z4098 u76 76),Z275,Z275⟩,⟨Z1288,Z5179,Z1288,Z1288⟩,⟨(R u42 Z2145 42),(R Z6696 u118 118),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u122 (R u116 Z3099 116) 122),Z7662,(R u122 (R u116 Z3099 116) 122),(R u122 (R u116 Z3099 116) 122)⟩⟩,⟨⟨Z502,(R (R Z4310 u22 22) u86 86),Z502,Z502⟩,⟨Z1481,(R (R Z5394 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2318,(R Z6864 u104 104),Z2318,Z2318⟩,(R u63 Z3270 63)⟩,⟨⟨Z712,(R (R (R Z4735 u22 22) u76 76) u86 86),Z712,Z712⟩,⟨Z1812,Z5861,Z1812,Z1812⟩,⟨Z2479,Z7110,Z2479,Z2479⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R Z5015 u76 76),Z972,Z972⟩,⟨Z1978,(R Z6444 u118 118),Z1978,Z1978⟩,⟨(R (R Z2882 u24 24) u52 52),Z7343,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4156,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u122 Z1324 122),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2219,Z6744,Z2219,Z2219⟩,⟨(R u127 Z3151 127),(R Z7734 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1530 96),Z5551,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2350,(R Z6915 u118 118),Z2350,Z2350⟩,Z3322⟩,⟨⟨(R u15 Z731 15),(R (R Z4789 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1843 u52 52),(R Z6004 u104 104),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2536 113),Z7133,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3633⟩⟩,⟨⟨⟨Z164,(R (R Z3911 u22 22) u86 86),Z164,Z164⟩,⟨Z1145,(R Z5045 u76 76),Z1145,Z1145⟩,⟨Z2035,Z6548,Z2035,Z2035⟩,⟨(R u113 Z2958 113),Z7424,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4204 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1375,(R Z5288 u84 84),Z1375,Z1375⟩,⟨Z2247,(R Z6777 u118 118),Z2247,Z2247⟩,⟨(R u122 Z3209 122),(R Z7799 u104 104),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4600,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5777,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u42 Z2367 42),Z6993,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3397⟩,⟨⟨(R u79 Z753 79),Z4873,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z6095 u118 118),Z1894,Z1894⟩,⟨(R u113 Z2635 113),Z7177,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25117 ok25117)
