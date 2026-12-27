import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 7748371178268217606156) (lf 57349)) (node (lf 6715398561535624495238) (lf 136352529055820) (lf 8560199070791429079082) (lf 6715398561535624495238)) (node (lf 7047159881) (lf 8855446054063609479208) (lf 7047159881) (lf 7047159881)) (node (lf 7852597349) (lf 8043744299713359953998) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624369291) (lf 3473761) (lf 9002947933666353479692) (lf 13624369291)) (node (lf 33538124849165) (lf 116553870049296) (lf 8707854095871248138296) (lf 33538124849165)) (node (lf 44535523155985) (lf 1008922871206674476) (lf 44535523155985) (lf 44535523155985)) (node (lf 129758144315562) (lf 1062926485121916940) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 14295408773) (lf 136352529055760) (lf 990873288056700948) (lf 14295408773)) (node (lf 1499191) (lf 1008922871206674448) (lf 1062964968028831826) (lf 1499191)) (node (lf 121510330785941) (lf 1008919572671742004) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135041812513980628) (lf 990906273606893648) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6936696433977169445004) (lf 878307492130979886) (lf 8560226089090658467876) (lf 6936696433977169445004)) (node (lf 33538661785629) (lf 8265069172313467502620) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555767837) (lf 9150593972437638709312) (lf 53332555767837) (lf 53332555767837)) (node (lf 1843393) (lf 846770192460890120) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1335435) (lf 3342661) (lf 765688908372852748) (lf 1335435)) (node (lf 2751766537) (lf 1008923977362178134) (lf 7674692309255023198258) (lf 2751766537)) (node (lf 12175328519692063703115) (lf 109955995041836) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1892455) (lf 9298167936022699835476) (lf 1892455) (lf 1892455))) (node (node (lf 10470137994) (lf 3482023) (lf 7674584206371291693076) (lf 10470137994)) (node (lf 3154452497) (lf 1116988373152940048) (lf 8560226102284798001212) (lf 3154452497)) (node (lf 62128917192721) (lf 864786790262145070) (lf 62128917192721) (lf 62128917192721)) (node (lf 131957302051044) (lf 990882084351082532) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12416376981) (lf 981891931620196380) (lf 6936741473815424745508) (lf 12416376981)) (node (lf 66524279136309) (lf 1135039055815114768) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430126278) (lf 954863182198439990) (lf 14430126278) (lf 14430126278)) (node (lf 16712114409) (lf 1098999263142862940) (lf 16712114409) (lf 16712114409))) (node (node (lf 1319063) (lf 116561319460916) (lf 6936741474914936373286) (lf 1319063)) (node (lf 516143) (lf 92364077367336) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 8043735289215570313288) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326217) (lf 101160975794184) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 8117396131735627300876) (lf 11074117765)) (node (lf 127555698237606) (lf 85764859985936) (lf 9003056040948131495986) (lf 127555698237606)) (node (lf 6241755211) (lf 102259682132012) (lf 6241755211) (lf 6241755211)) (node (lf 66527500509225) (lf 9150666047623862812768) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140957193) (lf 3375485) (lf 7674647256766074994708) (lf 1140957193)) (node (lf 1466419) (lf 105558217064464) (lf 7674755370644922777670) (lf 1466419)) (node (lf 12470512453668972429395) (lf 7896107279136445759534) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507057856721) (lf 1062947375842844722) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550643867) (lf 1080971124227833896) (lf 8560090981101837107236) (lf 12550643867)) (node (lf 16711622825) (lf 963856087935975452) (lf 16711622825) (lf 16711622825)) (node (lf 12691792317210438565960) (lf 8265105217603160948794) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14020088513050675216444) (lf 747678904554258440) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1843361) (lf 107214866579514) (lf 891803991590617126) (lf 1843361)) (node (lf 47834058006599) (lf 1008898681950601256) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517712) (lf 9298239987019668127816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 1062958370958917640) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 891789697939456012) (lf 9740205138888510980100)) (node (lf 3020251173) (lf 900812289282998288) (lf 7748542339243313807416) (lf 3020251173)) (node (lf 100949364644900102929465414) (lf 963880277192015916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063176) (lf 129749620613128) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013756563) (lf 95668450738192) (lf 846758099712180244) (lf 12013756563)) (node (lf 29140480991253) (lf 113254932774928) (lf 9002956974950468698186) (lf 29140480991253)) (node (lf 6241820755) (lf 1135009369000722484) (lf 6241820755) (lf 6241820755)) (node (lf 66528305913909) (lf 936857580520210502) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86322065875085) (lf 116561319460908) (lf 8117414159328276348964) (lf 86322065875085)) (node (lf 35738222026805) (lf 7379562406379015110684) (lf 35738222026805) (lf 35738222026805)) (node (lf 120960977617050) (lf 1116998268757835840) (lf 120960977617050) (lf 120960977617050)) (node (lf 1007727) (lf 990882084149297160) (lf 1007727) (lf 1007727))) (node (node (lf 92370051022980) (lf 927851487487967304) (lf 7748461266753439596586) (lf 92370051022980)) (node (lf 8486466154191170060422) (lf 9298023796645367906344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925349) (lf 1008923970718318668) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 6051198665889813790732) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 9002749775282748817420) (lf 155655)) (node (lf 8486322024707295297670) (lf 1008919577168183374) (lf 9002956957358282653738) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 9298239969427482083368) (lf 48933703852041) (lf 48933703852041)) (node (lf 893029) (lf 8855419053356566134862) (lf 893029) (lf 893029))) (node (node (lf 24740957921293) (lf 3162467) (lf 1044912086343942156) (lf 24740957921293)) (node (lf 1433647) (lf 131948911886352) (lf 7674737350748855124028) (lf 1433647)) (node (lf 62128917192783) (lf 1008923970718318636) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930605) (lf 936830092729516052) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691175955) (lf 107212853051420) (lf 9003056024455457079316) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 981902372551442448) (lf 9003056058540317540434) (lf 93696104730989123407757334)) (node (lf 120960574963860) (lf 1080980466318344244) (lf 120960574963860) (lf 120960574963860)) (node (lf 7986798647) (lf 115455096979538) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414155484147122316) (lf 963877534318641198) (lf 8707809048879858073636) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 8043744272225569259548) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556749) (lf 954873077803089992) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 1044928579017981960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3260743) (lf 6789203536828359393292) (lf 1089541)) (node (lf 57727112224777) (lf 1135024766928781398) (lf 9002857882564526833714) (lf 57727112224777)) (node (lf 12175328519692063694858) (lf 119852807651372) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7047274535) (lf 8855419057754612645974) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3178869) (lf 8707601874500905631764) (lf 3154255887)) (node (lf 7583686673) (lf 116553870114832) (lf 8560235109484052758588) (lf 7583686673)) (node (lf 101553901350691461164236816) (lf 8264961095818015064110) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211023) (lf 91265841168422) (lf 7584211023) (lf 7584211023))) (node (node (lf 101165808402580) (lf 1135014318951071772) (lf 7748398213060121411620) (lf 101165808402580)) (node (lf 35737953542185) (lf 7822176177757792567324) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211594469526) (lf 8265105215404137693238) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905574121656) (lf 738667307118723080) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1237135) (lf 131954482479156) (lf 6936777503711955402790) (lf 1237135)) (node (lf 12953559225) (lf 981877083783659560) (lf 12953559225) (lf 12953559225)) (node (lf 1135030266232520916) (lf 9298113886230101524552) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326221) (lf 891816085010481160) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 7305757406889440149516) (lf 1006706695)) (node (lf 90068884532267570048622626) (lf 927827290380009488) (lf 7748479288848530505784) (lf 90068884532267570048622626)) (node (lf 59928551710733) (lf 900825483422728236) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487591464) (lf 81370235961352) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 8707664924895688933396) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 1080969471201902608) (lf 7748569368537659473990) (lf 102816619585683)) (node (lf 120410953392339) (lf 8855401021365870575662) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 101161445818424) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111115) (lf 107214061027372) (lf 7305739405685070168100) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 1116978477548273692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987481672) (lf 7822320312737077985344) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16980549869) (lf 891794094777597960) (lf 16980549869) (lf 16980549869))) (node (node (lf 417827) (lf 1080971125435793466) (lf 1044926379995103270) (lf 417827)) (node (lf 12027664488512367419398) (lf 7379517376979811090472) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15101305041) (lf 981897974504865868) (lf 15101305041) (lf 15101305041)) (node (lf 3490079) (lf 1044949469739221000) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300036) (lf 3342681) (lf 7674755338759085572108) (lf 9740205152083120300036)) (node (lf 33538124898341) (lf 1008898681950502928) (lf 7748569360841078079544) (lf 33538124898341)) (node (lf 114912858300559) (lf 1117002666804314156) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579047833768) (lf 747674510333100044) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 107214866432016) (lf 9002857866071852417044) (lf 1220629)) (node (lf 33538930286613) (lf 123151745384464) (lf 1098989367538155594) (lf 33538930286613)) (node (lf 64327135158293) (lf 1080969471201902644) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582258228) (lf 1062958370959122502) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121506572230797) (lf 123158389325868) (lf 7453376408669798318116) (lf 121506572230797)) (node (lf 33539064504365) (lf 9150449837458353291292) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555817045) (lf 8855365002464456196160) (lf 53332555817045) (lf 53332555817045)) (node (lf 974943) (lf 765703198936973320) (lf 974943) (lf 974943))) (node (node (lf 1368103) (lf 1008916280780783688) (lf 7453331375972059414570) (lf 1368103)) (node (lf 5973286983) (lf 8265042157312772997160) (lf 5973286983) (lf 5973286983)) (node (lf 1925351) (lf 1008926169741606988) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 7305577262904345001996) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8560036924712169029644) (lf 1138821)) (node (lf 22542605918217) (lf 963886881576763476) (lf 6936804531906789441586) (lf 22542605918217)) (node (lf 128107132035271) (lf 900815587817930796) (lf 128107132035271) (lf 128107132035271)) (node (lf 827429) (lf 9150666037728258162766) (lf 827429) (lf 827429))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 9003001976861882023948) (lf 80999653353768227677749252)) (node (lf 11745444006) (lf 819750793317302288) (lf 8707755018878469062716) (lf 11745444006)) (node (lf 62127843418185) (lf 1080983764853276716) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 1044916484390510612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237127) (lf 878304192388087836) (lf 6936723459416915230756) (lf 1237127)) (node (lf 100617327796375) (lf 1135024762163740688) (lf 1062977062656868440) (lf 100617327796375)) (node (lf 48934106587207) (lf 1117024657037197364) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 1098993765584617535) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778273) (lf 1116988376039227438) (lf 1062939679261392932) (lf 778273)) (node (lf 138551351550138) (lf 8855446047466539712540) (lf 138551351550138) (lf 138551351550138)) (node (lf 105181121531399715726983244) (lf 1080973869248512072) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3350935) (lf 891810587452260360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73733) (lf 3162443) (lf 7748434228663000907788) (lf 73733)) (node (lf 57728185999369) (lf 1135026965952036954) (lf 9002902918560800620594) (lf 57728185999369)) (node (lf 129207314768011) (lf 138546787024940) (lf 129207314768011) (lf 129207314768011)) (node (lf 15503777959) (lf 9150593984532266614870) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3375481) (lf 9002758786880050085908) (lf 5301985295)) (node (lf 4362444817) (lf 138546787024912) (lf 1062952873400926268) (lf 4362444817)) (node (lf 132506252353737) (lf 864786791067549742) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 909820589593149482) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 878297596123529256) (lf 9002776810074652622884) (lf 1269787)) (node (lf 94300641436780481776877608) (lf 85765396987932) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 53332287348809) (lf 9298023806540972556346) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 846753699786227720) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 963877534855512118) (lf 7748461264554416341030) (lf 6509830173)) (node (lf 1728707) (lf 1134999473395957800) (lf 1728707) (lf 1728707)) (node (lf 1135028616763703452) (lf 9150548940839411433544) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195157) (lf 103359999082504) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79187223900077411688054791) (lf 3162451) (lf 846753701665669132) (lf 79187223900077411688054791)) (node (lf 129205167055019) (lf 1116978477548142608) (lf 8707709980683172020280) (lf 129205167055019)) (node (lf 59928820162573) (lf 963875879145439276) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 101161445556232) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5570453523) (lf 3408255) (lf 7748461254658811691028) (lf 5570453523)) (node (lf 1089971177395601554) (lf 927851479636181008) (lf 9002956972751445442630) (lf 1089971177395601554)) (node (lf 8043744303020015894674) (lf 9150666020136072118318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 891816085010505788) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537051025421) (lf 102265520603180) (lf 8560118002699601379364) (lf 33537051025421)) (node (lf 103916399583387) (lf 8855220867485170778140) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 8855337980866691924032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484285) (lf 747687700647411720) (lf 16980484285) (lf 16980484285))) (node (node (lf 1466531) (lf 954870336271843392) (lf 8707908129171172032550) (lf 1466531)) (node (lf 127007486189767) (lf 8264979106917989695528) (lf 127007486189767) (lf 127007486189767)) (node (lf 876645) (lf 1135020364117164108) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 127550328864776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033517067) (lf 3539291) (lf 8560199054298754662412) (lf 5033517067)) (node (lf 59927477723179) (lf 95660598984720) (lf 9002947957855609290808) (lf 59927477723179)) (node (lf 936862535504150670) (lf 117653516156972) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7315742795) (lf 891789696731439116) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981059645553156114) (lf 13086851088) (lf 7748542319452104507412) (lf 10182981059645553156114)) (node (lf 64325255864341) (lf 963883575726948368) (lf 9003074068540780544074) (lf 64325255864341)) (node (lf 7852466261) (lf 954873077803057204) (lf 7852466261) (lf 7852466261)) (node (lf 136905641320661) (lf 111057050468426) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506840682645) (lf 136352529055788) (lf 8560181053094384680996) (lf 121506840682645)) (node (lf 68723570860077) (lf 927827290380402716) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294605) (lf 9150539929242110165056) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072817) (lf 909818389160312840) (lf 2072817) (lf 2072817))) (node (node (lf 88859811120685952352403462) (lf 113262784528460) (lf 8560136020396645777450) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1008898681950797864) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 1080987063388209228) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 8707529812508821061644) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 6936741460621285212172) (lf 1138823)) (node (lf 7046766631) (lf 1117009268907638868) (lf 828760193877082162) (lf 7046766631)) (node (lf 15570903238) (lf 1116988373152940076) (lf 15570903238) (lf 15570903238)) (node (lf 16443613413) (lf 9150548947436481200212) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 6567779561946705330196) (lf 81000834017453136398098436)) (node (lf 4362461229) (lf 954858784151683088) (lf 8560199080687033729084) (lf 4362461229)) (node (lf 62127843418129) (lf 1135030259721961516) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091627) (lf 909817291058266148) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642899) (lf 107212853313564) (lf 8117315080136474017828) (lf 14429642899)) (node (lf 100617260679318) (lf 1080987063388209168) (lf 9003074078436385194076) (lf 100617260679318)) (node (lf 65426915254295) (lf 8855301946572114755638) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872496543863466164280) (lf 129749620613208) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 778267) (lf 107214866432052) (lf 9003001990056021557284) (lf 778267)) (node (lf 138551351550108) (lf 819747494782402600) (lf 138551351550108) (lf 138551351550108)) (node (lf 123709890977949) (lf 8043708267617806041160) (lf 123709890977949) (lf 123709890977949)) (node (lf 3211529) (lf 1098976173398310920) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 7453313345080875483148) (lf 2483200005)) (node (lf 128105521160357) (lf 1117024662070427760) (lf 9002956961756329164850) (lf 128105521160357)) (node (lf 1053962173196812426) (lf 1008906378532012076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 57731273269289) (lf 8855446081551400173658) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 13892706439) (lf 3506553) (lf 9002776801278559600660) (lf 13892706439)) (node (lf 7583834153) (lf 1116992771199516688) (lf 9003002003250161090620) (lf 7583834153)) (node (lf 1080987069898670280) (lf 8855301942174068244526) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584194641) (lf 1098971775352168490) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959644171) (lf 107213658619944) (lf 7674647265562168016932) (lf 3959644171)) (node (lf 12416639145) (lf 900805692213264412) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769429) (lf 1008908577555447866) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329235005) (lf 1044912086343319560) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319069) (lf 1135014320695902262) (lf 8117414160427787976742) (lf 1319069)) (node (lf 1459221259950292996) (lf 8855220874082240544808) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 778327) (lf 9150566955237920948296) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 1098981670956531720) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 9002857861673805905932) (lf 13355901063)) (node (lf 1053944579064422562) (lf 92362466721808) (lf 891813887195267128) (lf 1053944579064422562)) (node (lf 100344827939109294114947084) (lf 1116998268757737516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 115455096930312) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 92369915805712) (lf 7305757411287486660628) (lf 12013707411)) (node (lf 64325255864371) (lf 1008916274136809488) (lf 8117504252211544850506) (lf 64325255864371)) (node (lf 1744981) (lf 954863182198259764) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 990895278490615868) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280084) (lf 109962102112300) (lf 7453331372673524531236) (lf 85837127663781805736280084)) (node (lf 103366643826842) (lf 1134992876326256668) (lf 103366643826842) (lf 103366643826842)) (node (lf 121510733373595) (lf 954868679756578880) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 846766893925957640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414894044227608610) (lf 1116999922857476160) (lf 6936777505910978658346) (lf 88255274414894044227608610)) (node (lf 127008023109831) (lf 7896071247040891846696) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 1080980466318344268) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 1098999263142838280) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624254603) (lf 3318163) (lf 936825694213242892) (lf 13624254603)) (node (lf 7315234853) (lf 105557411594256) (lf 990893079266000952) (lf 7315234853)) (node (lf 1712209) (lf 138546787221548) (lf 1712209) (lf 1712209)) (node (lf 7181262891) (lf 945832893937762316) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312403) (lf 119859854393360) (lf 945837291514511380) (lf 10537312403)) (node (lf 64324987297813) (lf 1117005965339246608) (lf 1098992666073038928) (lf 64324987297813)) (node (lf 6241820693) (lf 117653516156980) (lf 6241820693) (lf 6241820693)) (node (lf 9298276040563618513108) (lf 1062960569982378058) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914386137229) (lf 107214061076526) (lf 8117477209723059650596) (lf 103914386137229)) (node (lf 68723839311925) (lf 1008892084881031196) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398229021) (lf 9150548936441364922432) (lf 51133398229021) (lf 51133398229021)) (node (lf 2040033) (lf 990883183660941320) (lf 2040033) (lf 2040033))) (node (node (lf 100616656707719) (lf 119859854393420) (lf 891806190613872682) (lf 100616656707719)) (node (lf 57729259986953) (lf 9150539916047970631720) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 1135043453861691468) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 6936714439023520940044) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 738667310608580620) (lf 90117)) (node (lf 8486322024707362447522) (lf 138551552344140) (lf 936842186887659562) (lf 8486322024707362447522)) (node (lf 5973286921) (lf 9150593959243499175976) (lf 5973286921) (lf 5973286921)) (node (lf 860261) (lf 8265105228598277226574) (lf 860261) (lf 860261))) (node (node (lf 13624500363) (lf 3490145) (lf 8707809035685718540300) (lf 13624500363)) (node (lf 59927477723173) (lf 117653515894800) (lf 8707908139066776682552) (lf 59927477723173)) (node (lf 53331750412361) (lf 1080980466318344236) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 1098955282677751820) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 138551552344080) (lf 1062930883168370708) (lf 117108525670533)) (node (lf 31339772796967) (lf 1080980466318344208) (lf 1098993765584666706) (lf 31339772796967)) (node (lf 134704470319253) (lf 1080977167783411764) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 1044949469739343952) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117288054694580748428) (lf 900827139535339566) (lf 8707800041680603316260) (lf 8117288054694580748428)) (node (lf 68723570810925) (lf 8855364982673246896156) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057741) (lf 9150666030031676768320) (lf 68725987057741) (lf 68725987057741)) (node (lf 1135043461647171776) (lf 891806189405683720) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 1597579) (lf 3162439) (lf 8560054939110678544396) (lf 1597579)) (node (lf 7046766629) (lf 1080981569252753494) (lf 846774592386596914) (lf 7046766629)) (node (lf 12175256455500821782538) (lf 5100699692) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7449944167) (lf 9150666041026793046100) (lf 7449944167) (lf 7449944167))) (node (node (lf 85771370446980) (lf 3506545) (lf 7748371182666264117268) (lf 85771370446980)) (node (lf 7583686697) (lf 1135002771930857488) (lf 8707800054874742849596) (lf 7583686697)) (node (lf 101553901350691461298487368) (lf 1008901980485484590) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 138554573168874) (lf 1044925280483532836) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12416458901) (lf 1008913529384468508) (lf 7305676355290286866468) (lf 12416458901)) (node (lf 35737953558569) (lf 1135043453861691408) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211594469526) (lf 8265069186607118663734) (lf 118211594469526) (lf 118211594469526)) (node (lf 16712114361) (lf 1062977062656868447) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319055) (lf 117660831105076) (lf 8560054953404329705510) (lf 1319055)) (node (lf 1581121) (lf 927833887449907240) (lf 1581121) (lf 1581121)) (node (lf 123709890928797) (lf 8265096218100487585864) (lf 123709890928797) (lf 123709890928797)) (node (lf 3195149) (lf 1044936275599491080) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 8560117989505461846028) (lf 11074183301)) (node (lf 127555698237604) (lf 783712100156669968) (lf 9003074055346641010738) (lf 127555698237604)) (node (lf 7315497035) (lf 954865381221548076) (lf 7315497035) (lf 7315497035)) (node (lf 108807751488355205487820872) (lf 9298240000213807661152) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 44531361882121) (lf 3391869) (lf 7748434233061047418900) (lf 44531361882121)) (node (lf 32439284441139) (lf 954868679756480528) (lf 909835982286176326) (lf 32439284441139)) (node (lf 12470404365078758055954) (lf 8855337970971087274030) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16175177937) (lf 909828286174543928) (lf 16175177937) (lf 16175177937))) (node (node (lf 14698127515) (lf 1116999921246863400) (lf 8707664933691781955620) (lf 14698127515)) (node (lf 1116998273120780456) (lf 981870486713892892) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12691900407449987498068) (lf 8265123232001670463546) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 14020088513050138345532) (lf 801722100888010760) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 303139) (lf 954870335869190202) (lf 8560199068592405823526) (lf 303139)) (node (lf 56630151028807) (lf 1080956277062271016) (lf 56630151028807) (lf 56630151028807)) (node (lf 12986944728738600517664) (lf 9298276015816687157320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 111056580591624) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605864921497911300) (lf 3178841) (lf 8560181039900245147660) (lf 79791760605864921497911300)) (node (lf 4094009387) (lf 92364077334544) (lf 909828285704781880) (lf 4094009387)) (node (lf 100949364644900102929465358) (lf 981894675969933356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063144) (lf 134148203995144) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161240211) (lf 107214061027344) (lf 8117414150532183326740) (lf 14161240211)) (node (lf 64324987412517) (lf 116553870311440) (lf 990902974870650954) (lf 64324987412517)) (node (lf 51132995624981) (lf 900825483422728244) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329300533) (lf 945864779774967878) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 103914386186389) (lf 117660831105068) (lf 8560136017098110894116) (lf 103914386186389)) (node (lf 35738222026797) (lf 864776895462899740) (lf 35738222026797) (lf 35738222026797)) (node (lf 120960977551514) (lf 1135012667535753280) (lf 120960977551514) (lf 120960977551514)) (node (lf 1007711) (lf 1044925280483049480) (lf 1007711) (lf 1007711))) (node (node (lf 125355601207458) (lf 954873085252239432) (lf 828755795830571050) (lf 125355601207458)) (node (lf 8486466157489704943750) (lf 7822320299542938452008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990885) (lf 1080981565829988428) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 6272559594774731063308) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 6272640659568023879692) (lf 155659)) (node (lf 1384489) (lf 1008919579315667022) (lf 1062942977796276266) (lf 1384489)) (node (lf 57729796874249) (lf 9298275998224501112872) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 8855446074954330406990) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 3178857) (lf 1062926485121859596) (lf 42333143965709)) (node (lf 3154468903) (lf 136347495268368) (lf 7748524327043827548220) (lf 3154468903)) (node (lf 53331750412305) (lf 1080981565829988396) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722466349) (lf 945837291984273428) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838659603) (lf 878297595318222876) (lf 9003074038853966594068) (lf 5838659603)) (node (lf 101717107957927) (lf 1008923970718318608) (lf 9003074072938827055186) (lf 101717107957927)) (node (lf 134154714497172) (lf 1008923970718318644) (lf 134154714497172) (lf 134154714497172)) (node (lf 7986667575) (lf 990907373118521426) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615890572) (lf 981891932828155950) (lf 9002956954059747770404) (lf 8117414157133615890572)) (node (lf 139101174472891) (lf 8265105201110486532124) (lf 139101174472891) (lf 139101174472891)) (node (lf 51132995575837) (lf 963880277192048712) (lf 51132995575837) (lf 51132995575837)) (node (lf 3252619) (lf 1062942977795899400) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3293511) (lf 6936777489418304241676) (lf 872488965)) (node (lf 3825541129) (lf 1008926176385433690) (lf 7453376416366379712562) (lf 3825541129)) (node (lf 129207314800843) (lf 123151745187884) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 9150566962934502342742) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301739535) (lf 3277173) (lf 9002749779680795328532) (lf 5301739535)) (node (lf 4362444841) (lf 123151745187856) (lf 9002956967253887303740) (lf 4362444841)) (node (lf 123709085573321) (lf 8855256906177794457646) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584210991) (lf 1044926379995160614) (lf 7584210991) (lf 7584210991))) (node (node (lf 12349259924) (lf 92369915838504) (lf 765702102512386084) (lf 12349259924)) (node (lf 66524816023605) (lf 8855193845887406506012) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348821) (lf 7379562422871689527354) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615707) (lf 747674506507681800) (lf 8389615707) (lf 8389615707))) (node (node (lf 87971266216078) (lf 138551552344116) (lf 8560090982201348735014) (lf 87971266216078)) (node (lf 106115490054304) (lf 1008898681950535720) (lf 106115490054304) (lf 106115490054304)) (node (lf 1008927827197329564) (lf 8043744296414825070664) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457297) (lf 909830483788398600) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 7453331359479384997900) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 963856087935844368) (lf 846777890921480248) (lf 90068884478223274941366282)) (node (lf 6241787981) (lf 105558217064492) (lf 6241787981) (lf 6241787981)) (node (lf 108807751488355205353373736) (lf 90166329114632) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3422724115) (lf 3539325) (lf 9002812830075578630164) (lf 3422724115)) (node (lf 133603213631667) (lf 1116998268757737488) (lf 936857580050448454) (lf 133603213631667)) (node (lf 133605092925651) (lf 8855446057362144362542) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 1044936275599810616) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698373275) (lf 10939170860) (lf 7674674287159932289060) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 1134992876326191132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 7896107289032050409536) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 81369766199304) (lf 16980549853) (lf 16980549853))) (node (node (lf 1351843) (lf 1116999922454822970) (lf 1062940778773020710) (lf 1351843)) (node (lf 12027736546106405347334) (lf 8264961092519480180776) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 123709890896033) (lf 1008919572671742028) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522847) (lf 115454627168264) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138699) (lf 3359067) (lf 7748542315054057996300) (lf 1138699)) (node (lf 24741897609229) (lf 1080956277062172688) (lf 936849883469054008) (lf 24741897609229)) (node (lf 114912858267791) (lf 1135017065582231596) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052578913616040) (lf 765688908842614796) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46732801187861) (lf 105564055535632) (lf 7453376399873705295892) (lf 46732801187861)) (node (lf 64325524332597) (lf 131948912148496) (lf 8560280153176907939914) (lf 64325524332597)) (node (lf 6241853525) (lf 1116998268757737524) (lf 6241853525) (lf 6241853525)) (node (lf 112434528969722038816768052) (lf 1098987168514957382) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121508719730843) (lf 131948911886371) (lf 7674737337554715590692) (lf 121508719730843)) (node (lf 33539064504349) (lf 9298023790048298139676) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817037) (lf 7896161332227578953792) (lf 53332555817037) (lf 53332555817037)) (node (lf 909407) (lf 801731996492808200) (lf 909407) (lf 909407))) (node (node (lf 30239724216359) (lf 1080973874818842696) (lf 7674692304856976687146) (lf 30239724216359)) (node (lf 7047028807) (lf 8855337967672552390696) (lf 7047028807) (lf 7047028807)) (node (lf 1990887) (lf 1080983764853276748) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 7453151215494289850380) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8707610877302113878028) (lf 1204357)) (node (lf 57727112241189) (lf 981901280086278228) (lf 7305739413381651562546) (lf 57727112241189)) (node (lf 127557309112518) (lf 95662612267052) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906709733) (lf 9298239990318203011150) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 8707908114877520871436) (lf 81000834017446539126980612)) (node (lf 11745443982) (lf 864786790262095888) (lf 7748542341442337062972) (lf 11745443982)) (node (lf 44535388905489) (lf 1135026961187029036) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623630434348) (lf 1062930883168428052) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1499287) (lf 864780749122306076) (lf 7453232293481722200100) (lf 1499287)) (node (lf 828762948696850582) (lf 1008926169741606928) (lf 1099005860212703320) (lf 828762948696850582)) (node (lf 65426915254355) (lf 1135039055815114804) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305946681) (lf 1098993765584724050) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221207) (lf 1116999921649516590) (lf 1098968476817227812) (lf 221207)) (node (lf 1135012671898730652) (lf 9298167905236374257692) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105180088500219139439820828) (lf 1135017065582264392) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3383707) (lf 945853783786012680) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 9002812825677532119052) (lf 1409392645)) (node (lf 101716168335525) (lf 1080987068958376032) (lf 7748542335944778924082) (lf 101716168335525)) (node (lf 1053962173398212802) (lf 864791188308672556) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 9298167937122211463254) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3408249) (lf 6936741465019331723284) (lf 11745222795)) (node (lf 7583834157) (lf 864791188308672528) (lf 1098981670956761148) (lf 7583834157)) (node (lf 123159329751240) (lf 7822284274044454305838) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856946281) (lf 936842187357421610) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959660571) (lf 107213658423336) (lf 6789203550022498926628) (lf 3959660571)) (node (lf 106115288719529) (lf 819740897712635932) (lf 106115288719529) (lf 106115288719529)) (node (lf 66526963769431) (lf 7822320309438543102010) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 891789696731021320) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346513) (lf 981891933365026870) (lf 828753596807315494) (lf 4362346513)) (node (lf 5704884297) (lf 7084333443002902364200) (lf 5704884297) (lf 5704884297)) (node (lf 1135030266232471708) (lf 9298122893429356281928) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3227925) (lf 990895278289027080) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 8117414146134136815628) (lf 11208351879)) (node (lf 129204361715851) (lf 1134992876326060048) (lf 9002857885863061717048) (lf 129204361715851)) (node (lf 7315628109) (lf 981890277923356716) (lf 7315628109) (lf 7315628109)) (node (lf 132506789388489) (lf 108858027065352) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 828743701202665492) (lf 82814444134824463330082835)) (node (lf 1089973376418857106) (lf 954873077803057168) (lf 1044943972181147718) (lf 1089973376418857106)) (node (lf 8929188018558074372242) (lf 9298239972726016966702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 909830485197799484) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537050976269) (lf 107214866432044) (lf 8707691955289546227748) (lf 33537050976269)) (node (lf 102816351084699) (lf 837755296490618908) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 9150485886046581620800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980353213) (lf 765702099425329160) (lf 16980353213) (lf 16980353213))) (node (node (lf 1351717) (lf 981891934036115520) (lf 9003056034351061729318) (lf 1351717)) (node (lf 113812943986823) (lf 7379562412976084877352) (lf 113812943986823) (lf 113812943986823)) (node (lf 942181) (lf 963886874261880908) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 129749620555784) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597722763) (lf 3178845) (lf 8707773006888699510796) (lf 9597722763)) (node (lf 59926403964941) (lf 3490021392) (lf 945857082723811384) (lf 59926403964941)) (node (lf 114363102478478) (lf 123151745384492) (lf 114363102478478) (lf 114363102478478)) (node (lf 7315742763) (lf 891789698409218060) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981059645083369476) (lf 113262784528400) (lf 8560199058696801173524) (lf 10182981059645083369476)) (node (lf 33538661720085) (lf 981897974504865808) (lf 990906273405534288) (lf 33538661720085)) (node (lf 5973385237) (lf 963880277192015924) (lf 5973385237) (lf 5973385237)) (node (lf 139104664576213) (lf 990902975072010314) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914654638221) (lf 138549404860460) (lf 8707755005684329529380) (lf 103914654638221)) (node (lf 68723570860061) (lf 954848888547278876) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 8043744292016778559552) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072801) (lf 936839987327189000) (lf 2072801) (lf 2072801))) (node (node (lf 100617059377319) (lf 116561319460940) (lf 8707709972986590625834) (lf 100617059377319)) (node (lf 44535120453641) (lf 7896161319033439420456) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 1117015860944044108) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 9002677717688710758412) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 7305676342096147333132) (lf 1204359)) (node (lf 31338833174537) (lf 1135023667417153620) (lf 8707691962986127622194) (lf 31338833174537)) (node (lf 15570960585) (lf 100059182432300) (lf 15570960585) (lf 15570960585)) (node (lf 15906676901) (lf 8265123246295321624660) (lf 15906676901) (lf 15906676901))) (node (node (lf 85771370446980) (lf 3375473) (lf 6789140490831622602772) (lf 85771370446980)) (node (lf 3154485265) (lf 963865983540641808) (lf 8707773033276978577468) (lf 3154485265)) (node (lf 62128917192777) (lf 1117024657037197356) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 936838888822538276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 8560036937906308562980) (lf 12282159239)) (node (lf 1515577) (lf 1117015860944044048) (lf 9003074085033454960744) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9150449851752004452406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 134148203995224) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 778263) (lf 109964249595956) (lf 8707908128071660404772) (lf 778263)) (node (lf 532543) (lf 837761893560320040) (lf 532543) (lf 532543)) (node (lf 139103053766869) (lf 8265069196502723313736) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227913) (lf 846777889042399240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3457357) (lf 7674674273965792755724) (lf 172037)) (node (lf 101166412513444) (lf 1135039060579942512) (lf 1062947375842787378) (lf 101166412513444)) (node (lf 8634058124478159274122) (lf 1080963973643681836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 9150593986731289870426) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892968591) (lf 3539321) (lf 6789203541226405904404) (lf 13892968591)) (node (lf 7583637521) (lf 864793387331960848) (lf 8707908141265799938108) (lf 7583637521)) (node (lf 131956429430984) (lf 9150449847353957941294) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584161873) (lf 936846585403932722) (lf 7584161873) (lf 7584161873))) (node (node (lf 6107389979) (lf 954870334661230632) (lf 7748434241857140441124) (lf 6107389979)) (node (lf 16711622839) (lf 85767007600668) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 1116994970222952506) (lf 66526426865737) (lf 66526426865737)) (node (lf 68726792364093) (lf 1062926485121237000) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329821) (lf 864793393975787578) (lf 8560136018197622521894) (lf 12953329821)) (node (lf 1459221260487163908) (lf 819747494782468136) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 778319) (lf 8855446071655795523656) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 936857579513495560) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 7453376395475658784780) (lf 13356032135)) (node (lf 1053937981793255562) (lf 819747494782369808) (lf 8560181064089500958776) (lf 1053937981793255562)) (node (lf 1695823) (lf 1135012667535654956) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 6376062984) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161191059) (lf 107213658325008) (lf 7453331363877431509012) (lf 14161191059)) (node (lf 33538661834789) (lf 1080973869248479248) (lf 8707800062571324244042) (lf 33538661834789)) (node (lf 5973385299) (lf 864793387331960884) (lf 5973385299) (lf 5973385299)) (node (lf 68727329415221) (lf 1062952873400983612) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663781805736280076) (lf 109964249595948) (lf 7674692301558441803812) (lf 85837127663781805736280076)) (node (lf 103366643761306) (lf 7084387479601361141788) (lf 103366643761306) (lf 103366643761306)) (node (lf 120410684874907) (lf 963875879145537600) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 891802890870751240) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274378863047984037892) (lf 1135012670153392192) (lf 9002812842170206535722) (lf 88255274378863047984037892)) (node (lf 8486466157489772093634) (lf 8265006128515753967656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876579) (lf 1117009263874179148) (lf 876579) (lf 876579)) (node (lf 3309863) (lf 1062977062656868360) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476787339) (lf 3375457) (lf 8117504218126684389388) (lf 11476787339)) (node (lf 4094009357) (lf 109955994976272) (lf 1044936275599753272) (lf 4094009357)) (node (lf 44535523156041) (lf 1008919572671741996) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726091) (lf 76972190007308) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408787) (lf 123158389325840) (lf 8117513229723985657876) (lf 14295408787)) (node (lf 93089501971846011145191444) (lf 1135020364117164048) (lf 8707854109065387671632) (lf 93089501971846011145191444)) (node (lf 64327672045589) (lf 123151745384500) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 1098989367538212938) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506572181645) (lf 819750800632234030) (lf 8560199067492894195748) (lf 121506572181645)) (node (lf 35738221912093) (lf 1116978477548535836) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605853) (lf 8265123235300205346880) (lf 68725718605853) (lf 68725718605853)) (node (lf 2040001) (lf 1044926379994693640) (lf 2040001) (lf 2040001))) (node (node (lf 127005875314855) (lf 123156241842252) (lf 8560181056392919564330) (lf 127005875314855)) (node (lf 5973352521) (lf 9298113868637915480104) (lf 5973352521) (lf 5973352521)) (node (lf 8929278100447367282850) (lf 7896161339924160348238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522871) (lf 7305649320498383061004) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 8560027917512914272268) (lf 155653)) (node (lf 8486285992611741450374) (lf 954876383787122766) (lf 8560226092389193351210) (lf 8486285992611741450374)) (node (lf 7047028745) (lf 9298167911833444024360) (lf 7047028745) (lf 7047028745)) (node (lf 7047258149) (lf 8855401038958056620110) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 9002956940865608237068) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 119852807585808) (lf 9003074058645175894072) (lf 59926403915789)) (node (lf 62127843434569) (lf 1117009263874179116) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722662989) (lf 891794096455729172) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 954848892909928580) (lf 878294296783290396) (lf 1098959680724205588) (lf 954848892909928580)) (node (lf 93696104730989123407855654) (lf 1117009263874179088) (lf 8560280157574954451026) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 963886874261880884) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 1062963868517261392) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615939732) (lf 107214061273134) (lf 9002947946860493013028) (lf 8117414157133615939732)) (node (lf 68723570810909) (lf 8043735265026314502172) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555702301) (lf 9298276011418640646208) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162371) (lf 936842186350477320) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3211591) (lf 8707628891700623392780) (lf 1597587)) (node (lf 31338833158153) (lf 1080981571400237142) (lf 8117414167024857743410) (lf 31338833158153)) (node (lf 12175328513094859710474) (lf 116553870114860) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7986815079) (lf 9298239993616737894484) (lf 7986815079) (lf 7986815079))) (node (node (lf 10470137988) (lf 3424627) (lf 738671708655091732) (lf 10470137988)) (node (lf 4362461201) (lf 100059182432272) (lf 9002947960054632546364) (lf 4362461201)) (node (lf 101553310987325458780586000) (lf 1080959575597154350) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 138554371817700) (lf 1062939679261450276) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 101165808402580) (lf 1080971123422527516) (lf 7453250307880231714852) (lf 101165808402580)) (node (lf 66524816023607) (lf 756690502258327580) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430126230) (lf 9150539923744552026166) (lf 14430126230) (lf 14430126230)) (node (lf 136905641238713) (lf 1099005860212703327) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269911) (lf 119859854393396) (lf 8707628905994274553894) (lf 1269911)) (node (lf 4362575929) (lf 954855485616783400) (lf 4362575929) (lf 4362575929)) (node (lf 139103322218653) (lf 8855392028460266979400) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 1062950674377408520) (lf 3244301) (lf 3244301)))) (node (node (node (lf 90169886736517) (lf 3490127) (lf 8707691942095406694412) (lf 90169886736517)) (node (lf 1400875) (lf 864776894657298448) (lf 7453331383668640809016) (lf 1400875)) (node (lf 5167996941) (lf 1080966172666970156) (lf 5167996941) (lf 5167996941)) (node (lf 108807456308923179341512744) (lf 9298276037806919712880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3416479) (lf 801722103438393364) (lf 5435957261)) (node (lf 92487031301390908245950482) (lf 963875879145439248) (lf 8707773038774536716358) (lf 92487031301390908245950482)) (node (lf 12470512453668838203410) (lf 1008901980485681198) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16175145169) (lf 945857083193573432) (lf 16175145169) (lf 16175145169))) (node (node (lf 12550627475) (lf 1135014319756378152) (lf 9002812838871671652388) (lf 12550627475)) (node (lf 1531963) (lf 1008892084880769052) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457864) (lf 900825483691229248) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 114852565098911132447113276) (lf 828743699054886920) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 963877535123947578) (lf 936839987864404006) (lf 319523)) (node (lf 47834057990151) (lf 1134999473396023336) (lf 47834057990151) (lf 47834057990151)) (node (lf 12986944728738600452128) (lf 954876376337989708) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359007) (lf 1044946171204288520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3211609) (lf 8707754992490189996044) (lf 9740205152082650513412)) (node (lf 3020251149) (lf 927833887449874448) (lf 8117477220718175928376) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 1008916274136809516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855486620552901755048) (lf 666609717040283660) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161436819) (lf 13086654480) (lf 8560136008302017871892) (lf 14161436819)) (node (lf 64324987412501) (lf 117653516156944) (lf 1044946171204403274) (lf 64324987412501)) (node (lf 7852433491) (lf 105558217064500) (lf 7852433491) (lf 7852433491)) (node (lf 68727329169461) (lf 108858027212870) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572230805) (lf 119859854393388) (lf 8707709969688055742500) (lf 121506572230805)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (node (lf 120410617757850) (lf 8043708263219759530048) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007679) (lf 1062939679260966920) (lf 1007679) (lf 1007679))) (node (node (lf 1026913085091496068) (lf 963880284506996808) (lf 8707691958588081111082) (lf 1026913085091496068)) (node (lf 1646665) (lf 7896107275837910876200) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1117010363385823308) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 6789068428839538032652) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 9518673074317735018500) (lf 3408193) (lf 6936723446222775697420) (lf 9518673074317735018500)) (node (lf 2751782949) (lf 1080977173353726030) (lf 8707908131370195288106) (lf 2751782949)) (node (lf 57730333745161) (lf 95661001654316) (lf 57730333745161) (lf 57730333745161)) (node (lf 958565) (lf 9150593980134220103758) (lf 958565) (lf 958565))) (node (node (lf 42334217707533) (lf 3211625) (lf 1098955282677694476) (lf 42334217707533)) (node (lf 96218744414351) (lf 138546786959376) (lf 891816086218522684) (lf 96218744414351)) (node (lf 62127843434513) (lf 1117010363385823276) (lf 62127843434513) (lf 62127843434513)) (node (lf 68726792233005) (lf 81370236518420) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838921751) (lf 107212853116956) (lf 6567788577942053109796) (lf 5838921751)) (node (lf 101717107957911) (lf 1080981565829988368) (lf 1062970465587003480) (lf 101717107957911)) (node (lf 134155184283796) (lf 1008926169741606964) (lf 134155184283796) (lf 134155184283796)) (node (lf 2039929) (lf 1044950569250971730) (lf 2039929) (lf 2039929))) (node (node (lf 270363) (lf 1008913530592428078) (lf 990882084149723172) (lf 270363)) (node (lf 139100906021021) (lf 8265123215508996046876) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556701) (lf 981894675969966152) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 828760191729549320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 7305712370893166362636) (lf 1409359877)) (node (lf 7046897705) (lf 1080983770423492698) (lf 7748524321546269409330) (lf 7046897705)) (node (lf 120410416439435) (lf 131948911951916) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257863) (lf 9298140915524447191126) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301723147) (lf 3309941) (lf 6936723450620822208532) (lf 5301723147)) (node (lf 3020234769) (lf 131948911951888) (lf 990895278289256508) (lf 3020234769)) (node (lf 132505178595529) (lf 8264979110216524578862) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927727) (lf 1098969576328912934) (lf 7449927727) (lf 7449927727))) (node (node (lf 12349341846) (lf 107213658357800) (lf 8560054952304818077732) (lf 12349341846)) (node (lf 66524279119913) (lf 9297915703657241051164) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 864793388137316410) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615675) (lf 765688905285599240) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830097) (lf 107214598144054) (lf 9002812839971183280166) (lf 2214830097)) (node (lf 1630403) (lf 1080956277062205480) (lf 1630403) (lf 1630403)) (node (lf 9298167940976811344028) (lf 8265105225299742343240) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3391763) (lf 936852081955274760) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 7674692288364302270476) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 1008892084880637968) (lf 8117414170323392626744) (lf 90068884532266470469812234)) (node (lf 7315529805) (lf 927847081589604396) (lf 7315529805) (lf 7315529805)) (node (lf 132506789404873) (lf 93464864047112) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5570207763) (lf 3359103) (lf 6936804515414115024916) (lf 5570207763)) (node (lf 837769598262853778) (lf 1135012667535654928) (lf 8117504250012521594950) (lf 837769598262853778)) (node (lf 118211795902611) (lf 9150593962542034059310) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 1062950674377728056) (lf 7718199347) (lf 7718199347))) (node (node (lf 8043618171440365453450) (lf 13086654508) (lf 7748461263454904713252) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 7084333436405832597532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 8043681241621995257920) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549821) (lf 1044916484389896200) (lf 16980549821) (lf 16980549821))) (node (node (lf 1368227) (lf 107215269232704) (lf 8560280133385698639910) (lf 1368227)) (node (lf 12027736550504451858438) (lf 9150404808059149271080) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123709823778976) (lf 1080977167783411788) (lf 123709823778976) (lf 123709823778976)) (node (lf 3178789) (lf 990907372917112840) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2885787659) (lf 3391835) (lf 909804096448970764) (lf 2885787659)) (node (lf 59926403964965) (lf 1116985074618007568) (lf 8117504242315940200504) (lf 59926403964965)) (node (lf 113813078204559) (lf 113254932774956) (lf 113813078204559) (lf 113813078204559)) (node (lf 1925227) (lf 828739303625916428) (lf 1925227) (lf 1925227))) (node (node (lf 10182836931262867980292) (lf 107215269134352) (lf 891794095985967124) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 138546787221520) (lf 8707854105766852788298) (lf 31339638464533)) (node (lf 64327672078421) (lf 1135012667535654964) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676543674628493180980) (lf 936859779543466058) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88521223348365) (lf 131952334995500) (lf 7748524313849688014884) (lf 88521223348365)) (node (lf 68723570860085) (lf 900805692481929244) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057755) (lf 8265096213702441074752) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093861976347205419070) (lf 828753594659684360) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 88859811084653856798556166) (lf 1117002671837872200) (lf 7748479281151949111338) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 9150485872852442087464) (lf 4899528713) (lf 4899528713)) (node (lf 1892547) (lf 1117012562409111628) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 7674512144379207122956) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9002758782482003574796) (lf 1335429)) (node (lf 3825541159) (lf 1008922877850550356) (lf 7453313365971596410930) (lf 3825541159)) (node (lf 13960290502) (lf 1008901980485435436) (lf 13960290502) (lf 13960290502)) (node (lf 16443580645) (lf 8265105231896812109908) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136398098442) (lf 3244397) (lf 9003056020057410568204) (lf 81000834017453136398098442)) (node (lf 11745411214) (lf 900815587817930768) (lf 909830484728037436) (lf 11745411214)) (node (lf 62128917192781) (lf 1080987063388209196) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824868412175078228012) (lf 1098959680724262932) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1761431) (lf 878307490923020316) (lf 7674593222366639472676) (lf 1761431)) (node (lf 101167352135830) (lf 1080983764853276688) (lf 1099008059235991640) (lf 101167352135830)) (node (lf 48934106587159) (lf 7379562420672666271798) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 120952655151192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221199) (lf 1135002774548742190) (lf 8560280132286187012132) (lf 221199)) (node (lf 1135012671898730652) (lf 783718697226567720) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709890978005) (lf 7822347338732888768584) (lf 123709890978005) (lf 123709890978005)) (node (lf 3457287) (lf 97862440861704) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 6936804511016068513804) (lf 2483134469)) (node (lf 128104447402149) (lf 1117015865977405536) (lf 9002920932959310135346) (lf 128104447402149)) (node (lf 981897982089117834) (lf 900819985864507436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500755017) (lf 9150666042126304673878) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892706443) (lf 3424633) (lf 7305676346494193844244) (lf 13892706443)) (node (lf 7583670289) (lf 900819985864507408) (lf 8560280145480326545468) (lf 7583670289)) (node (lf 131955422773448) (lf 7896071250339426730030) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695761) (lf 945849386612178986) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6107144219) (lf 878301994170105896) (lf 6936777502612443775012) (lf 6107144219)) (node (lf 12953526455) (lf 837755296490553372) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 954865381221695546) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366109) (lf 936825693675814920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830161) (lf 1008913531129298998) (lf 8117396146029278461990) (lf 6509830161)) (node (lf 1459221260487196744) (lf 7379481348182792060968) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 794719) (lf 8265123239698251857992) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 1044938474622779400) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 8560136003903971360780) (lf 13355835527)) (node (lf 129205167022219) (lf 92361929850896) (lf 7453376419664914595896) (lf 129205167022219)) (node (lf 6241755149) (lf 1008911876090232876) (lf 6241755149) (lf 6241755149)) (node (lf 132506789388457) (lf 111057050353672) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10134659219) (lf 3539327) (lf 8707691946493453205524) (lf 10134659219)) (node (lf 33538930286643) (lf 963880277192015888) (lf 1062958370959065158) (lf 33538930286643)) (node (lf 8929206032956583854226) (lf 864791188308672564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 936852082962071612) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237020685) (lf 105564055535660) (lf 9002839860469435924516) (lf 51129237020685)) (node (lf 846779546229620890) (lf 864776894657495068) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733439179) (lf 9298059838636526469184) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 801730896981164040) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 1008913531800387648) (lf 9003074048749571244070) (lf 29140078370853)) (node (lf 127008023060679) (lf 864783492532666408) (lf 127008023060679) (lf 127008023060679)) (node (lf 876647) (lf 981901273039798348) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 134148203937800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403029131) (lf 3244381) (lf 9002920912068589207564) (lf 10403029131)) (node (lf 4094009381) (lf 100059182366736) (lf 8117513249515194957880) (lf 4094009381)) (node (lf 114363102445710) (lf 131948912148524) (lf 114363102445710) (lf 114363102445710)) (node (lf 7449960523) (lf 909804096918732812) (lf 7449960523) (lf 7449960523))) (node (node (lf 83418980840616371454885892) (lf 116561319460880) (lf 9002920916466635718676) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 1008919572671741968) (lf 1044949469739286608) (lf 64325524299813)) (node (lf 64327403610133) (lf 1135017065582231604) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028053) (lf 1044946171204460618) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506840682637) (lf 138551552344108) (lf 9002902910864219226148) (lf 121506840682637)) (node (lf 35738221977645) (lf 963856087936237596) (lf 35738221977645) (lf 35738221977645)) (node (lf 51133398294557) (lf 8265105220901695832128) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072769) (lf 945847186716147720) (lf 2072769) (lf 2072769))) (node (node (lf 96218610196615) (lf 117658683621452) (lf 9002857878166480322602) (lf 96218610196615)) (node (lf 57730333745223) (lf 8265096200508301541416) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 1135030259721961548) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 6272631652368769122316) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 7674611223571009454092) (lf 1597575)) (node (lf 57727112241161) (lf 981902379597906006) (lf 9002839868166017318962) (lf 57727112241161)) (node (lf 1663051) (lf 102258474123308) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 8855446078252865290324) (lf 16443547813) (lf 16443547813))) (node (node (lf 85771370446980) (lf 3408241) (lf 6936714443421567451156) (lf 85771370446980)) (node (lf 7583686701) (lf 1008901980485435408) (lf 9002920938456868274236) (lf 7583686701)) (node (lf 53331750363153) (lf 1135039055815114796) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135039063399416036) (lf 945846088077295652) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 8707610890496253411364) (lf 14429642887)) (node (lf 35737953558581) (lf 1135030259721961488) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 7822320307239519846454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872496543862660726840) (lf 1044956066809110620) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86441664369572614215221262) (lf 13086851124) (lf 9003056033251550101540) (lf 86441664369572614215221262)) (node (lf 516155) (lf 864783491727196200) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 8855365006862502707272) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260681) (lf 891813885987192840) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3359055) (lf 7748461250260765179916) (lf 303109)) (node (lf 127554691580068) (lf 1135043458626453624) (lf 1098976173398622258) (lf 127554691580068)) (node (lf 5436448843) (lf 1116992771199516716) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642281) (lf 9298167939321234718810) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837190347636870) (lf 3187075) (lf 6936777493816350752788) (lf 927837190347636870)) (node (lf 7583834129) (lf 1116994970222805008) (lf 9003056046445689634876) (lf 7583834129)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 97862910935090) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537361555) (lf 963877533915988008) (lf 801730899531415588) (lf 10537361555)) (node (lf 12953526441) (lf 927827290380140572) (lf 12953526441) (lf 12953526441)) (node (lf 66526963769417) (lf 8265069188806141919290) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347548) (lf 1098955282677071880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813469) (lf 878307492936286266) (lf 8707709970787567370278) (lf 15100813469)) (node (lf 1459221260487196676) (lf 864783491727261736) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1843297) (lf 9150593976835685220424) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 108857557303304) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 7674737324360576057356) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 837761893560287248) (lf 8707755016679445807160) (lf 1053944578863022218)) (node (lf 44535523139655) (lf 109956263641132) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789159081) (lf 120952655151112) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013723795) (lf 10939105296) (lf 7674692292762348781588) (lf 12013723795)) (node (lf 33538661834773) (lf 1117002666804314128) (lf 945866978328461386) (lf 33538661834773)) (node (lf 64327403610195) (lf 102259682132020) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 1098981670956818492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663780156267462668) (lf 13086851116) (lf 7748479277853414228004) (lf 85837127663780156267462668)) (node (lf 102816283967642) (lf 837755297698627612) (lf 102816283967642) (lf 102816283967642)) (node (lf 120960977617098) (lf 1008911876090331200) (lf 120960977617098) (lf 120960977617098)) (node (lf 1139544861982818492) (lf 936838887815544840) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88255274414891845003001860) (lf 1135014321366990912) (lf 6936804527508742930474) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 8855301938875533361192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13060808272824844976162) (lf 1135023662652096588) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326247) (lf 1099005860212703240) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 8560226075896518934540) (lf 13624270987)) (node (lf 7315365933) (lf 5100634128) (lf 1062950674377670712) (lf 7315365933)) (node (lf 53331750412365) (lf 1080977167783411756) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726059) (lf 990868890211549196) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537312389) (lf 131952334995472) (lf 8707809040083765051412) (lf 10537312389)) (node (lf 93091568025198314593337380) (lf 963886874261880848) (lf 9003056057440805912656) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 131948912148532) (lf 7852433429) (lf 7852433429)) (node (lf 1135043461982863572) (lf 945870277333106768) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121508719730837) (lf 837765199141748782) (lf 8707773020082839044132) (lf 121508719730837)) (node (lf 68723839311917) (lf 1134992876326453276) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555767885) (lf 8855419045659984740416) (lf 53332555767885) (lf 53332555767885)) (node (lf 1974497) (lf 1062940778772611080) (lf 1974497) (lf 1974497))) (node (node (lf 100617059360903) (lf 123158389325900) (lf 8707755008982864412714) (lf 100617059360903)) (node (lf 7047094345) (lf 8265105207707556298792) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 8265096221399022469198) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 7453223273088327909388) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 8707601870102859120652) (lf 90119)) (node (lf 8486322021408760414342) (lf 963883583041880142) (lf 8707800044979138199594) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 9150666016837537234984) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852630117) (lf 8265123242996786741326) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3539297) (lf 990868890010189836) (lf 1155085)) (node (lf 59927477723149) (lf 123151745122320) (lf 7453376421863937851452) (lf 59927477723149)) (node (lf 44535523123217) (lf 1135023662652096556) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727060930637) (lf 909808494965243924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 89620667007004) (lf 9003001981259928535060) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1135023662652096528) (lf 9003002015344788996178) (lf 93696104730989123407855638)) (node (lf 134155184283858) (lf 1008922871206674484) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121147447) (lf 1098992666073096272) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939724) (lf 954870335063883822) (lf 8117513238520078680100) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 8265096193911231774748) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057693) (lf 927851479636213832) (lf 68725987057693) (lf 68725987057693)) (node (lf 3187075) (lf 93464394285064) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 9002776796880513089548) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1117010368419266646) (lf 8707709977384637136946) (lf 57728185999397)) (node (lf 12175328519691929477130) (lf 117653515960364) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7047274567) (lf 8265123247394833252438) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3539315) (lf 8560027921910960783380) (lf 1171471)) (node (lf 7583834159) (lf 105557411659792) (lf 945859281747066940) (lf 7583834159)) (node (lf 101553901283135817486237712) (lf 7084369475098456277038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 138554573168868) (lf 1098968476817285156) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10738647188) (lf 1116999920441557020) (lf 7674611236765148987428) (lf 10738647188)) (node (lf 66524279136297) (lf 7084306414808068325404) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430027926) (lf 8043744286519220420662) (lf 14430027926) (lf 14430027926)) (node (lf 16712016057) (lf 1099008059235991647) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269903) (lf 123158389325876) (lf 6789203551122010554406) (lf 1269903)) (node (lf 11806208975238779568160) (lf 963862685005742120) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139103053717661) (lf 9150539933640156676168) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293453) (lf 1098979471933243400) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3539279) (lf 9002839847275296391180) (lf 1105927)) (node (lf 32438747504683) (lf 85767007469584) (lf 7674692312553558081592) (lf 32438747504683)) (node (lf 51132458688525) (lf 1135009369000722476) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751456828358694338600) (lf 76972189384712) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957257) (lf 3441021) (lf 8560090972305744085012) (lf 5435957257)) (node (lf 92487031319405306755432466) (lf 1008911876090232848) (lf 9002920943954426413126) (lf 92487031319405306755432466)) (node (lf 12470512453668972421138) (lf 8855392014166615818286) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 132506990739664) (lf 101160975851576) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12550627467) (lf 95668450738220) (lf 6936804524210208047140) (lf 12550627467)) (node (lf 33539064487979) (lf 1080949679992438812) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691900407449987498056) (lf 7600959383852160712768) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 14020088509751603462204) (lf 846758097832804360) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 352291) (lf 1008913531397734458) (lf 8117513239619590307878) (lf 352291)) (node (lf 12027736550504854519879) (lf 7084369471799921393704) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 12986944728738332016672) (lf 963883575726948428) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408159) (lf 114355115524104) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152083120300038) (lf 3277145) (lf 9002902897670079692812) (lf 9740205152083120300038)) (node (lf 7315234859) (lf 963862685005709328) (lf 8707773031077955321912) (lf 7315234859)) (node (lf 114912858300615) (lf 1080973869248479276) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150634525732254580904) (lf 738667311078342668) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 107214597963792) (lf 8707709960891962720276) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 119852807847952) (lf 1062960569982320714) (lf 33538930286629)) (node (lf 5704933397) (lf 954868679756480564) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 990900776048754758) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914386186381) (lf 123156241842220) (lf 9002857874867945439268) (lf 103914386186381)) (node (lf 68723839311931) (lf 8855301932278463594524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 8265069192104676802624) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 1098968476816801800) (lf 974959) (lf 974959))) (node (node (lf 125355399856260) (lf 981894683016511560) (lf 7305757423382114566186) (lf 125355399856260)) (node (lf 5436416071) (lf 8043681228427855724584) (lf 5436416071) (lf 5436416071)) (node (lf 1876131) (lf 1135024762163740748) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 6936642381429482881036) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7674593209172499939340) (lf 1106053)) (node (lf 31338833174565) (lf 1117005970372755534) (lf 9003074050948594499626) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 864786790262095916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 9298167932724164952142) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3309929) (lf 8707854071681992327180) (lf 42334217805837)) (node (lf 96218677297294) (lf 95661001654288) (lf 8560181066288524214332) (lf 96218677297294)) (node (lf 53331750395977) (lf 1008926169741606956) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 990873288258060308) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237139) (lf 878301993364799516) (lf 6789149506826970382372) (lf 1237139)) (node (lf 101717107859607) (lf 1117010363385823248) (lf 1098999263142838360) (lf 101717107859607)) (node (lf 1761367) (lf 1080987063388209204) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1062964968028889170) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270359) (lf 1080971124630487086) (lf 1044925280483475492) (lf 270359)) (node (lf 105565801365660) (lf 9298140883638609985564) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725718491165) (lf 1008916274136842312) (lf 68725718491165) (lf 68725718491165)) (node (lf 3318163) (lf 846774590507466760) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 7674647252368028483596) (lf 2483101701)) (node (lf 7046766601) (lf 1117012567442522202) (lf 891810588660383794) (lf 7046766601)) (node (lf 129206509461643) (lf 136347495333932) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638257831) (lf 8855446079352376918102) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301723143) (lf 3252619) (lf 8560036929110215540756) (lf 5301723143)) (node (lf 7583670313) (lf 136347495333904) (lf 1044938474623008828) (lf 7583670313)) (node (lf 132506252353743) (lf 7379562416274619760686) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 891806191083634730) (lf 7449731119) (lf 7449731119))) (node (node (lf 12349341844) (lf 783718705078321192) (lf 8707628904894762926116) (lf 12349341844)) (node (lf 66524816023593) (lf 783712100156801052) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 7822284280641524072506) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 828739301008310280) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362346525) (lf 954870335600754742) (lf 7453313359374526644262) (lf 4362346525)) (node (lf 1663171) (lf 1116985074618040360) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520860) (lf 8855401035659521736776) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178773) (lf 945859281344233480) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3342673) (lf 7748479264659274694668) (lf 4765048839)) (node (lf 102816082649227) (lf 1080949679992307728) (lf 8560136028093227171896) (lf 102816082649227)) (node (lf 5436448781) (lf 954868679756480556) (lf 5436448781) (lf 5436448781)) (node (lf 132506789404841) (lf 97862910623752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5570256915) (lf 3383707) (lf 7305739396888977145876) (lf 5570256915)) (node (lf 1089973376620322978) (lf 109956263641104) (lf 945864779305205830) (lf 1089973376620322978)) (node (lf 133605361361107) (lf 9298167915131978907694) (lf 133605361361107) (lf 133605361361107)) (node (lf 111830139851395719213236274) (lf 1098979471933562936) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286173) (lf 107214597963820) (lf 828752497295687716) (lf 1286173)) (node (lf 103916399648939) (lf 783712102170083356) (lf 103916399648939) (lf 103916399648939)) (node (lf 104575551798932480008470554) (lf 8265042170506912530496) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980484317) (lf 1098959680723648520) (lf 16980484317) (lf 16980484317))) (node (node (lf 1400995) (lf 927848738507571264) (lf 8707854085975643488294) (lf 1400995)) (node (lf 118211393167559) (lf 7379535391378320605224) (lf 118211393167559) (lf 118211393167559)) (node (lf 843877) (lf 1117005965339246668) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 1098993765584617480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033271307) (lf 3490139) (lf 8117477196528920117260) (lf 5033271307)) (node (lf 33538124898317) (lf 1134999473395925008) (lf 8707800052675719594040) (lf 33538124898317)) (node (lf 114363102478534) (lf 116553870311468) (lf 114363102478534) (lf 114363102478534)) (node (lf 7449976939) (lf 846753702135431180) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981046450943836164) (lf 109964249595920) (lf 9002902902068126203924) (lf 10182981046450943836164)) (node (lf 64325255864357) (lf 954876376337989648) (lf 8707908148962381332554) (lf 64325255864357)) (node (lf 51133264076821) (lf 109956263641140) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187076642734132) (lf 945866978798223434) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 103914654638229) (lf 131954482479148) (lf 891802892078989348) (lf 103914654638229)) (node (lf 33539064438813) (lf 9298059818845317169180) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 8855392024062220468288) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072825) (lf 846767993437601800) (lf 2072825) (lf 2072825))) (node (node (lf 88859811120682653817520134) (lf 1135017070347386952) (lf 846770194340085802) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 927833887450169384) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892515) (lf 1135026961187029068) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 7748299120674179547148) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 6789167508031340363788) (lf 1597573)) (node (lf 2751782921) (lf 1080980471888609364) (lf 7748461271151486107698) (lf 2751782921)) (node (lf 127557309112518) (lf 1080959575597105196) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638241445) (lf 8855401042256591503444) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 9003074034455920082956) (lf 81000834017453136196747268)) (node (lf 3154485289) (lf 95662612267024) (lf 8117477222917199183932) (lf 3154485289)) (node (lf 53331750395921) (lf 1117015860944044076) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824881924623227781164) (lf 891802892548751396) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12282159251) (lf 900827138327379996) (lf 747687704002871332) (lf 12282159251)) (node (lf 101167352037526) (lf 1135026961187029008) (lf 9003056064037875679324) (lf 101167352037526)) (node (lf 48934106488855) (lf 7822284278442500816950) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 127550328922200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 516123) (lf 107214597963828) (lf 8707854084876131860516) (lf 516123)) (node (lf 138551150198940) (lf 92362466754600) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103322218715) (lf 7896134315027861192776) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 1044932977064558600) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3342667) (lf 7305739392490930634764) (lf 106501)) (node (lf 128105521160359) (lf 1135030264486920288) (lf 9002947954557074407474) (lf 128105521160359)) (node (lf 1053955576127045770) (lf 100060658843692) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500754985) (lf 9298239994716249522262) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745222791) (lf 3449251) (lf 7748398204264028389396) (lf 11745222791)) (node (lf 4362412049) (lf 1080963973643681808) (lf 8707854098070271393852) (lf 4362412049)) (node (lf 131956429430990) (lf 8265006131814288850990) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584194665) (lf 1062942977796333610) (lf 7584194665) (lf 7584194665))) (node (node (lf 3959644179) (lf 864783498371137576) (lf 7305712384087305895972) (lf 3959644179)) (node (lf 136902151184567) (lf 864776894657429532) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 963872580610654266) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329366077) (lf 76971719622664) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6510092321) (lf 1116999922186387510) (lf 846767995316830246) (lf 6510092321)) (node (lf 1459212463857270788) (lf 7822203205952626606120) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 778331) (lf 8855419050058031251528) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 1062952873400696840) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 8707709956493916209164) (lf 11208417415)) (node (lf 837765199679471754) (lf 783718697226534928) (lf 7674737348549831868472) (lf 837765199679471754)) (node (lf 7315496973) (lf 1080969471201902636) (lf 7315496973) (lf 7315496973)) (node (lf 128108474212521) (lf 114355585286152) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 107212852920336) (lf 9002839851673342902292) (lf 10403094675)) (node (lf 31339638579237) (lf 981894675969933328) (lf 1098987168514900038) (lf 31339638579237)) (node (lf 8929206034056095482002) (lf 900819985864507444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134156727763122) (lf 103360469073980) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 85837127537679366701088780) (lf 107215269134380) (lf 7305757420083579682852) (lf 85837127537679366701088780)) (node (lf 103366643826858) (lf 85767007666204) (lf 103366643826858) (lf 103366643826858)) (node (lf 121510733439131) (lf 927847081589702720) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527037) (lf 828752495148040200) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88253503491431971867082756) (lf 1080971125838446656) (lf 6789203553321033809962) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 7822284270745919422504) (lf 118210990497927) (lf 118210990497927)) (node (lf 942183) (lf 1008922871206674508) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1044956066809085960) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476770955) (lf 3277149) (lf 7748569336651822268428) (lf 11476770955)) (node (lf 3020201997) (lf 102258474057744) (lf 9002956965054864048184) (lf 3020201997)) (node (lf 113813011087502) (lf 136347495530540) (lf 113813011087502) (lf 113813011087502)) (node (lf 8255266891) (lf 936825694683004940) (lf 8255266891) (lf 8255266891))) (node (node (lf 10182981059645553156100) (lf 117660831105040) (lf 9002947938064399990804) (lf 10182981059645553156100)) (node (lf 64325524299797) (lf 1080977167783411728) (lf 1062963868517204048) (lf 64325524299797)) (node (lf 7852499029) (lf 116553870311476) (lf 7852499029) (lf 7852499029)) (node (lf 139104664461525) (lf 1062960569982206015) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719763613) (lf 95668450787374) (lf 7748542328248197529636) (lf 121508719763613)) (node (lf 35738221977629) (lf 981870486714155036) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605901) (lf 8855401031261475225664) (lf 68725718605901) (lf 68725718605901)) (node (lf 2040049) (lf 91265370996744) (lf 2040049) (lf 2040049))) (node (node (lf 127005338443943) (lf 117660831105100) (lf 7674737340853250474026) (lf 127005338443943)) (node (lf 48933166964745) (lf 8855392010868080934952) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 1117024657037197388) (lf 1990851) (lf 1990851)) (node (lf 3473719) (lf 6789140486433576091660) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 7748398199865981878284) (lf 1204363)) (node (lf 3825541157) (lf 1008923975214694486) (lf 7453331380370105925682) (lf 3825541157)) (node (lf 50033081294923) (lf 105557411659820) (lf 50033081294923) (lf 50033081294923)) (node (lf 1099008067021611172) (lf 9150593983432754987092) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9463480452) (lf 3457393) (lf 7305649324896429572116) (lf 9463480452)) (node (lf 4362461225) (lf 1080959575597105168) (lf 936852082492309564) (lf 4362461225)) (node (lf 62127843385361) (lf 1135043453861691436) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135039063399416036) (lf 90166329540644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 6789167521225479897124) (lf 14429905047)) (node (lf 31339772813353) (lf 1117024657037197328) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496542763149099064) (lf 1062970465587028060) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1319067) (lf 113262784528436) (lf 9003074047650059616292) (lf 1319067)) (node (lf 516151) (lf 900812289283031080) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 7896161336625625464904) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 936849882931986440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 828739303156154380) (lf 10000375941)) (node (lf 1044936279962468516) (lf 756690501989793808) (lf 9003001997752602951730) (lf 1044936279962468516)) (node (lf 44535388921869) (lf 864793387331960876) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129453998121) (lf 9150666044325327929434) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3219847) (lf 7305712375291212873748) (lf 44531361898505)) (node (lf 11216124825265393434640) (lf 900825483422728208) (lf 9003074060844199149628) (lf 11216124825265393434640)) (node (lf 50033618231379) (lf 900815588086579246) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 990889780932476978) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537361547) (lf 1008913530189774888) (lf 8117369123332002562084) (lf 10537361547)) (node (lf 16711688377) (lf 954848888547016732) (lf 16711688377) (lf 16711688377)) (node (lf 103972048137830297584173128) (lf 8043744288718243676218) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 14020088513050675347516) (lf 738671705165299720) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1581217) (lf 900827140340645946) (lf 9002857875967457067046) (lf 1581217)) (node (lf 1630279) (lf 900812289283096616) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 9298167929425630068808) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440925) (lf 1044943972181000200) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 7748524300655548481548) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 864783491727163408) (lf 9002902921859335503928) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 954873077803057196) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 127550328922120) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 13086588944) (lf 7748479269057321205780) (lf 14161207443)) (node (lf 64325524299827) (lf 1135017065582231568) (lf 8707809069770579001418) (lf 64325524299827)) (node (lf 48933972369429) (lf 954865381221548084) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 909835982755938374) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736230924) (lf 113262784528428) (lf 846766895805202468) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 9297996768450533867548) (lf 1548349) (lf 1548349)) (node (lf 990912328639266970) (lf 1080969471202000960) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1007735) (lf 90165859352584) (lf 1007735) (lf 1007735))) (node (node (lf 88255274414894044026257412) (lf 109964249628744) (lf 7305739408983605051434) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 9150449844055423057960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 981902372551442508) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 1099008059235991560) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476885643) (lf 3440993) (lf 8707800028486463782924) (lf 11476885643)) (node (lf 7315234829) (lf 113254932512784) (lf 1098979471933505592) (lf 7315234829)) (node (lf 62127843434573) (lf 963886874261880876) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 1044912086343999500) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295474325) (lf 131954482479120) (lf 9002956945263654748180) (lf 14295474325)) (node (lf 93091568025198314593337364) (lf 981901273039798288) (lf 990907372917162066) (lf 93091568025198314593337364)) (node (lf 134705007206611) (lf 138546787221556) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027414004498644) (lf 114355585351760) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121508719730829) (lf 864786796906020910) (lf 936838888352776228) (lf 121508719730829)) (node (lf 68723839311901) (lf 7896134290838605381660) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057749) (lf 8855446067257749012544) (lf 68725987057749) (lf 68725987057749)) (node (lf 1974465) (lf 1098969576328445960) (lf 1974465) (lf 1974465))) (node (node (lf 127005875364007) (lf 131954482479180) (lf 9002902914162754109482) (lf 127005875364007)) (node (lf 5436416009) (lf 9150548923247225389096) (lf 5436416009) (lf 5436416009)) (node (lf 7315726437) (lf 8855392031758801862734) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 7674584201973245181964) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p36611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc0bd809c817f159c6c4859d0b2a2db46c79391017e01829cdc1db0bca178421c483189fa13dc27290d324f249cc06d93a8878717f42f285e1077613dc27288310871076e7d0814924fe17f400f8079207e00ac20281db27360eec9d593a924f1076e7d08079207e00ac04191e3078617f440f878f0faa076c93e861b229e4f3e114933a83b7206c3c587a51f4201e481f802b00d64eb40ed4451805611440618092a79b4dcc40b53ab88aa11049d553a98bca178c26c84e527514f2e3ad86a289f71cd427d86eca793111493153c78386077c9ca82e321a6036490c53c5a72e0ef486984e501b649ca9e1c67304e61a429e0c7370d254efe1f09258a77b06fc09453bb837204a23dac81d0f1a1ed407753b9813605840b681aaa76f206c9dac8af11294ec614182e32762478a9d0c2f50e6e1bb20a4c61924fa05249d0861d229e00f42fe93b5275d4e8e9d187dea76b18748a78619276709e493e53b184ba492c1a79218829318748a7803d0c3249f42fe93ad27620ee41f28148a76318748a7861924fa4e7c01e85fd103e1e3c3ea93af84464cea9d6c44308ae4eae9318079207d4e863ea878f103e1f343c388230c3a453c01e861524f617f42f285e127420ee4221844d24c649ac7d08437274f116c23392590c4e0f2e02683caa743185493d84051f4120c693c855524e51b6e8a782850d0600d493f81c30bfa179c2f184570c3e20c436d939503be486486982f501b20b4c9258345069e478c0368673049a1f7c3c3881711260ef437286949063115c2fe85e50bc61f343ea87870f1e20c440f83bd272e136427b84e521a649e493980db09aa152c2aa926300de4e6633884268db707242fe86170c2a453c93f828505c6077a31fc11f0629076e7d080c104fe024a0a4c14924c6020c03c91e3207e076c1e1c27304d649f430d914e83b7052493193a7103e1e3c3ea881b0f161e9403c903f273217f403581db012505269cc85fd0bbe01ac01180190292205c40d881f0f0e1e2c3c78831111222543ea863f24f6185c3098615229e49f493f81c3273e19c434a81df084a1b6c22d85dd07be0f0c92c463fa732052440b87871062177c035802300320fac92c83df08b6109433c867123c649f403b861b207e453c13b867923c601dc81f881b0f161e9403593a1012505262fe85df00d6008c00c814924fe186430a861d24fa49ec8a7867107d64e7c92c83df08b6109441887870f9a224c99d863f0d2105262fe83bd09b24e5c27b84e521a649e49398149275649620a4c0230bc6007c26a814909a6177c00c801107be147c05a81ab02e204129d5c3ed1f414e9e2fe85e30046007c03c903f006e0ef426c93a724b20fac93d861524fe13dc2729279275349cc2aa84d4a74f13642f185df0046007c00c83df08ce10b493584d507fa49cc93d84e50c2a49fa9d2c831274722f440b53a181823e820edc079207e00dc04191e3038e177c0118019018a49ac9d081db229e185c93d83eb24b2119c1ef53a180ba3e829cfc26d050a478c03b903ea73b00dc0e3826b0c22076a9cdc3b9273300c47d053978c1a00ec27e83bca72b183c17c81dea727047c2925391836206742e187c5119e21ea9c7c54b0aaa49cc364938d819a13129c5c7d3271322643da53878fa61e343da80f2a70b067443688c50f8d4e0e0d18294a7031fc446788b0a6ff185c0f1537da6fa09e413b8f3aa6fb3ca413f8f64a6f701dc04d5353875e4d4a34bc62f046e0c3c02b82068d271a5c2e88692a6f3048c9bbc12103554d4e33f8083086d035606b80d50355222e3f488bd11511f6644587d88fbb07449a947918f221f72415c87910554dd645e8830a6e71e1c4115371839607929b7c823111722f4445483b914220ea9b6c8bd0fbd4dae08a81aa90af1e3442b53698c4e0f2a9b3c78911194d9632385d70dcd20963c48824a6c722f43ec47ab8396079a353c88111421eaa08cc119023a009a351c6a70bc21a8a08bc11b022e009a9b0c111021e009a9afc1430ac1346e346808d08b12f3602d82068e07036416846fd8e06178c37e4bc7978e0cac18e832917992f1e5e38d1b063e2f7a5e3c321065a2f1a9aec27904ee0984812535ba32209fc8015359a33e09fc804535784fe09948f94d2f86d234ba9aac4eb09c249ca9a9c0d90da60b42932c455088a49929a8c1b9269f044c096534d827e050c21c5267888a115c933534b8346069c0c35349a692415c22a92b6a693115c2299052a68f0fac20284011f794cee0e181daa66f07342f582cb04110b5616a933b266d4d068158ff905c6416299dd34122ce0b5c91442d5a6760bac16a82e722894d161d892ab20b24afc22b89f313f212fc4fb534382820d629a0c2d905de44d299fd32f13ae23b41548980a65f4cbc4c782a511fd4cf61d883af253a4aac95c84410a9a27e299bd33726774cec16f82f522654cee8aa82db24394cde8a3921105c6494a99ac6b90d764aea998d33526624cdc99ccd8f09422b3a99bc49b090a372a99ad3351be22bac24e8d90a66b11ec999cdbb092e2b6a23dc48f092611ec57a53318922125423f8d9aa65f0a9c15e88e2a65b014c02b81aaa6570a9c15e8aa0a653052c2b053278672044c0955325807e0412991c4db09d643ea990c4f3076d4c7e98f908b08aa4c3298fc45708a6421a98ec1b7074d) (ReplayFast.packedGroup 6 0x1f1e3e3819ca8e700ec1dd54718c2a198ca37c5eb0df551b608a812690c3221443047f5916e1fd2a35c8ad0dd551a608983430255519e0dc8126a8cb1bac1dd88ad903e22b2a1cc0cb2871518e029945b040951860e0812ca8bf016c20c545d80b618c41f1545b816e02cc01354598bda0074102545782260c522e1c5b50b854e9e24a93a6a8ab0ab41578ac8a1f313c427284fd21f1134e1d884d287ab04541ea5453835e0d940998158a8a3184c333544f8a721604a21944d8362221c0ac87c3902a1f0aa25c13b0e5e12fc2a845c78b6a171aa24c5390a5e2ff2a23c62f0ccd0c4e0898312a88b21fc45ac8b71169510e2da81b10b02170aa20cfb51e72054c7a6543f8c5e198aa1ec44308ae41d2a1dd10709ce4c1aa1cc03b01e64f969f283ba89a71b5426954378762142a1eac3d50a4d50d60e0812889a7039426954338832106c23383e2a8630ebc33f85faa85f067ca16c1a502491f9640487e4a85706e40d28184a853036c26a42c583920b12a13c2a9197550961d880db09a5508e1d884d2a8430194a0fc88f0f3f21e43cf541d82260c5a101c1cd0c5e080aa0dc141030d506633f808304b9505e2d284baa82b1b7c3a0541383760eaa0f3c1cb0c3a079aa08d4112032099c82b541184fa098c812535784f64d5a323c6030c8d503e2888544a81b2b3c5b6808918b94fc613993f0a5a710141f692d2a80b5014a068443211d50362209404a8171014a04c6030775501e0e58233062a0822a02d07308a641baa01c0c5018e3cba808c22f042e40427becf7d04323f6aa00c1150a494ffe369835ca7fb00dc9f953fb833e069409353f9838e01c412653e983964fa29fbc6fd27eb1b4428453f38c120ef29f8c4570c1219cc0e3806d006e09349d183bc903f21e440f53ef833e069409653ed8c3a1bea3dbc8790f6d4fae02081e0a7d301040f353e78c321d5c37d53e590421ee640487b89fb33f342728fd8979b18c45e653e38a72170a44ec8c3118a22729f0c5b5094217129efc44d0c120ee29eec6070e6e1a529edd36d0f994f66038824a8fd322f43f453d7a7ae1a243458df4a7af31cc3438c9883cb072c02181e4825f0a8c15c8a92825704ac0d0812ea7ab039426b4307873e0c1a9e9c031077201849e8c1db10314f1e30b9370a78b00c41dc53bf875a015405d83e2a7670c2c5e652f388a64bca9d8c45720f14eb630b93ab80824dc29d4c07908694e9e250848915c1055e2da85c502ae4e8643e939f918a1ef29cdc1bf014b045409640a1814200440524205839a08129c7c079086d2f360e68bcca6d34da4222844320fd4da696d845720d1478e09a85529d8f02ec2394cfd80f210e2677c4cf0ac12256229845520fd223683d845725f5220e309867b0d4120c64088823910a220a3efc03f01aa009a3ccc113037e0cd4096478d8e5e04ec1a5418b8daa039416841898312067c0c5478b8c0a07723c3c2110db74cec1e1c06304931f3c0edc8bf0f3102fe2f185e70bfa02fc93d86170c2618548a7927d24fe070c01e878d03b61b6c92583c31062077c9e382e31046486440b881b05a61e1c3c58345069e1f7c44a91e30ce609241518690906302fc93d8617229e184c9d946db83860bd414181de878702fc93d861524fe184c93e845324f2110c93185e10bca4eb421c88310c2e1b6c81f817f0786205c3c38851271e434c3c7c03f01391e363ea878f103e1e34446924a8f1b1f543c7881f0fa61e3445587d10f16225405f927b0c2e453c01e861524fe184c93e85fd0e6e0a0c67783bd0d2a20c4338926299df02fc93d861524fe184c93e8617229e17f42f285e108864eb4229926324f220c421c93a10aaa1b24939488d817e49ec309927d111a110c93193ad07870f0c7d0488d817e49ec30b86150c2649f436d903f229e00f493f85fd272e0ef486984d9007e05e49e28104878702fc93d8617229e00f430a927f0bca17841e183ed07fe49649358467086d208e05f927b0c2e1854309927d0db640fc8a7803d24fe17f417c82f505c6434c925921901b200fc0bc810509b20ef49d6809c83b702fc93d8617229e00f40e1861524fe184c93e85fd0bce178499d81dd04da4e7c9d841498032027205fcfa103b6453c11481c30062052493f85fd0bce178c05f81dd05f20bd417190d32496486406c82d3069e478c9ce903f0f2700fc0bc80a4817f3e842028149006202fc931927f0bfa1f543c7881f07720eec222844109fa40fc93c90d30f1300fc0bd80a48d1f0aa432241db9f4208bc30d927d1d923b1c0a4927f1f42101401880bf24c6110c33885fd077220643c4888d10361e2c44a81db24d61adc2fe86450c961a3c31286230e6a1b7c399876d119a1e4c43d85c119de33f42588cfa83b718cc2fe84790d6a106c325868f0dbe33ba085d3b50fa102fe0ed85e50bc210e405f9279029249fc41881db1f4210141e188170f0e208c31985e50bc2177c21b93a724d6106c2258d890a0e13240858047009a4efa085c633029249fc0ed8fa1080a0f0c40b878710464e9c20d845b10321e243cc93691f4217942ef925907c2016c8d9821d00c902fe0a4927f1062076c7d08405078620643c48799102e1e1c42888230c6617942f08ec71d924e6c2a58555271e49cc86986c9098a1304004810b019e10dc9d3926b083602fc227903f2723)) (q (ReplayFast.packedGroup 6 0x2ec23a5507821a541aa98c16f01a954bea8b82d4aa5b01dca95c67d04b554a61c694cc869b1ffc1a6552788fa125c2478ad09bef37dc23e8e1095730c7455c466b8da61bfa334c6690bbe19aaa92c0b703fa0a52a91c0fb0202009aa90c4c90a49547e02581c4aa3b06a418c551b9596360c15a8c58aa331cac3a14805900a0562421c84311011e36161878caa2f036416655158ffe1e32a89c11f0a4d544615d82b5175d543e2e193fd0e815436a2d8294aa170ec41d7855eaa1302ec14a55078e160c1aa59cec7283253da423c12d025604049b04841a96621023cac795108d4e56086870b272954162b181a708e5540e19994faaa03529c0ad48058f822012a7fc03f26f51ef62c387bca9fb07cc14854fb83e60a540d48316a973052ca5c54f989924e4aa7bc0bb052553d604987a9104153ce9b38818a9e30f3c23754efa56613f487054eda7fa170a0cec809026a1cac0ce85150aa153ae0a18599030d53a69b0812ca9cf17842f886fea9cb18740f154e38bc2096aa70c61b0f55537e1e98474a9bb0f3c20954db8372061a617c86d10f92abe0ad87c110211c265578709185d536646283baa9af41340608faca95706e40c047098e1252ac55754bb826652eaa6ac13d027e009aa69c1150a4d52ee1b994baa9a30b4ca2b54cf86220b42a66c14106b5532e07f8128a99308d4a3e54c7883e1abc23154c580861eaaa61c8111046171aa60c1ad297a0b161b982c4a97f010c09254bd8b0e0c22a5cd4b90ac152ee396834ca973062c1ac501d84ee4072675c899101920be4178880985f33ac1588c2ea96f03f407c8026a96b05f40954845908a1f22a59c85f0a3952c607f812aa95f1324a0054ad863604aaa55c2b5185d34460ee88c58fae2082449c72f083e154a384c77f1a211ab60d181a902490b163968133073a161c0d885b510f621f43ff939f11320d341a5815902b61d0c3a088c500da19cc36580cb01161a44449936d0fd2177412582c50e121ab43e254a9a73e1f1aa53c7c311955296142901ca947068ca50c1a9024d527e1e885faa80f501c184549d8c5e0812a4dc61b03c552660a18562a92f0654a4ac6a908c5524e31883e0a7c306c49f054918f7221a2a47c1b901fe060aa46c14b0ac54f869f093a102b5522e08a80e9024d52264188308a90f044c09454778266056aa31c079014551560ad93a10611228e41188a2a897215c40e54338e561542a05c0ff024d1f2e44c87caa80f1d0c9fec89910f94f6602193c6a77318b43098662a72b06743e453658c1a5192990c3cf0a4d4c763958878a3c7161c2e148d5a6f6026c059828e91a7201c44348d181ca1b5416948cf801e006c08248cd91321d1a462c7410c0e1d0a461c03f277122fe1d79432917b501c10248b78c024d92457c1cd28ed055e0d881568f0f00bc3c34895839a518a27dc60709f5223644a888c91570aaca2a48a78b6e512a452c45727f92286018940a825f0aec09748858cf24f6243cc5b723c51e2e01c93948b8b070c3c541d78386075a126c1c70499092e0e3824a861316d42e241ef873e0c220e2c1c503dd07b60e281ec83e307140f84305873e0c121a4c39d069107760e181dc83b3070c0ec41df8386077a163c1c9058d21be1cd931c874f0e6c1d3481580764c822a7c5b70a9d154e2db855288c716ec2314795902a1e52409c8151025201e40a88068ff720543fd419d910a06723e0c8850f81211644288449013221443747d790121f5a3d4c8090f511e8640487a08f4f21e43d340519142014244fc8a1113d210e4508842905f228441747ad916e1eb23f7c8b70fdd217e45b885e81a723140694899918a230a436c8c510d920e646288389003231440047ed918a1fb23e2c8cf0f891e16467878490d7233c435485b919e216a41ec8cf10791ffe46787fe8fe3233c3f84889913222aa43bc89910ed219e44c88668ffb22643fe4875915e21d2426c8af109920ce45788328f4b22bc3d24865917e2192425c8bf10951f9e45f87e68bbb22f42ee400d917a0032428c8bd10a11db646a876c8f9723443b647c991a61db23e2c8cd0ed91b3e45386ce8f5b229436745dd911217720cec7c903391e563e5819c8f0b1f140ce40d38f5a034a028c79500a100363c2800c8f7b06c42da85c510fa23143de813302b2230c396874110f6233c3ff82e506970e741a5434d873a0d322a8c5b70aa1146e2dc851a8a3b16e428e44618b761182232c5bb08c917062da85c0a64713cc9915485836e170aa18c1cf286150a61d89428a76718c49d953eb83964faa9f0c1b527c14fe633c93f8a7530ebc9d453d58daa4f5267ec3af19f91e361ce878ca6ff072c9bf538f875e4e3aa41c59f26bd07860e581e083c7072c0f14257839e095a12dc1cf04b509660e7825888770ebc21d4435875e10d2219c3af08651c0e0e88702840f07341034209839a082212ec1cf04b90b360e882cc85a3074416844d78762135a268c3b109a108060e6820087c30eb41f042cf83a20b3a169c1d105a5097e0e7825e87c70eb41f143df875a0f7a1edc3ad07b50f761d683dc886f0ebc21b4439875e10e226ac3b109a94d361d7934ca8bb0eb4a2e54818676515aa3fc61b275550660e79418a8fb18740f2418b83a2062a34bc1cd0d2d51ee30a86faa8f3014c102547785260802a3ac0db0209) (q (ReplayFast.packedGroup 6 0xaf462456a98c5207b2b53d6a705c20be491b56a7a1ee0b8c86050c7ad4e490417c90c6ad4f0b8c1709108ab4b0844ad2805ead4b14cca9d56a388a6110c94b56a18b6a16e4718569f9ebe3e5416d8fb0ad3b0b0c17f569b8cfe020c2cf8438ad33564436356978da61be2124c24900bd596e01e965aad2b01dc12e5693826a5a3ab48c1b102b1556e0da848b2ab55a3e0d8815aad1b0faca3954ff82f253fa5f9cbf30a662fd2b45c6d109ad5a263699612ad0f1b4c37d55778c3a08cc9b8546580020eea415c82b0fa94f6e01695b29a234f6c9fc463981b20412079d38b01e518de0bc878e8c6b173c2eb863528ca0eec31b8d108c6b173c2eb86350c7255da079c03901e55a1637a85aead0701dc04f568183da59fe9b18796acfb17c42f186a4ab6b00f4ada567b80ee096ab3cc7a11059589627084412c4959de168835c9c4b1b84712478780961e1a9d7c0350c0a09dc9d75675880a4f12b39c629009608740f653cf8c0a4f3aa07c81d10ce503ab38c67d04b959be36985052bed59b63ac87008f2b1e54231566b80220972afcc54d2bf1190e9b38642acd31b4cb33c0d905a5581e3089606accb17642135663a88a1c72b30c4430ce2215442b8833103a109c00193f2acbf178412e55c98bbe5722b2ec4450779596e1de88c52c0d02be2f884d6815b02b4057800cacb318749f45657869e0e3ab2ac03d2ade0ef2b29c455077959462a0964f90ca2062b26c7a50f35592e0db872b0ada59261bc957119d61d02b23c02b018209dcb22d5a500d1590e06d84d0a7ab0ec49ea564185f20772afac6452bea018ab1fc61b298958f60a5835aac7719c4af1c6092bc5524e02d9492ac7316d42bf86dd27c658dea22871aac6b0ce418b54f3a9e61912b19c34504b958c602781ecac5f18bcb0a562d861608227aac2850f152006400834a9e873d0c17182e51e7d3d0e7a182f91ea958ae360869d0bd21c9cad456298c5a0f7a0efc2f50502077ab13c77d0d4558962a68dd4ac4719f435056218cf610dab0fc67f087157eeafd82c6ac3b01bc2248092ac3716a40a185b2ac3316a42d99617828615921e5c62707f20f2ab0ac30b040d547e314951eac270c2c1684da58d0e3692b08c1150a45583e22b83b8ac1b0204041835aac1717842ef846707be582600c8436ac0f00f40ef560581a20b6c16395fb03bd579601f95e50209580ea2583bcac03083499d55ff8aaa50a2afec3a72be21c6aafdc7e90f994e1e0659386abf3034436684c4abef1d5430c8700abeb0aa40f655f386ce307aac1c6192b0557c640988baabdf114c9f947918f222082af6d36303d957ae009801f013d57a600c809eabcf004caf2c01f0139578e1de93b70d2157863ad86a4ab53184cad455df87fe5732aeec04b00c9576e142933a83b30764085c10b0d210fc631383f0abb3018ca0f864487e30fc435d8644abaf0a6c1588cb8abab189c3224897912e1e9cad755d38da2508aae8c1dd118a0ee2ae7d3d10775573601883bb27a2018aad4c6c10cc1223ead4888eab974db41264c0d94e630341528c1ea97f52fc3d555c98bd21a92ae3cb95054a2e72ae2c5e90d39570e30c86f90be21a72ae0c2bd055232caadfc67b271d56f630c87550df150e627e9438ab771c44384556180720894ab055b98be21beaadbc6d101b6140ca1155b5a9b20772ad9c04d00c9097e03b825eab63003c04f55af80da024aad6d5ad077156a602695a8ab5b2084ad5c7a100c9569ead3933aab531e7c03244258cf21092ad3c24900c95696124933a8b8b032c17085c4aa4f549c23d8d9b09022b62ad1c63100b60822ad0c67b19f9567e2339352ab3b53640ef559b8c4e0f1aaccc55519f9565e36886f8ab2b19ec34e559395960a6c65d4ca599d20a9465242cf8da60b3aac8c61b27d1563e1b28ce083cf010c0f3558d82f6518aabbd57703b9562e36895898c2a1bfaac3c17b264956163aa86fcab071b443aa8700ab032d545a9836716b155fe03b82568b8b03cc9c585c4aafb0fe4313804d079955e601c9578aaf718b41f05579a70e0772abbc6eb11121f4aabac6d1285155ce30e9370aae30de41d3556f918a4ceaab6c1cf039a0a42ab5c72d0e85075e01c81d6aad3022c0d6815aaacf068c23955658cfa1a72ab1c1bf07555586032824903b9557e025803100ca4f441db555d82661cb41a5555b8ada0c22aacc56b083e11f496c5557a65a0a520f7c70b021a07baaaac7f51005554e8b282211f6d554630883baa2a34ff43a34fa39f4608bc11091509f473e8c1118f56aa9f21fc44088b5113e1c743b386bca7af1fec44347df80ee073c3ef4e439c864f5c64a554d8e0e07baaa5c27f04f24012aa4c27f04f23fdaaa3d04504ee454aaa2d19b04ee424a721d3d71c861a346f85283aa8a4a0c389931aaa8b1c3c38a9284869b04cc1b9872d06992186382953b1172208c43085c7031e146a5a1c56d0b0e2d0a9add35b04f209dc84555438d121d1aaa0c11f0a5154fe3959406aa7b4d6413c8275257d54ee382871aa5db5014222845725d9037e07180df035554e6973844521152e3e2c185850ad62e3aa9bc187283604fc12e5535a80a1a1c22292ec8293003c0a454df8caa1b1aa67c1410355390605c94de9c1b4cdca674df79c1a37dc7204e0daa6a12842468e0caa6b2c6c2448af8aa67) (ReplayFast.packedGroup 6 0x3e2a064c6a7019158c63159630af430504bcfc2d106b15e760dc80a0a3ef47dc1f68f84af3706bcbccc37f074d5e5e436880caf2b55bcb595793ae4a3f4c1f48fc0ae4b0fb420192d4abf71b2cafd4f4383a63d0c7a782e11f31057e3bd8b4882bb05740c6815eacb71b7c3df87c1116a2324a0a87470ebe5e4a5e1d7251785550e17c965aa7fb161ca5e93fd2a854e862c394bd2742057abc9c6b70e315e4661682ad15595c965cb82b514b15c265cf82b514c1596e27e965a982f305c1579708982f28fc15a8b24972b5c1c5ca8bad15120a8460b570391565c0cb92578f8a02561a9dfd45d277e0a3a687c0010771340e6818aad0916343abc6cab306422a9abc5c2b3056a2b0abc4c2b3056a2b2abc3ccd105362c7abb7ca6d056a301a942d04704fe4a12aebd5d705660ad414e8a929ea3015c1034215845608547a85769aed25dbabaad75505660ad455f578580f2027abaed007088a45f2b83d75d056a0a741578a5691575c1c45582b3056a297abc1d18304fe3ffabbdd77b05660a7465757818d121a2c6c9577faefe0fec2018f5caeff3d7c1ff917eaefb357c6bf847d1ad15dee66182991aa15de60a5835c9b8337043468d90813302648be8441232d5dde02d8204aeeb3d4410c8f62aee74f44034574580ae5d1288bcf5f042e445abb8d19104ce44aabb5d18f0d6e4642b99d76b2e66099c89683f922455dbe8978265200d5cb6059972caedb08bc3ecc6292ce61f64322576b9eca099c7a9576984fe099c7fa4f679e863d9a57bcaf7163211f45755767a306099c8935765aeca0e9a8b5d16b1eb95d96af8871caec71b7cb1b85c69c4b1b7c71257618e0e58e2bafd3471fa15d76bae8a6b052e2a7abaec29b055a2ee2badcadb0536330abaccbeb055a2b6ababc2b115595d5656d82b11aa1575eaeb8ac905322a7ab83d707115629aaba9c4c90a0d5d4636f871aae9f1a5c0d5574d869e0c62b98d731187a0c7462c5681809a56cc3159680ae970aec5404b95972a0a8c15d8a70ae93110c9e25747867a0cfc3345745861e081aba1cc6b0d0e3172ba0c03f024d5cdeb9b840307d23d6aa61c1b729855cfe03a816701455cf627f9400ae67466cb998f64ae772e7c15d8a7aae73534c62857379ebe0fb48b7516b87da45aa417c82f0b8d0f3640b93730799577e06395deae6b0d4412e573387f245cab98c321065630cab97c1b12e215cb603b828eae5705fc286451d87821472a88d51115155ca62008fd4ae4f06dc29e94c2ae4b2eb462b82b71511521653982bd183d20c6a42883110dd530ea61886ea83f507c0315723867a315ab90c71126295c7e15e8a8aae3b05cc050571b8b4612dab8ccc25190e1b7c6425717ae2e0aa41538a78ae2f303c15e8a70adcf05fc0504b95adce2e52b8ac22f1ef95c4e10c80c12cfd5c4629e970facc6171ab86c1f3062d58d60f99634ae171e9cb0e5709857629028bcc7070e390266221845322f1025604c800301295c060189700ae0f0ac41568bdcae0b100c8af4c7d891631f2b81d70314f20ae452a570385760af45ce570180c64f449e256ffa88a171ab7ec2bd1519474e8e982171fb95bee2019190adf3474410b8fdaadef0de464e55bb854a305a907d20f05d656eab7ad28324f9311eb7a837906c2311ab7acc3f06da316ab79cb9d17620d9c5cd56f18886412a7fec45708863ff2b77c44520ad57960bd95e4addb1b943708c9ea5e34bc42229096add7037416856e9888a4a6ab3fc031080a012cb39967f00c55b9e1548a54adcb10147db543985ca50e2b71c6cb01960b1aa79d4f307715b86b70827d04f6401ab70cff904fe4592b6ecbe1070e2c9ab6bc04303c157d60258817104220649b187a126ce57d2b68d04d04fe4a8ab23c07f04b5569601795a483b3182c0ec56058d9a5812430c53310c118d601e8634ac770884b235561888658eaa9fc56d2a7d171601c85c4aa970bb4ab04e0d80ae3832aa2d54b2a891ef61b687bc91b35b5c46c569389e25b42b2dc6112cb55a362b79692abb700d4aed565d806e5972b29c6032d193d560e18f54aaaf00dcb2954c7816e555a449c0b1298d04ee09d8892a7c716d49f156b38c225b72036c27300d9560e27f95828237046cb5953cf805e4f3aa8fc21d2a3d58d60899634aabb0dccaae54eb837a53aaa5ec1b1297922160e080a4838f071c442478b83861e2aabac5032ae95b7e2568e40adbb00f41dc56db84ea09848f856d984ea09848f556d785420a6c4954937926e0a6414f892a926f24dc14b895491b3236414b88dcadab0e44b3ac39902820d727d1c6032ce92fc635b8bac845b3e8c10f822d1ec52fbe5f7848b17e101b6036867304955b4e20184f307755b46306840307755b3e2aa8438ad9b0a5412b56cb82fa0412b64c0d5020958e629c9638ad831674b6056c78e0e0c1ab62c23b0c2e0902b61c07700e60a4a421c30910861192b60c4c926bd5afe00f801302ea0272b5ec1bd0b99502e0dc940aad770bb41788f66ad7317b42f28660ad6f01641ee4ae187fe0f9c7de448780aa06aa23dc47b15c22ba42438dca95c312742418ae0ad6b5ad424e849b091e2baab5ad6b51632124457456b5893e124c6f856b383f20c5ab58c22b1f455abeb5780c7018a3cdab57cfc7018241e2b56d6ad218a0b6c85256ad85e60b7489e56ab856a)))) (q (q (ReplayFast.packedGroup 6 0x5d9258ccabf1b062b6a54dcb191afe2a6a54eccb515392c6658c82a9054a35da65acccb057a32da58cccb5057a332254eca9d163135fe56282a71619332e6bf82a51995360e1538a9499a361ac9958d83054a3342995d32b284d61aec358b1e996f0aa465b586d86ee5d9254eca9d054e2b1ac35d32b159532be15e82a9195d008606d8506802b0054010809cb0d312dc20a58679f42030481f4d519f6203048284cc399860a946a8586587d65752c31c2c31009618692c83eb24f520be30c869c881f20bc207585fa46e0b6c8c2585da2b6488417192a4a52b41442229294b0b74a8c35b92a0aa7f1a1ca9f5143a1520b948a158598da60b42864c2e321911b6e026802f0db5615eb928fd2b0ab10042018fb4b0a74abc2028fb0a5972b849658fc6a5eb3f1c20292f4b0a3007c1694b5f86c20ddc1bc8b5eaefb548c09349ed93da359e6b3977d0a6627924f6c9ed14695df629e8d669af30cac68f4d6b9ad635e429a852f1a9127b6513853113d9359e510853513d1355ebbe8d571ace11fc6ae4d57891212546ab584f83624e82c26c58f0af637a2c25c6092e012abe0d78377155e60e2c22c68725e14fb636993ec97df01d403981aa94cb2fbcc228a64b0934df4aa29759881a4d6ab84d7092eb1611e3ba86a4b08b11f45315843801e004405e584180aa0f7ab99c2c32a0d47f6b99826104f247f2c1fcc030a622ffac1ec07f0355228e345857d0d7a228c2e04d799aa614b46b84d6b9af2352c29d8d6aac6f14e4b1b40a382c2028ac1dc3b10a0d5b662028f3699775b648ad8263224d2a86c1d8aa1056232eac1dc29b05322b2ac0dc26720455e466bf82b11631552613c82771fe1551e020937aa3cb551c13e826323c9551e8ee826724a150461339120a6af4d5ca085115aa92551a863c58502ad305e2ce981a97872f0c15797909657305c5954c07a18e301a604cc09055e0ad45374f739ee6088488a55c7ab8e29f2c1cc1af06ee0e9abedd7db189160de0e681cb047560d61108f76afb315fcbec57b386565ecac19c28b18252cd659a8b3106ca307259ac37706c22cd2c18c58318e9591e1ab964706b160be32e86c6b05b161463a582b86ee29ca60ccc1918b1132e2658524afc31634bf058278362609ac14d4450e3d609e1c285872fd31b7cbf485c2900b55741b98133100960965a3837f1939608e36e871aaddf5bbc94d50fd89b643f2c10c0170046028ac0fd0ed07da3d2ac0ec385166d6016c028c6118d214bc62f581b899e4d7ac0cd27d08ae40fabddc31d2f75605ec0985fab02b1494290811d07bd604e1d883ad0a4125a60e883b10daa17ea4b3c96712d217eac08c32b172d603e1658358b01b0bdc8c9580b85ca44f2c04c57d18e9601ec038c970a623232c03c53d0a6a3222c02d8050a6a14b4642580598fe14ec646517187da45c2c01c3e30831600629985c710fe1fd445a81ef043245e2bffc4cb28015ac63ac86fcaa23544464d422dad6208b2bfeccaf05362afa60cca8b054a3062bfdc33904115f6e60882a514f5305660a8a86aecf5f6cbb357d3afa60a6c65b5489836e160ca4497f9865255c2bfbcca105362a9abfac58318955fce05e81aaafd71b7cbf557f183622912b1bc6e10afa58da459c11528151fb6161870705fa1fb44598718afdf160c2e057ed8afa15fc63c57eb8b825fa643f887d116a226438d875f28295f9e03d825aafcb370c6d486e119e95f766fc86e119fd5f6e13c97dcaee35f6cbb84465821a1192bf1c72b026a5f863a094a7a94e0562befc6e50e115f769038261230511961e0870b08c92ed65da82ab052e32ba5dacbb505322f4abedc26104f2482abecc37910615f5e111820d1ef55f5638892f4aed34c54229930eac6f58dc2e0511b845e085c110911aa6bb4d74bb457d3958e5f4614c8a9caedf167ca4c55c798960a946094c1598aa0a9460a4b4f811a02245a74a938636090a538d5c72ede29c41558297152529c653c829f14e15dbeae38a5514ae0a6452f55c7ab8e0ab415b82a1181d571eae382b105362eca902c405240953b608f831897df16f424b8bee8e8f53b43a356a78dbe454228dc10d0a354ff61c093fca2a3161ca5e838522a14ff636f93fc96575a9c5954c0998120ab45904f67896e3d9aa26d44d061145062509140a26344c41329008ad4f2d1c1568a4ea283122453f50c7aa220abcbb750a7a18e429c8a0919c9ecf5a9c8c290a105ca44e27a1cf431ecd301e60382ad163d5e46bc88bc2af9f5f3c7fb8261202d5f3e13b8265223d5cee79a840520f95c26b9d82af2e11450617282f922815f3614e82b515415f2e14e82b515295f263ba86a2908315fc2e1446590821192be3c27504f6400abe2c58706fe20c2be1c7730d455f0631d853d25e95efe309841aa303460411782231eb951de0d8836f28ed46068c082211f915ef6a44886ea14f431c85357bb86ee530abafd2d32ebd56eeaeb9717151256ec62b4b6787022d9abdccf5d080a4602bdbc03d07790d4e1a981aa990f321c2c18c6e919b23344065267a4ce41142219038af6b1ccc3e25645805e5912bd9c37710614b2e1f692caaf63110c9f957afa6c658c2bd6c11f062d5eae796901b07f2408abd4c03d03b95e9eaf687cca3fb48341f591fcaf4b00bc01a8f3aaf470af453e5795807a5e52353d20d080a) (ReplayFast.packedGroup 6 0x112c21e8e8331b73c84ac68efab1b3102478d58d78e2a103432556018c225802c6ac02b00c5634e9bf98d18c2e531411c812aaf7b12842468d00aa4f06dcbde4ccb9996549c6c7848b1b0d587e041961eb19f016cc675567aace1732898c1c10b99409e898827704c2409a8b8d32d04113d6e7ad840522e1633e31883de9eb73d8c1f58f5ab19b31ac61086df18d113361d884cd28b55f962f485e10ccd3e56bf297df19e21b7c6d34f919f2a0fa47c858cbb196286c51e86e11355632ebef8a190dbe2682ba7d74f052963261488293016e081abefc6dd2fbd631e6ee8cf70dbe376a848c0b3052541d683a90912c4a4212c62d6b32efa128ac20d6290c5a610402d8294b18708e49bf58c18c5e081abbec84d1035511e11b9446ab831874380541d9442287cbbe52738c26198290cd27309ca49fa697c33b28392f761e79321035211d25dcc42d08ed2ece1e7953280d306d425085c680cf486493f82e3229d0006034800100cd29ae5d98bb914d60a945ee4a99ab822a62657cd2f0cd1329e9fd8182963332bc58c4ca5994e497a547cca5151d2ece5d982bd054e295a5d9cbb30552297ac5fd493052962f627084f726115e2e07e80f928b606ac09f94b6ad171434b458508aeab0ce49a856ab8ae612fc98340ed807207749c580eca90b52146164d2f847618bc3304b038bd61982561cac32f160af41588c8295872c0c5614cdfaeaa29ecb558c66963f2c7c1588c9a988734bc66f8c2506c2310a66fc37506c6337a697cc4f1a5e339a581cb0305662a02bc5cc4f2f1635bac5dccf5184231241bc8c6a99eb62ec671837d19e962ee1ba83831aa95d5e2968a188a3b1c1429a851c92b7256c67482b5154d256e159975692b325644ad8026ab8b177cae2587594e630b415d8b96abe70744087811330e9200660e95f3186106360c7818d100161b6407880b0fea1ffcc368306b173169c3ae557982260c6207bc61109ce0334abc40f181ee001407858b79a12339c15e8aa8b1330884aed55d9809a1adc2ff822f0c4e0fe4aec577789fa5362b69c02d2da5383606e8e0cad271844c4c562b80625a4aaedc60b2bb5569631897769ec30e349a1419d8b6e06723cac5bb0f2936c6309962a9a3f3d84ad28dbd0a5636c25fecd1f064e0cbc68a4be997fa2fa268fcd1f0646354ac5ad369315f1134c57526fa4de113422b903aa4df49bc2279044b16713c4a6c58b188aa112c81d588bb13a622aad2cf610a7256927b0cda31b4e14cc6cf427384e63d8483f826b230562b65128a2d097e285ac4ed8ad313962be227843d20e562b6143827105063fd2c4ed89d1ff209b480c589d850a6272c55d0f909e6136c87f58a98c261a82c53c1a50ac162962c898a390ea206a834c44120d162862bc85851c350536040855b02995746308803d2ba1567688c8ff8a40f00f4ace4cc7853e0ae466347a390961e8a7b0c273240d08767b0821d045208448e654a58c0a5912139c27304da5292139cfff04e6449ac4fcb9d175e0c945cc589d84e60a1c89057d7a4d63e84205927aaeeb1014797442580e210928cac4df09de4c1a88cc44522b13f3e27b84e11f9d3d867bc8f6104263f5a10ed195043a446288dd11b2fae5dd25dbcbb717ae0a9c5fb54d9ac0e184401e94d8a33b18348ce589b865e0c9c61948c5ac0e2314b5958998c12180c8cd567f843a59fa1e1c2110785625e226984ab12b62547da8f5904263dbac4ad89522c608748885895842208a48dd589389ca5582c1fc6130cc956962978daca40b012cad24be997da2fa42998be497fb60fc29a853d17f93e169028f8907fa3e12902c3ff24096246c488fb507fa3eb2c48c40507fe4a821e1c04b005e0f0c0ee588fa78a5dce0189772a617623c26d84f12615623e98a84e5260135de36a8d76af075e0c13c907f04ee5e0ac46c56f1ba9622e82b91f304d64592c44c0df09a143ee27290faad2304d42b79690b10f1844bca58858e0e0c12c41cf3907da418ac40c3ad083161fe1d68414a977039428554a7a94e1d0a469d4bd11a652eac3ed5210b5d614e1bc9853307161ee23c86c6b0f322ec4099838b02f5ffcc0b58778a665bfcb52587585a217dc9b05873a08e03047d35871834a06a4042936090032004b63480783820ce49a7476d873a1c1c19082c30eda1fec403986fad8e61b60c9834ab0d703a40954a918e0e2a42a2ac1b528a9501636e85390afe543a976d40508aa4bb2a2ac08b0b0a5152c29c58f1199500eaf897509f3f500c81d80c11f3d2ab604584812099071602781c4900320043f94a91955a2a42beac36b06da2daabc6c599293122463dc8890aecb6154c29430f84860c3c11e57118902382aa9dc6df03660cacab895f12a755c3e17990f6ab8357046b782a5198d509e2c78ae895332a64561532bafaa4be254ccb03054e2a6255cc1b70b8d2ab655c82bd1559032606483089b071c14299970e9aff0f3ca894d7781ca1352653c3ed1f4d2ae66538d18954b2a94bc68aca954b2ae4195832515492ae655c87089997549c23d8ace8e671f143998716956f0dfc38383252ec92a465598a91156d329e1548ca699931b7c3708b06998706d424e971099570a944c94aad854a32aa548c2a715212a3e5568a8e994b329415e82a919412ab655682a7154d32be6578cc2996f06bcc364cb586fe)) (q (ReplayFast.packedGroup 6 0x2c5656b98f695cf000cc6c4ad78efa16dc58a8ae71b1a126456b4ae78b6e124424f8ae6962b16dc6db8deb09262c52c75d8eb1b6963de2da85b731ee36d42da85b731d563de23c85bb0b6e16d470385b917ba389ac75cb13092637a2c73c1a90a512c2e58584991bc163760a585649c2f10f477a4afd95fa126470b58c58c1a63eaaffc5b90b6a37846d68493161553c658886dd161d51fe6da8dd19bd2124471c4dcf8cc218b423a46b5810210e220ecdd10dba373a001c84d083a18041fe844d00061ad2a06c5bb0b6e63127aad8df02aa20d4424c8770b25108633d85fa883b639c4268601084210742278848883b639c210884d083a1394c7a885310ca637478c441d8c02107477c843d109363ac78c441d8c0257fc20e8f0f0c023c7cc7b85550be26404749803b28fe3c62251c03731be4e941dc4421909a18d4210843d094621225b8c4f11de12126300884928fe3bc2424c03d00763a64252d4c51d0d128e33d9908884318cc31a884d0b7616e42da84791eaa108442484a509461ac4350867b321a0284c858089281a2dc4a788b74b21b16dc2da87732ede37a2c85c60131d639ea424c601000763ac2dd85b71092212c9ba8819077200a4001803708463bc4bc28e7a8843213430098eb0c6a16ec2db85b50d4a1a8c336867b0d62128c424937508423bc2c84c6a1320f1dc435259038b7616dc0388679085163e62dd85b70b7216d471383cf1c0d589e3b99626b1e317a43504d779aee3af2c73c4070816396ac6ec70f0b7216d42a354dd8e1e39ea7aac5bb0b7231c462e94dd18d9190e01f98dc8c6b21349f985fd1eaa18d432198e72bff112c27b98eb2bfe0ed2c73c5fd1e3e1134c758f14abff20644258f190d6b16ec2da844d0d6a128a321d3f30bfa186c321844b1d4200f478a947f8b7216d4278870f31ce0eea321c5fd27e663ac30d947f1d3d18d67aa884d27e617f42dd85b50c6a190c227803731d60ee440c884b09461ad478c861b1d3d190e31a884d27e617f432184e531f663d40188857103a0ed42268e4b0c363982321c84d27e63d5431a95ff0bc217f4321861b1d3a566474c843d31d63a7ac62c82726e620cc40b842300060ee2321c84d27e63d5431a95ff0ace1784321844d087a63da321c5fd0b7616d4c758643318a4e5ac75c5b90b6a13c438783b531cf593c29f46438bfa16ec2da8643076a631640c884b3189190e2dd85b50c86631625186b51e31190e2f185e10bfa16ec2db884910964dd440c83b90006108c32155ff8bfa16ec2da8e670c363a0422686b50946212c40c83b509e239ea31acf550c6621349f981d30c3e631431a4643abfe641a31ad47f087a17f401e98fb0bc2639c35186b10c6a02840a7817b320e00f427e83bb10421ee4c8246358bfa00f4c7d85e30bc239e473a96cf0aaa007cc8084d51cca136417c83bb0c6a39ec40c870f0c85639ea3f843d0eb617f401e98fb0bc6639c73a8eef014257ac2cf85a709a9639e2fe803d31f6178c2f098e71cf239bc2aa82f53202587c7328e6b04d213f490358e7ab3233f4a4180a0a8ff1aeca3f58c5a7e6113c06298c4b1bf16ec2db98e69eab21349f985e30bc2640c309861731f2205c41098f126ea1f5cc6f8e611c961134c76803d1d2a395472c85552b3264047238f551c91637e40c884b0bfa16ec2da803131f6637c22698eab20f3a1cacc8e8ab20b13f417c80f0b1f317f4c828031278a63ec9ef98f8b20b3984725803d27bd63c640e887731e2398472e844d09ee1cd2c78d8f131e713c427b8f14b1e317f4c79844d31e163ce2fe803131f6637ec7998f931bd640e9f985fd1cbe640c78e844b09ee63c606398f0b20717f49f9803131f63c342f185b90b6a640cc808e9109fa0eec40e88670a823c5ac81c5bb0b6e16d42aa8ef5087a4f1440b881926ea212cc76842309463c8c03786b11cfe02842cf86a2b2031404a1455ff89b213c427b8f151e1257fc77858ff8a0257fa39ac5b70b6a1cd2c7cc44b31f163ee27298fab1fb512c1dd58f3b1e63c8c30d8ea2b1f3113c21e98f8b1f70eeca2598f4b1f31784c7b86131cfe3c7477a95991e1963de78f8e811df2566478758f58b6e16e436484c0b1e7184c30b8ea4b1e316ec2da84a52efa0ed2c74c3fd31b30fec78b53f387fe0fec72d4e958b6e16e427286c91d2a4fca39ac7350b213a56a2584c0909b6364c74884d1d2a16dc2dc803b089e112c226843d1d063c847938efb0cf6566478980cd09ce130c42b881d07761844ac88ea6b1df1504026886326e60f2226fc5b90b6a137c2a098e110a2218ac76c5bb0b6e19c4210484f80c61e8442758eb818e1292acdc5bb0b72566ac74cf1b31b2213474a85b90b6a13ccb288814b1cf01bc21158e5a8966382c71c1550b2563862db85b9019a130ac6cd8d91cc5636e02683c8909b21347538e6331b2636cc6fc0c7318963760bc9462b1b7113c225843d1d063c8477d958d807e5632c62c5bb0b6a5accbbe84a4a8ff16ec2da98c4909b398ca3f8f25045e2132a3fc043278e082c731884d808600c4c6c85bb0b6a031c426806300963ab4a3f8e83089e129442588191f463c9411a93c6a8ff00c406398d9109a018c0258ead0b7616d4c6d84a5109620649ef8fa31e4e3c9411a947eb1b7010c225843d31b5213602185bb0b6a1e6c42684a5089e) (q (ReplayFast.packedGroup 6 0x213256bc47914461dcc0018ad70da22bf42ca8b0a95af11e45118003038217343bc874b0b2a1be2511c3d90b7616e42da8e03022a14941ec800315ae2b9c36895890b6a16ec1ec8a2315ae19647058af50932372a573c5bb0b6e16d470385b9295e380a426c44d10992b5e51184790835288e2da83d90b7611ec6cd476988f21052267c5f10e01127e08a946688db050c0dc81828863628c2c9442da6e60f1a20ed5010e810f6620e8aef00061864218847917ba0f6421685b5093e363c23685552801127e20e8aef07b211e42188bdd0b6a0f4c6c7441d886211e45ee83d90b6a1074b5a849e883b10c4216841d000652bc3bb87710df110c62dc85b507b22b9c717877107b216e42da8431083a2b9c71787770df6000a218c3d9000616e42da84790c2a2bbc20d8dac87b310b43b98779083a000c2dc847907b210c426785950df21854577841b1b15133e23c9130886310b43b9877d000611e421885952a0a10ac417846c88631dcc3bc8a2287b310c4001841d0ee61de423c842d07b21be45778bdd0f021b643b18191226250042b385990aaa0f4c5b68d451b260dfc378442d883a11e4216831b099e2bcc58a44cf8b6a16dc21685b91c4e0c6c00194012aea04aa216c5b70b7216d423c84cf1c4e10b45ee8db4885b10b43b484cf0b6e06442da8dd10ee21dfc71e8ad71af51da600186d90ed21c6c203871895af22ec40995711a19133e58a847917ba2b5a216c41d08f2133c57c842c899f133c2db85b508f238ec3bb8bdd28fd2be618d84cf15e704540e0913102526404a00442d885a133e2db85b90b6a389c3bc8e2a885b10b400185b70b6a11e471d8bdd0e421c8c6da8ecb080e3b22216c5b708f21de43be8e3f17ba10b46dc441d899e1e043b98779083a000c36986d90ec616dc0c885b908f22bec7168d731c5644c42b38af30de20c6c19294571a4d2bce2db85b906be0dfc1b38b89268634fa378c74119d60e9a267c5b5083a16dc23c80030da216e47138af315f1107600186d10b7216d420e93290ac24d7c0cf81a50de22c345878525099e38545c5858b09b63c2a587cb0d00061b4420e8561034a16e42da85251bc12c3623c80030da21074585c561033e1732378c4790b9a000c37986d30b7216d42658e331bc22e2c6858d410b1e0e1475f8ed905860e4c69483a90629107600185670e9610742ca859d0de25ffc3b18199032216e42da8e331bc22e2c6858e31070a505446487c102b6023c644441d80061d2c57d8b0b083a1ddc37e441d8b7216d47178e331c2a1b442f185f11bc2586c34e8687083a1592585c0030e962bf63bc86fc95f7000c368940095f3639c23a4aef95de000a579c3cf31d52bbe30a98e895cf16d42dc8b0a95cb075c01c938694971b449af4a238dfa000a50fc14b06b127d62738f0e909b113c7404635abe21c62267c44b1e29127e6c78ad9093236ea236c44b089a3c7a216c4911bd910861d786190841107678c84db09d63c3c2aa8f1e87a7000c30c83d1889a10f477c400388f22bcc1e983d107b2000c3be85bb083a37fc6e2849915dd10762dd884d07a61de43b98003083a1df42168e130dba3842216c00307a61dcc3bc884d0b761264216443186362212216cafb0dba2be21ecc5952a4206842e6400388f20f445ee83d315e6000c2ca9752800711e431a83d107b20f4c3be87790cc2000a1ecc3d91b6d000e31a83d30efa2bcc3b984312b2a11e4426800307a21de42168ae71e4636a46d28d88886311e4426863500062bcc1e883d30ef21df4216956708de16541e783d90cc22b9c70b8d88885b340423783cf07b219846de43d187a616e41e887790efa38d46f28499161d0f4642683d10dba0f4c2dc877d0ee610b46f343d187a616ec2dc83d10efa381457884991b8d0f461e98af30c6a16e423c84310b2a1dccc1d96bd0b9a54143be819f034610acaca8cef08ea11b44fa8ae51bc617ec24f83d11b1511b62dc846d092612646d78a23293d11b62dc8b11161a292c343858f1e3d10c61e985b91ba61df457e442d8e1a1b74a7884991c6d0f4e2dc85b50862359469183cf07a6213468586e10dca5a843b78e3287a710c46b28af30b7216d423c84cf1a460eb41e783d31c2a142c2368473085a16d42dc8a1f2a45348e23c84151ac9133e6b28479082a0ec42188d6515e618d42dc85b508f20f3c1e983d1143e385426785fb085611cc0d181a9016a5072680c4f109ca13dc78485551e2910c62dd85b5109a18d45798d6508f2106c20a862d086237f468085bb0b6a372c57a87710932382a680ce0f0dca3402504c565034a1492218c5b50b7616e4701819129f21324283850b2d82348c2b3859b01d22e04707843131ba34f440282c31a0110c62dd85b50b36383c2dc8e032d822e04074856729f2348c264819126a6156421884370be228240098d0105a20d74c318d3c941316ec2da8a0b141216e470181190a4910c62da85bb1412282c2dc8e0308625ffc2fd4dbd89e23c5a6b2caf3109a16d46b295ff09924fcc6d18ad91b7a36ec24c8d8e9b7b16d43b887771b7e1b746de4db788ea06a42934d65a80257fa236c1a708da159258ac5b90b6e2c52579c5b915e616dcc7b877d1c521e046b982bd16112c563be8e291bbe12645844af3962a11e4c7b84150b760f3c2db87811aca1df470482bd15e5) (ReplayFast.packedGroup 6 0x1d0c48e55598f662c361d792ed13e51d0e3a18143142605044e181a70262560450a955913a223d40db872f2b7228142458b0d13e556e61d683af08ed56d64c382a9142d55663bf8743034e560450a814314260eb41d795b508e22814aac89f2ab6b1d0c0d39581075a0ebcac7c477096d560647a878113a20af43be8a16a9b702ec23b47438e86268299ec44513e51d0ea6d85f70bca56043808a1b2a16284c3a1837913a227cc3bf85770f66285c3bd868731964c623a1c5f70bca5604380950b0e8628543bc98cb26791d0e2fb85e52b021c0450d950b14260ebc2b692b931961d0c95b96a313e51d0e2b6872b0d0656443a1916111960bbc409886f0ef62742ac0c5f70bca17cc3b786ff0eba1dc4350556f85ea44f2ab3c33b290d555ebe3915eaaab2f34a84553f973a60445d7551b8372533a7fecffd2eb9544653d82b71891543e59b82b7148154161bf8d2296bf348c5af958ea4e349c48c282e725495406873916505f24afa84cd09905ea359284cd50121560b7c84c550185ba0bdc8a254f5888a4a62a78d87d0b6553be30c93b0a93f5df4253547f8f0212eaa2ac4672c4150d6235984286270cd4189541d836215bca26440f8a7a19042074b858ad616142be8b84a82b161c0d89406919b161cbcc837f11994fde5f797f2a17b184485e53f3983e29cc15b8b96a7cb18643688700a18b441485282e321894f0617782e72565301e603951097ab2e841588bd4a77b0dec52953b18bf619f41494acb855a0ac45ef4353959629b41558a8a86230c441a953878e921d3c2865335a2be09dc8284c7d951231f464a519daa124672988c5e12b714c060729392a33b4d4c148511385da13cc7094e17816a385a85ec03d217943f60d18292a17b55bc1dd508fa31e1c448c95025ae424c42803c1b92f1604a258fd51b163e5e24b8f4f51a9de13cc27890e89db354249a94ecb870a34c275fd33530b52ffe29c852b17fd38fe84584db210538de1338e369c77113c01b83b89c6f0a2c33996a9000e092a6b7c1e70e51331e13e93c09967331c65982a31add38a62aa850a9ab719f47144ac980de024a562cac5044608348e14ac5a2f608648894a9f958e14cc562412f825e2b2454f4cb99aba14cc6ad4ac985420a7c5644a9f953e0adc65c4e35ad86027a719c67b24c538be36582c69c5b641c3634e2b9742312c15b8a7c9c5359c412c807b0529385e21784729c271844ada4e118eaa20ba707c1b10ade0c22705c62f1bd938269e696b29c0b19f4b4a4cd5864e33526ffc1b50b8d37b60898f509bd74f940784de386be09d4b704dd1837e521a6dec36d05861e34aaa95069ae70304000421b8096086a3f3c3392b45086e10d80648fc313fc6b942bf8fc21f9c15f42fd80560bf26ddc467319d36deb0f94f70869369603e84690869366eb3c95b29b2717ac2f186608407081c10180530525362e2a5961e81a7034c3e34d8788ce0f7a6bdc851098935d622d83ca9ae71b442aa84d49adb0b8c17a82f9217935966b282e105e648a26b2d0e905b6432a6a0c1f3052934fe19e95629a7b04cc1b9815a899f17842674d29b0aa5d7a693d3f70df5348eac08b5f2faa2d6a686c6130d821a72680c4f72aad33be2aa957499d70a2c0364c2f8be21352600c61727d12e2e2f1869c96db18643504b158c36090a588c50d2d9e142a0efc60f03bd2c3e24a953e961b15ac20f8309185e154a585c49728a92bf620295cc95f7177c2f5870080a30db40284af984ae2bce03d983c95df631cbef97dc95cf424c388909694470e9467145f58bea179c3524891a00e09a4812466f889a19ba42ec6032339200e26d84f121091fee30987eb0d391fde22693b08fd717a42f086628f6f17b42f286628f6717cc2f2869c8f6317a42f086608f5f544cad297ac8f5b0cac1bc86df05fd1db60608092812f00cc0a980968e7f5c2c3ea46cf986e312c1928c768cdf2234227844b211d17762ee910309ce4c022eec4f321f90d2e04493d286931b0435142fd81825762109d4f52789066e24a8308832b4b5c27292ce831b033427481398d92131209bc13721961394861413789fa139c91c41098c22100cbca40efaf4e4cea028c32105861c1c39686df10ba1fac45888c12d3a0bf4ba887190e821cfc01c81c309de17fc08488032aba0d2c1a481950326066409b81390ce609b4b63876d0fee1fec3598623031a1904114821301de1ebc3d987b1276a219434885830a82177400686cf0a2201420c6c03926761f543db80ee82131b7c39682c306422174460873f0e821c1c45887190bfe1facb4e975109de0bf401c80e930da06341d383010e1a1fd418296c72a0e084c3148107033604243b686b30cde22445118ad70f5a0cf49de47ad838600e46b68d752802548425e8d7b0f5a15ec2ee87af01dd2b5e0e081269447288c3c083432869224627785870a7a03bc4488644944730043bf8bda831b0c84161818c90bb1fc43ff986e909b161c0d8950e87b3050c0de859903090f4e2b988a687a321b442e400394460f6400185bb0b6e16e41e98e0115ae2b9c3bc877d2e7a0f6400185bb0b6e3724ae183d107b210cc9d4867b10992b9e1ec80030b7616dc3aa8dc907a24ea44264ad788f244c451143d380062b5c30a847927e60f642dd83d30836361a1e9c0030c3217841ec83d3271e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c36c871d0b7a0ec444084d90afa57c487c895f113e16ac2d4817d02f61dd441c83a5088a41424afc3af0762139496e4957a79a0eea44fc31b075e0ec49f7856491030eb420c86330e2e257c440889f08860eb420c863312a661fc23c86bd0d56255c49688e292af255c4a9495f92a60eb41f283af1f864b0c026860d2b9a0aa44abc2b5125a25224a9c3ad083223a432e987f11fe254c5198957131e04ec158896e92af0a243c0933e92a716f425b8931131e0a6c4b7454d8e0a1532496c13b057a0acc46f48e9875a1064c3f892d12a61edc3bd883911d224d418e893291d30eb420c87b730fe23a469784b7126251624a9d87f075a1064496865912861dfc41c832b126524b63198479075a0ec449684b10cb224fc46d8943036a37fc6c1887f127a22d4aa09179126924b63db89410ef620e415e88da91d3044c19d9460838b18ac0e248d3a20a139c98148398276260228cc7c90a2614649c28550890b0eb41d784af08dd118e19a8529069e0eaa22cc459107224a21cfc93b142e18f450c42738b2e5a8209dc13b08c60e7c469877f125a121413989a9056a2532139c5f70602009416882730eea1dec4ba897100a2254c344c389268509ce2f280170f561a2449880230be623a47b0825d096e1a8404f827291d31a2424289310bca17cc34f8023002e0ebc25b809f316a0ad44ff4689890a24c42fb85e50046005c2cc85a30b4a1c043d9809f12ae257c50d89f3142e1a2404688e892bf255c3d983af12be28ec4ff86e50d1a4bc24afc95f137a27324afc3b12615255e3d983b112ea25bc4b089bd2615253e6b68d64925b1dfc180801d0bda24b410389050bca005c9b8877b0f6e446a496c33d090a1dfc4928931123612344868567125a1dd4494492d8f02248c1d881bf0ef60eac493835f06425fac2999401123d234e1cf813b11a6118a139c3af316a09cc4fe93a713fd234e2f280230be6005c3ba892d12ae257c0bf838904ba1eac469894e92bf179400b87ab129e0cd42fb85e51372265c1c1877b067a1bec4db89350dbe07548b3494f866a253a4abc5e50be61dfc34f85e5002e1eac2fb8025004617cca09817f07120974169935d0a52253a496c5e5002e0eb41d8890f121a5504a81877f123e4dc44828925125217942f983ad0762242434f81d50d1245cc8c485112321234e352935c873f04ec2318957073d14a619a9456873f12140d689310bee17942f985ed075a0ec4469895f12ea16ec055892d2a06253c1cf878112ce122ca5e887b12ca1e14083810d0a52258a4b2c3af076204d4099896531ba254a496c48511a624b415d877f12dd234e3bf88d2937f0ebc1d889bf31ba279a469c4850ace24c415a8089075e0ec45068a3b13a20e1c4e98a2d31ba1e044e48a330e5a505413388d293a706b409a815b273e21f4aad87811465274624089fe939f053c2d749578eea04ea474c3af20e60ec471f8a13083e2812242c4850e5f1e0447d4485890a1dfc47f448591be255c4748567090a235c0d8893111e61224184887d273e1cbca3b4957890a235c49888f30912237c1d883af31ba23e409a856703620c2443e939f11ca159c1c0968f0e5f023c4784485926223cc2dd85670bee009424288e7073e1dec48087070efe23fc354848912ae21ec3e2872f11d20e24bd049578b8214cc2a6472f875e0ec4397961711f11216242877b1201121647283ad0762550447b87050a66540c46d893111e60cb43bf88ff091218f4b3185c088c704ec231877f090a24c41d6878130d11536c0988f6890b23fc49888f311de12141d683af0762604c47b83c1122a4b3496092c90a9a157447c49158f0212e2231c13b08c61dd43bd8957122927363458a02937b1a1c344895c92af17dc2f283b10df6141a48ad50b0eea1dec2fb85e50df2008c2f98017075e0ec404f86a5161a4bb44fc8a03140225742b986dd263209fc83a48ed88864b62231c13b0046005c04e8462907328dc2b78a3088c70ebc23188390bca17ccc234839a5da1dfc4ff446388c61ac42f285f30d420ebc97687751405118e35885e50be60ebc398869f25da0ad44ae445988b215ec2c38a2a88b3248c2b68920827704ec4ea877d13ad04ee4768931139e273424083af076206d4b5485670276274cc6e89bd08b2118c4ee872d061221f49cf88991072276441d89150b3a274436e84430e7920ee0458d3c90731ddc4eb44638ee2275a22cc8ed1262273c4e684812d52159c0da84630276274c0118017075e0ec4184887d273e11644ee94830b3602744e8906b09b641b222cc3b1075e63744de85671a7a1162231c8ed139a04ec4e983af0762022c22cd617122904eeb54856711da06d449889cf139a120420f813b0d06118cb51845888c720ec4408308827724c44e789cd083e5aa42b388ed036a120405583af2d7a0c2443d887d107a21ac41c84630276255c68d8761137a02344ee887920e6245413e838d20955af60118017013d5aa647689cd0046005c04f8931139e0ebcb5089d30ad6107c83796a3811a255ab50c3af076215724ebc9d711da0ad44ab569d8b32542ab3cc65f310155ae1b9956aabff1bd4c1d4931875a0ebca6d429f92620adc14f88e29263236c1528930abe30ec497fd2ff09ca4c3aadcc3b10a6e14b4a008a20aa17050ca85498191da255c14d89808e87) (ReplayFast.packedGroup 6 0x485c371965d07d2503a163d4811362247c1af8567286e1b643ac8a29058e28842ca89f7143a1cac09a810b035e0c7420e845730a50b1ea1b85bd0eb20b1a3c6c34b06be159c2fb85e502fa05dc2d1859d0b4e50dc37d86d9130225e45148a21143a559c39589b10e8223043ff878d138a0e2441c831d2c9526062fb80252ace0b424bcc3ad076224b44a982ed12eb484c288921692a70eb41d8913b0a2244da496c3ad0762430c28890be869725244a9892d02fa0d2c4acd81313450d2e1af85f7004a008c00b83af07620d2c48682d105a657ccc6e89a512b214d429887090ef2269a4acc0e91336256409a946130fe269c23c941c92b30eb419d833908321c243db85330efa269a1a5c3af076225d448689590a2244ec81892331f261844a6c8445009a0d2a4bac3ad075e0ec429a83e9245644dc916902d24621844364946b2cb925c61128e12925b254c4a4892c92df0ebc1d881130252067c0e081b912bf15942d649538bee00942f2875911461bec4a982d1067604aa4a9c3af0762604c4d189590a2240c44a9923292b30eb41d7922b205a254e222899c92931364012801707622524b6598aa929313642fb85e52cd924ce142915e91bf00f430888de925b50dc4d048e9850a40fa46fc4412c0657e2451c50503b1227e30897a8910305041aa487985ce581a3fec5b90b6e131a397c6112ca91bae07f85088a9b267c498897888cb0bd41799104866354145af4195832a54e2163c3af07620b1c2d743038bee17943bc86fa858f63743bd8392852f0ddc3ba883884bf0cec16841d9804a005cb654195888606520e4c13b04b50716498933e80e30a5c03881c5027620e44c188ef05521dfc4f541c580e20a5c012801d0046005c4ac82b111dd065622b906c82171dec41c407180e202b62f280170f5501c603883ad2ebe4b2c2f285f32e6e1cbc056854d02160fb47bb81c526c61f34b00827930ae1b04350410b815a15341d697370c221cbc1d792c30216065411d9259039224ca085c0ad075a47041d792c32e6e1844397975f25960a5c2f285ed0cc256a4358985704f219c4221810b2c0106561d687272ebd02b639783ad2e6e5d7c96582970bca17b41d783b1015a08dca2386650e4a1ac4360985704f207641f692c3032a55820ecc3af07623f2c7e198931fa9070e33884430d2102b61d697370c221cbc038975f25960a5c1d781c307da08849619259039224cc4cb81d903ba07ccb5c87d312f21ff405641c985da0bbc16b82e721da4b5c917928d2cd20d3c1a281c923f1070e1d697370c221cbc1d78fc31f42087c0e182ed05de0b5c1738f4b1faa3e447d89669069e0d147c381c984c2344499d41c3875a5cdc10f86110e5e01c4baf92cb052e17b4499899703ba07cc3e989790ffa02b4ad4985708862672056c9330e1a196c19882a7135101c61d6975f003a17b41d8830103865cdc0568fbd00e2081c1048237126204ec7d0831d133e0f04a0089a280e30eb42fb8301004a0b440e19737015a3e441d78fc30c221cbcbaf92cb052e17942f6830300e20b8c0e48fd4838717dc180802505a20eb4baf85e5002e4dc443c8239060502b61d883ad07da4b3c2fb8301004a0b4491786cd075e4b0c018975f25962b8414b85e50bda0884056830303860b8c96b81c98e4a198437f95a90d621364c2b82792ac1070e30883ad075e4b0cbaf92cb052e0ec40ec81dd2d721f4c38687251112070a056c2210c220ec41d683ed259e17dc180802505a248bc06881c9075e4b0c018801d0bda081c1048237126204ec92c831d133e07640ee89a90f9a500435480ad08ca268a0e1c1950dd64b5a038c3b11f96034436683af1f860eb47de81c30be615347bb81dd009e1f3400693630fd201c40379631058e3e1c79b8289068a097a181c3ad11020fb4917925906064702440c3ad1f223e841818f7690f300742f68235040d076635886c125aa09e4338844303b11cbe018803d1ebd1c7619c82d08b831824ba4444985c64d9214bc4490416179400b8297027651649b8854da22e0834c1a4297b0fe0eb420c84490b820a5c15c88fe852f18cc23c84b10cb224042a688fb052e0cbcb318ab8852f04ec471829711bd1a1609d89848b83112415b82ad054204ec4a4444992a611242e0813b10721a14154878113191a162e0883908921cba2e0c95307ca0eb420c88e90b820af432f871d10f21a142fb85e5075a0ebc1d884431f864b74961804d2b9a136427286ff25d121e64a983e5075a106447482b3054e0af47e992d5009a00c4031879703b64d8c3e79631239608d48c887678c224cea38ec3ad083223a432e85e50be61a82224c953089217062e082b312b9170609d8985053a25722bec6ab0d5215ae4c2893113e111261d6841911d2197c2248953125a264c1548900889361fc23c84491172208cbf78ab90b8220e42b3856b075e0ec43ba855d146111264a983ad083218ccc3f84790afa1d9c3829813089228444518962889315f4c0987050ebe254c1d684190c6661fc23c83b10e3a1c7c36c94370a0e03a42b385c110f6553c43586871452166c2d38a1d123e04d443c844902ad1c7638398130e0a26c438e879910711c76c0987050656268a2bec3ad083218ccc3f847907621c5c36c871d2fde2ae42e088390ace15f4283877514351c761d684190c66)) (q (ReplayFast.packedGroup 6 0x360a9853109b217dc01283ad075e0ec4006851102a21414496909f05021844903837705ce0b441698839066e433a0a8c51109b201bc2fb8025075a00dc22283b7102e208440e93750fae222421385d10bb2054437191750502481c43c837724be0b4419a883882a34d941c286e6801b14c426c83ad07621184282800d25a245b417a80d385025362006c06f02a6054429881b10762145c0068385070e00dc22294d9076e462c40b936526ea5992006c06f0b720ec401b8445076e205c40e93751112109c21185d10bb2176c1e2845f0dce003478880d288c3054c2fb8025075e0ec449690a3050253641bb82e705a20b4c41c90d1066f637419b8a2e819f14c40d884d90ace0eb41d882fb00de00dc22283b7102e20749ba88511112109c9cc84230ba2176433a8677019e4a2c22e94070dce4aac50086f51405033e0d885b909b2159c2888513098a3b4406680cf02b21f143dd439f875e0ec451598dd0b36271c4fe8a3706e60d2e17d8445087d029ec09804f014e28d4510877b10720d2c21f88fb011627f2053c39f0a96604c23080a708e3281c153c8f712620a944c440a7809e152c1cf84610a9e029c153843f08e223cc04589f088e324c4471808b13090a9e1bb854c814f0a94053837711c9029e15380a7036204d42b383ad075e154ca26847908e223ca2a9c54b029e03a4b429436887f0eb41d890490a22413a153c55305f614c41cd81b1026a16dc14c82a70f8e1e149cf887b2d1a5a44707806f006610fc04987a3094d154e1d683b10a2a145c945454f941e24c4655890088c3053c41c87750b5d0f361bf81b1026a513418480e910fa50dc44c86d90f190e7e2a5814f3026013c2b385af016228d451089fd0216107c17d834b8bee17942f985ed06f6259a17dc3ad075e0ec49438511252502c609a83ad076206c405889f7140214c437a877b13be142c41c80e9133a0ddc3b4944c816306c409a847d05f620e412f877b0162289a17dc47d083e06c409a830910f621ac17d883d04990bee0d883b1144e1bd428580e9289a0ddc4ac425f827620e43bd8992849b154c2a787610a221182058c41f0742224c35780b1107e1e5443685150a9d07663c0883882b7107c98e404fb0260d2c4a485f7004a179402781d91422056c50c87530e020934168833b12dd0936496895305f21b8a0adc949009e28443868533142a056c3a998ca82b71df42f285f70dfe00941d886e305a20b4c4038345069e1edc1cf898f0a224c22027c5f70bca056c386804f286e1d6437d404f82b60d2c1d7850502fa013c48f8533124616843be891912521ecc49286df3089013e1a5850502b6252400e85ed049a0e8c09d879904120ea42fb802505a20eb41d783b104be1c4c8d39029242a484c90b9133009e18ac1f486790a220f3212fc5f7004a0b4490e86e3064226c2126c0e906be159c41c832b035e0e9c40788110fde1f043d688c70ea60b1c518415b86960d7c2b383af0762093418d815b01d205f412f883905f60cec493983910221f04a2988c71396637451742fb82fa097c41c80e906360d7c2b385f7003a17b438188a30682081c3f1893d123e1fe43df87ef11960bea3fcc3af0762514c46389c531ba28723f1c01d0bda081c4a987e32a0e232c49a47e3803a17b4103883906be159c3fc87c10ea61f8c4638905119708841068f6a918f06bc09a815891470d7c5138927136e254c0d795070ff21f040ae815904ee259212fc5f7003a17b41d1833d066a0cfc09d8943040e1c0c4db8a271326254c0f582211ed5056e126831b0bee1794a1b87590df6097ca40815b067e1f8e1af8839058e287451889b32a0e1fc4405886f2f3628ac2d1892082b70d2c12694370db21d642fb85e50df6097ca40872506360d7c00e85ed067e0d0441c82070fc61fcc514815b2a0d1fce2b3964b0f1a231c46587f51026541cbcd8a210b46247a3f1c5671372592c3c689b51196168c409979b121d056e2b383af0ff21fcc3f887c11132202c437878d146e168c5018929026a06bc0ad8445158a25123c6c72b0e810b1e1d783b131ba16741c9425fa86e17dc2f287590df6009412f424d869625242fb8025075e0ec43c682c705a663741268a270ede1de42d7424d8bee0094169834f068a0eb44bc8759114625d412687e3132e263481b82ed1fd1265e1d683af21d60bb492a47e3a3be0bb485a46798c225972126c3ad075e427c8b491231ff600ec03784450cf2099412687e3103e5cdc1db49758bca17cc1d8851112ea265c800912927e21a948c44997875e0ec41768fef21e2263485b49798bee0094169834f068a0ebc1d88979131e1444970908523162634904498f875a0ebc963906722ea47fc4c6c06f088a00d4308826b0cf2263c1de4979875a0ebc4bc898d0c1e0bbc92a903723be01bcb2e826b0cf2263eae58816931b0eb41d7916922463fec306965d102e4db413293f892f317942f983b10a2225d4177900122524fc4af0918892eb0ebc1d89261229a40f48f0806f088a09ac33c824d07d24e8cb5942c786960eb41d882c712f2254c28286e305de25d2371c3ad076248e42889230858f1e341a583af144e0b1c28286e30eb627dc9338ffd05de260691a844520651b8e1a5878d144e0b1c2829481136225241d683af076228a43bd8839063a487481492152426) (q (ReplayFast.packedGroup 6 0x111494e4157809e247c2d08a2102ae27da058c04f123e00342b3870d0ef620e40e28a290b42166c5108a1d016211c20e2c2c113460714a4089b0838b0dfc1d783b105860c744e2979b31ba20444068a1d0f82226439588c705ca1d02027c00d0ace0bec2d1859d145228844fb8a1d009e268c08583af06f20a9c503847d083e549c16b9158809f17dc2f28422801b17dc2f2804f302600340e2891f05f60d2c211834b05f60ec420980ff0a15104e51485050db2268c2ce8a1d03721decab3883913620de4209434b85f60d2c2a68a290ef620e41bc89a28a9b284451485f70bca0ec451386f90a7228843be8461944a1ecc4fb868726150d2e50882fb145217dc2f283b10696289c37c86dd073f136c955434b8ef620e44fb8a1106960e7cb4e8a1d083e281c4988485265d0d2e1d783b106950e7e17d83af0762585c2d442fb875e0ec42d387732ede284451089f7143a14e4513877b10720bec1538a07083e0d2e26d929285f717dc3b98a210a72289c3bd883903720094011801713460d844e28f6105a257cc19d812c838b0034c09804f019e07141a582fb1232169c50142fb801a013cc0980cf038a0e7c17d8923014e14cc49342fb809e0034c0980cf038a0d2c1cf873109b2153450082fb13390e7e1a589190ace06e42ce80ff13f250dc0c0872b0db205043a089c12a2a23021a5c9fd0a5627ca0ecca370a56286a0e2c04f3026003406783af07620d2c0e281d909b214ac29785a9146a28dcc6e877b073e271a0ecc1c5009e0034c0980cf069607642a6854f1436118450c454f809e604c00680cf069607640e285f70bca108c0e2804f001a604c067834b03b20bec4d580ff03721dec0c0883902820d9c4cc42fb8bee009417d82d101fe06e4ab342fb92a60bec17a85050dc515362fb85e50e1a14cc50a842381fe034a1cfc36710710716027800d3026033c1a581d90b4e07142978533142907161d7804f001a604c067834b03b25dbc2d38567073e56e429589e9146a28ac25f877b098a108c20f81c51415108e1d783b1246641ac22b84f309e24b7c878966f084513161d6824c873f0eb450c8a15142614c44f1877b0336093632c8418833720e40db8a170336125443d883d10d60e7c2628a05292e0932262c93115310e7e20f8a051262261c15488f483b3248c29989270ef620e448683751211033e3b980cf03b2286c29787791479076606783af098a14bc29a891d13c65a743be8a1313e61eccc5a81d909560e7a262c0cf098a280448c85178ef620e44f9877d0f66144cb4e8303133a0de49a245138dca2672262c0cf0bee17943bc8a190df20f1426d97df084511863bd883906f22682213c7b3076214b421389ea887f284c29689e6884f1a1c181930a873f0ec420f8a05141a12fc3438445210507661d783b103921a1cc56845720d507261d683af07620722067c5a30b421654067892083934b7c28892c4819f24a43958919069616e41d780a7124e14d438289170efa24943d98687316a62bc25588d7123602ac354841f292a3bdc42240a78ef620e41bc890c801b0034053852f009e033c1a589f3001a029c027843f06960e7c38685a10b2a109c07481c903b1033e1cf800d014e14d42978461019e267404588e488c30ddc0ec439f801a029c29a85330a5e053c0278a15073e152c23085af0696131414b80ce898b022c47d44618a6627f2213c5f70bca034e37d9436814f0034c09804f014e288429c8a1113ee28840d8814f0ace0ebc1d88157145216bcc6e80d31389055e47b859b143a04d42b383af1616022c24b815701d250dc3aa89a305e63ff2053c0a70ee628a2053c8f7014e28940a8c2a9057a04ec4c440a7884e27dc0458485140e0eb4556904909620fa44f2400db026013c1d7800d02a2289c0538a110b4216544fb8a29143a109c22f8a07083e412c04588f688bf24c4242898911ee0aa45124427870a268a053c14f014e042c1bb89a282a300340a8878110720ddc1bd894c88470ebc1d8844525c10f161d8880285f724b4179895282a30034c09804f05f610fc22281510b4216545008a0313f20f1436c8505133a1dec0e088392ace26b4209c31d0fe50f162ca85a10762142c074810b039327e409a8a030e56159c0d794a704fe25720a8c14f014e4cf417d40a7804a005c1d884d9039100360a79813009e009400b83b1001a029c0a882fb087e11144f981c989e6136c08290de82a3053c1d783b1039228643bd883906ca05444e141c9829e0ebc1d8852b146a1dec41c836502a2271a053c14f0ace0ebc1d88a11144e2884adc89e50ef620e40538365138a0546c6e85aa814f1dec41c83ad054e281c27980a7143a04d4a0e84790912104c32c8a24814f06c41d783b131ba2714099944d08fa27da006d8130ace0ebc1d880a7001a288450e81b131ba166c4e28a2901a71cb4aae8373100a1ffc07488c1286e1b643a0400d814e136402783ad07620e7c298800d087e033c06985111ff60bd417990670a0a3fa2069d00105ea0bcc84285051fdd033e01185f30762033c288900129b20dec134813b04b6407a067c0230be60eb47fd94d904d20dec0e4901a801b14c426c80cf02a600340a880d3066f0eb41d783b122d214448bb4151875e0ec40a8851122ee43c417a850525c105461d683af22d243ac17a8505258d) (ReplayFast.packedGroup 6 0x2c4069810bab022852069c3370bee17941d8852f315628d43b986f8816302a419b800d2a1617dc2f283b10dfe02c42978a35145e1dcc51e98cb2d5502c60a78a150e861dcc3be81792ab102a600683b10dd5008e2fb85e507620b645088a210ee61df451486f908c1003600681c93026034c3bb89ec801b604c0e480d31ace02c4006853113d602a4477400d8392604c06989ed146606740e480d3146612ec0e4981301a627b41a089e9134e02c40068023002e27f424882a7013a0f043bd825f1071034e0e4810b001a0934c0980b114660a7c51a852f142a008c00b80d301390a7eb3c819d833a24fa085c24d302602c4006852b0a660a7c50b8a392cf226a44a08023002e23fc4ff809d092e169c3bd810b147506763bd819c853f604c058853301520a7cb3c877b033a236a153c3ad0762495c2889268853f0724c0982a7016109360068023002e0274126817b02d205d43bf829f10710a9e47d853312010a7ea059881025606a432e974f053d09360e4981301620eb41538a15049a0cda153c1c9302602c41d6852b0a5e093451a41c98efa008c0068017013a07243bc9813016200342fb85e5076205ec2d187730df20c0cc5589e283930e743bc82a7302602c400685f70bca008c00b83ad075e0ec404e814f02f6168c3b986f90f6662ac50b8a1b0d0e072420f82c705f50e763bc9813016200340118017013a168cb4e8a2f0a5e284a181c5352ead0a9e00685f70bca0ec4153817b0b461dcc22f89f2816302c4153d821001902c6181800d016220e451082a70ef6034a153c77b05b102c600680870ace268c1818a2101620b6451380d3073a247a069c5f70bca05ec2d380d281630c0c006876f1442268c2b385f7004a0ebc1d88a2906f20a9c50383a11362520416998dd143a0f0448f85ad01620f3424189e4878305ec0ba956687430a9c50380b1063a27942419526860700341d88773304205ec2d18303315628421cec32b075e0ec45578131026a159450e439b89e2136c93b434b837250b40c043378a5614cc50c42d9942214e45134273942256e44f2425f863a26d2056c4031f510036056800c833b0ae441c404f868204aa006c04f001a05442f285f30d4a013c006874f02a1042ea448838819f0dfc08540a9857a0aa412f400d801a013c4fe85330a6228044ef98810cb2197c4ff8939057623c2006c04f0efa1dcc3d9815107361dcc027877d0f660544501800d058223c44ff857d04e627e439580a90b72159c06789f30b4624640d68135033a1462067c773009e033c3be87b302a2280c00682c111e227fc2be827313f21cac2dc850f0ace136429785b10696144ca408517135a0d7c38587cb0e8109ce05485b9075e0ec4c6e85952d3a27044f98919073a04cc396852f035a2804a409395135902a605580a90ad5054616c83ad0762072422290830a224192067c04f019e277c29a87791401033e0a8804f019e23d429688ee82a3013c067877d02a200342b383af0b4216543d982731ff90b6622b8443082509ce1d787b3315e62d42dc82c111de23fc25a890311f214d44988687026a1cac48088e32f4a52041d086ab11ce1c2c3e287c91136230440486bd053a5464ab585510c0a58120a8c8d711de168c29688f4819f013c067827302a214d429682d885f728142d1891a82a305444f08773090a109c4f74273819e013c2f983ad0116104c13985a105f6124c19b85110886417420090651a1a418a19bc3ad07620fa482f42fb93c224c42428983055227aa139c04f0116104c0a780cf04e60ec42d883c113c60f143aa84431c7d09ce2a5859504e65a7417d808b08260cdc1e0c52d140a24c424295b4866f022c0d685670781033e0278567075e0ec4067854b31ba1654139969d05f606b40458413066e0f064df89e313de0dcc396883b078a1f0436c844311921d1219bc08b035a02ac2dc83ad076214b41e089c31436417c738813310761454a5442fb922e14b448e40cf809e143c00685f70bca0ec417d80cf083a107c19b8423087e278c48b877302fa117e38098aa887f0eb41d7852d078224740be90eb05c22682211c4d902a214d416cc77905b1107649085a3087d0bee24083ad0116104c20f89e707820bec82e844308024194360906287370e6c1d0868488270eb41d783b120b6144483542fb85f628b21a5ca01147a0ebc3d98a39316a1a1c25581c9083e283a027d813009d0bee15482bd0276262a16cca190b46249a0a8c9e30b46245a027c04f14421df4512815111ed0b1e255846e809f013c50881578a7214dc51389e5021602c6c4086590cbe289415c893c809f17dc2f2804f06be02c40ab8a27058e0b6448f817d01a50b6651083af0762273cc6e89c513ee04cc58588f6858f28a41af85670b46165448f89f7143a1cac09a88f7035a022c20e86df1345055e02780b114520d7c2b381571442168c2ca891f13ee287422f8135140e107c98e88710f8655a447b4157801a013c058877b107206dc514835f05820ec44d182c7143a055c36c82d905ca142cab8817d1022247c3e0969082af2874514964b29020c744d840b186be159c1d783b10eb21d6c2d385a10b36142c48f8a21143a27dc07481b1026a62bca26404f809e055c514404f8162013c48f800d058227dc3988a270bee17941d789a30df60e1436f9341038b)))) (q (q (ReplayFast.packedGroup 6 0x7520adc57702b50cc61d18330890b0d7c84c4463837e118a241c4790cdd11ee22284a288e300f4b00446f88f6332a230c03d0ecd077e01a81de88bf183468044598c22217221fc3351ba1109e0018e888847000c72b441d80063c0a209c0031e010f4e0018eba87a3000c75943cd80063a6a1e2c0031ced0f060018f048763000c77643af80063bf21d6c0031e0d0e9e0018ee08743000c77f439d801a0a24011945a86db0cac65b43378b166282189c3612fa90beea7b93be802b008c17d801505360a643ba88ea85ff0a944aa42fb91ba008c15288d91a7e255215cc08f2031091e0118299053623aa00ac02305fe005412382fb039e17d415c91f2802b005417f831300460a644dd42b9839e072c17f82fb0046091c13c9120802b0ae40e881cf06aa050400a42b985f60ae417f42fb866e0bfc18981d1039e0df41c382fb1102244a19bc2ff00460c4c14c89da85ff0c4c0e881cf074225cc19b82ff06fe0d540a08906866f0cdc1d383410bf2179c4a586fb06da0e721d3d837066d0e7601181cd039e0e721b6c36d0046072c0e681cf05c64484145911087430c4c4aa439da37e0a2c8fa436d804607440e681cf23b20a2c8d4436780063b5217fc2ff12a90cde189893700450c4e69f88d900450c0e29c884085ff0d9c4a842fb92aa276c1b889ba804755b401142d987a2229a053c70b014d008e4a3802312fe0ac447042c7a822459215cc1cb039e0a7c153cff904ca448214fc26104ee406214bd2b922c20b8c91241d58af61e32011c1d1039a008c189897a80471dec14f8297004625f42fc81d10396073c4c881d512ee0b0c190921d2422475c89993e7243609b44a341d593220a7c14b802312fa07440e581cd06360cf44bb892f0586251c0ea87ed0432443214fc02312fa25dc1b6829e852f0a5c14fc77513290a5e3bd89910dbe25da011c1d1039e0d5c0e881cf00460e2c4a381cb039e00542fa935c84e729b4533853314d1097ea248bf2849b068c0d385a5071a06120f5c03b03d50876250849514f9083e01d80cd03d71ed41dd41d99b4234cc6d48d9f1b7a34720e4d0f93156234a0ced2cb08060fec1f48fba83370de45be415786e633b2064c1b10b0a125c04580c8825f04bc535415197ea2ca45eb97c517f504ee30683ba80e31c2c038410b880a47ea069c0312b59033e3838321304502c69329040815350f497840a780e20f441e94071897e146a012c1b7065661da011c389110100761bc832b10dd005e19797c4801b01c4c09800d0762007405380a90ef2248c00b85070a12055c36c80e9134e28dc1c2802308b228ac01287c111921e32012c13502b206b447d4023801a5a8200bc0a701521de450a801d004a005c01140a9814e02a4067852f01a6269c05889a081a702a4067852f014e042c05480cf0e0a029c00e800d0bee17941d8850701621b6437d892313da62043198775107206bc1bb832b0c6a0e9a067c0a7015200740128017146a02c450c810501a5029e054801d001a17dc2f283b10b7a14ac29980a7143227b449385070a1203a438486fb2d4228bc14b8135075a1da4a0e40a7815214c4295801d001a17dc01285e5002e0ebc1d880cf122e2474b3c85070a12055c9b889050db203a44868929014e054409d88391216516419f8d2f121e0b4418f81eb236a469c8d791b111be443a0a8c3af076206dcbfc8329101e592c3f7892105fe6374160891129020b0c48740cf815214ac0a880cf0ef620e41bb89ab02ae26820a8c151001a0ec40ce85070db2142407481c9026a066c4818b0b140507262b781b12fc506760a8819b036202a4298852b0b7a278c0ec84c5142e2c3c4f9419b82ae02a4295853113c659e449d877711ea0aec50b4157801a57fa0a8c151015214ac00683af0762141c2ae8a1282a302a4295800d02a25a8437a8a1282a31b6400685f70bca0ebc1d887010a1203a42ae81b1015214c44f38a31134a055c9d09151010e1a0c0a889f88153007400683af0762247c0548a110a0e142436c80e9134602c451081b103361bd45148587070a5f8c50e98dd138a59a44029481058626c20cdc01d123e02a450880b1144206c41d8800d0a12268c07489ed2d42287409a856f02ae51341c0896282af0eb43b440b18762003428385f70bca1de43b986fa8153007448f800d0bee17941d783b109b2055c510878110721de43b981af144e157451486f9143a0dfc2c686dd232a5f8a011c105001a0ec4991401d803a008c054800d0ef202c413996790bda2884a858a1d142215a40cd8207136224f42f2801713464dc418f819d067e20e410e8659057228920cec00d0762136c93a419b86764d42058c00d0ef202a4a85814f0bee00942f285f3033606743a180b102f2520458682d30eee0e3434f419d801a179400b83b10a5614b451589a713d212fcb3c893f26e2067419d8d2f28b204ec194935524e9067649f800d003a17b41d8820709d6461c8e382111f99066e00681b90762559c99180b1801a1de4054814f0bee009400e85e50bda005c50a8743135e14c44f19679040e24ec058838d13860b4c4d0937112c20b0c0ea8952816302a43bc8a150a62278c26280a913e60034a858a130ef228540ec856d0a62278cb3c893b0bca0ebc50b87b3033654d434391cf067e4fa48cb820f2501008e0548023066e) (q (ReplayFast.packedGroup 6 0x11cc998495984ea09dc82a904d129e2504203892892a31dfcbe4494f929e34fc4a847d98fb2191414d941e8c6b098413a8cbb23e23e0431a91e692a324b44a7ca71129e29c428a8951047a02844ac967b00ee5a0c2f4825712bb003cb16934292b356ec3588a7104160f94130827523e23e04302802f12b2223c8f34959814229c4baa95a2911f223caea495184ea09e413b905712a2255636195ba92a3106c538894f8cba575a4a5c611311d251e18595a2926b351414c8cbe925f10044944515928e24d428a892f048608ec317894b129e5b84b3d85e112a224d428a8947125e090c11d894f12a73d64b828940929f252c317827904ee415c7db967b0bc2253c4a8c77f0ef619824a7c94b1282253620192b0929718bc00a952b0cfa184c00c807f04b2146499b8358928f24bc121865d2ac6575a4a2c2f122cd250e3889058926b251428a912104ce459449a892f048608ec4a38f58926b251428a912104ca3fe449789430cba24d24a2c51504c209e48f98945128624bc11d8f81128f18bc4a3877f12931dec9394947ab76250436083ff197525164a18515125e197449a829e9287090c497493b84c234fc49d8941affa0ac414c8a94927f10147ac493d87fe3e0249dc4051f0124de201912a924b63c43304515925e24dc28a865b0485145649789370efe098c13a851504fa44bc49283a512761b0432e91272ffa0ffc7a9493b924a0e9449b877f2b26098c13a8515225a1c54895493997de027a49bc27b04c609d428a8ff5126b575c498d4130141145628a87770ee214543bf89310cfa54b413d8925074a09d4ac986bf200a1c4480486190d491456498867d2a5a09ec13a89252bae1dd43bd869f0a2a184c30c90050e224022498c92f2ac6378c03b82572cf617a44928015047624c449a809b0a3605049dd932d0ad524d6007803f290e0822498cde300ee09f413a83a50342068c46190a905d25fda497ca71125b1dfcb834925924a09d4131827d04f6447c8a9952d1fed24a6be39334924f16ac0d54925a28e098413c827723ba4944a96903492472ad456e8325157d0b261648255004d2486b988c1b183e0c9438440f381e6075a48fd4d3120d247615882b519d1246e6688a9b0a6a2c6201cc60f0072590248cc60b0c1e442a291c1190a45245e01a8ac89227219c29f491185f24372487c2f925652436141890b8502422a484d0c505f20b8491e4907b00e31a4630853318c905160a38145004d24161ff82210c55240e115988e92034d9c2f648ff9f620fb494648fd8c26565247dc70d2fbe14e42bf930e91f3044c0d548f7acea0d5a47ac115001923ce2d081248d0b253c342909c91e313ac2a04129822a04a2477c6112f6d23ae07286d52c25239e20282291c252396280964291c7384c27992b091c34afca8084fd1c25237e306947291bb5b240b081aa91b71414ac348d991b2138427b90fe91b343ec88348d391a65d0c63348d785f25dda469d7811b81232e2b084349193052c1ad835926a625a4c6e48c78d8a2c0c37c48c1978e2eec384832517791fbe3f78bf8916f169c286484f87e61174026884f094d229e24383de8f672e3c3d948a386fe549a44dc5311c3122563e793672ba9224e29c852f1a1521f668385331a0921e62f1866290e314cc384486d8c1a50e242ec7a10bc9211eb3d85e127d121162f586fe8ff308643fc4841805e55449e88808907f0a1422b9886907b136c41dc403217920e626d90bc901300bc025821100c9201601b83ba8fff08dcb1747f9880a57d445047f3ada64f442f247ef97fe300a3f6c25106b51f8e30b823503c91f7e12782928f97085caef47c98c5a0f8a3e3c62f0cc91f1601d8dea8f871bb42ec93dc8f7f14d470a45db836e14cc38285da8f7715fc2b48c928f6f2bfc2bf8b168f6b572410347b38ade2df42b68b768adf15bc2c38dee8f5b1eb42c0988c8f5b2ddc2b48b728f4717c42f186a08f2b184cb114785980a1b7c6014769801e57a23b3c53928851d168a182f921911d0e2c195268e835694a89473f807611041db45f98c2e17e2375c0b50172154a372c81d103222249b388b68dc7052cb1e83590d0e062cc6e46af85f242ea325c4a130ed15ee0dc948f01fe50b221cc59d08710bfe2bd864a848f091c01182a900460a7446e424780461abc12382ff048e2372357c77f11fa008c14d896c8d57146c093448780b2121a343c0830cfe096a342d16705ca44d233cc0b9004d19de0da94048ceb0d740d5828d28f119be1588a608c9704d4a1997972f351926ad28ec7319d18d61118605005e0fc602680c7283e0fc2315c279089a621a2fdc277018200bc39f98988bf308e40f245f78c2a140c36887250dfd17be281958a857f099415f806c8bcf17bc2f38666814701d405145f5a71e63722f9c0311b3655f22f6c64b0b9e19222f2c02d00c90b6616c80708bb70caca019570801b003480345d1801a4ec22d8c00d29dd16b6006950c8b570034a6a45a1801a5e2a2cdc00d29d115f600698708ad70034a5b4553801a548a2a8c00d0fbd153e00688468a9b003444a4117801a045a28dc00d26c104660068118804f00340134519801a17ea28bc4ab17b91456be697868a27144c130901c8a27449c1328ffe897f12fc9ac4511a6a613168488db6897f09dc13c9096894718249e941d586fe) (ReplayFast.packedGroup 6 0x1afc44146e584ea457cb7082a70cfa184c35f869f125e1b943b78749046e2c7c8b38713228d0a7e13a82a71ff23d640609163045e1fcc14f91568fe7180c015804d00c65c043cb911926e635d49a9429f853e456c30180c1045e567c88c988e853f180c060822f089e623a13ac27904ea0a7c3f9894d1f6d1fce427827904ea098414f91f304ee415c12b82890fe654248de820d118e3edc4709841101123862088809a52258c43ed879f1011231e95191bd041a18447db804b018e5c0421e919d25351fce146862f1f6e554c4a587f31252384c26c80a1125a23843908615118e1dc4330492980ee24a449690e711c20bb43908615288e49423f9c61108224ac4948804d014224b43f990e692970a34aa98fb72546031c4a5843d0896028494d92b7125a19fc67e9419269a5a6c470859d06b21c8430a9696909f09d414f827925765b9414f827904ea213c8de825725760a247db89158fb20ad4b3f48e3922a337a427c27904ea0a7c95d96e504f209d414f827720ae09848f98257051a4aec11180a12bd624b487388e1109e238a470c8e121cd24b603b88c302da015c2a8492981361e3c00990e72a02213e17682e124a25a24913451599be1e04998429f8a2a1afc14f466f8cde1e1615582ad157d18d630c9906853f0a7c36185148b8b13f44bc43c39a920ac4569429f853e24a412b85150d6219f413a87710eee1df42e295090d4a17f430c9895047a624431a8fb523764a8495e80c7078629943c24635ad06624401f80290142053c7a883bb104220643dc93670c8a18a48df99052159171628a82570efe1dc414f89291c0a1ac433e82750d4a17f42f186190b8a624431a8fb525424af401780c7109e56842a5814b06b2254c22592b52b324aa427286c90776577c40b80091af5213e7da802f25424a64496843d109e4a3a31ad8910b8a1df4358897b2a66105c2378fad0c6a4a224bdce05051a24b4ad0814b083662fc4ba80a092f30be4709497583724daa4b0d25305f243324a9d5eb2c26090c49ecbd514c524b6763841b319d24a628a86bf0a2a1dc413a827720aa088c14f85150d6219f479884050d4a186449490588cdf19bc5e9492992522406b15870f12022062488c9112549171611182211f69145614f867d04ea095c28a85c52a1212d4c54823d31225c222e2c5c5053e381412b89512e0607cc35180a12bd63d843d182d0911f146ca8d45c5853e19f4c54827504ee415412b888f2a1214542e2904d09721e04496488f8a2a0a7c33e827704ea223c82a8613126f18bc34f876f0cc1223e28a888f1a7e24b2497c7750d3d24b64978cde911f09dc13a9709080a3cc228ac29f0cfa62a428a46e58eea22aa28ac515053e38144a886a32e061e8c05095eb1ec2090cb09823c8c4f4e0c1d54515853e19f4c54827504ee415411183e5053e19f435186a10e62186482c8f311252117638784f10dca58aa1f3c0c71e610a7e130827504ae53dc14f95bf23d214544478291319e1dfc8f386272db61b0465d83e708ba2b441588d468c4f1ac401e95bf23d2088c31383eb12aa10f436191ea911f09d4130851504ae53dc25a8cbb26621e0449e8cde8b8b4cc41fe878119bd14561308275053e095ca7b95bf23d20f942e285150d82223c65d451584ae53dc28a8cbb07ca098413a829f04ae53dcadf91e9111f184421e8f810442031cc4745c587ca09d414f825704c247c411182912d86028404f814f007e42cc8f791130b8a477231ac03d0c0a223a2e2c60509e6083c2e291ed11d6476228ac6a30ee612da12bc5150efe24dc13e82570c6a24b47b296fb128124de31a892d12a5095e28a86bf04ad145628a97c9126d145649682570c6a1454b70897504c609f44b0912e92eb18d4b70892d04ae14548b2826722422586b3d85e90bc21c9c3304937925a5dec31a897504c62584a9689371ea525d6496977b0c6a5c147ac49618c6a095c4aec6132c460a9a251c04b094524b612b895d129e1974496495d84ae25844a7ca710cba56ea12bc635129e5b8428a897504c609f489782570c6a253cb70897504c609f44ae912e92eb18d44a796e10a2a4594133912112ea095e3bf825692ef08248b881410291095eb3d85f10bd201dc12b9707047a0ccc104800f00364decb09868892eb18d44a796e122ca099c890895d8a2a29c411e967b0bd201dc12b80a112ba5a0a4b9c26304fa44ba4b7c5df0bd238b24b3d15908ba455a4b2c3871aa9255630194f2854f0a9c131827b1fe9253e4a7895512a225024aac63512aa54b449f8263225a10147a9493f927e458a4aac63512aa259413d84051e51259631a893e92c7456c2058f5892ab458c13d9004880f101caab47d9809618a411780310c061f624a7c95112aa106a49dcac105322a5a31ac635129e09dc13c826104ea145449d91f320ae59ec2f485e10e4e19847db894d12b31dfc4a0493b92a218d435f95ba8c6b256431a894f04f209d449d92bb12c61e043bf84ba92c75b944a0493b84c209d4a96895123e224ec538430d861a0b424acc27504ee253c82a892f12b225024b0cd3f2e0d18d631a89599a7e24b231ac959129e09e413a86352a5a4a8c95d86c72ef6102c7db4635929e098413a8515197647c41fe8bb5047a1f9c31a4959929e09dc13c8275053e415c82686872a5601ec4ac87810efe))) (q (ReplayFast.packedGroup 6 0x936126827d1eb20ffc8ad409b8c5e095c14f80cd058e01dc157970919be07cc11b83ab2826067c3bd809b0cc2004c2f085e32f3e5a5209cc0cd04ea04e41f8c2af11c25c22126cf65230610248c84139827209f44b1916282733d948c1840b23350336157829f04ea095c06695092e5a0fc44a881390966027c05086c105220a54007803f047a3814337824d1eb657241ef43f187e21afc1f880cd0bfa095a1f8c0cd055e09d411e84a907e21dfc33743f1855e5c220dec1a703460612066c1bd0d8603320dec29f019a0abc12b96c302731a8c25d84b5013e02840de85a529ee02ec01f942b299e3812066c0cd0d7e0334157827504ae2024a7b8cbb2efe1452066c2af053e09d412b841f0d625b0c25485f51eb2456c8b18031018e180c11783f122ae633c22d94b31d8e53dc42782512b42112cc84809f0a96458430c803f2b32459c84e915d09fa04ec066944b027117d613a82af0952107c2dfc7710efe33d2254d7b907fa0ffc7b144a7894e25945b044a786fa0dec5b7441f855e09d435187750ee6337cb5a97b8855f095c1578295034606a414f96c32e82027a155c27505550abe14f8257055e5b0c13a879d083e18bc32e8659094e12c4208809f001e1dfc103951304e60aae8c8827d22bd09ce13982b1055a2f6c5ef853317b109ce1a9827305562a7a253c2af0f3a095c163828d083e19743178653053e5b0c35883e504ea17d433f8f5922ca456c0638031089a4f7c40c884b094e12a422d843b12ce51745e6915f023e16fc8b086e582ea05a40d5467f8bea0abc12b879d0ee21dfc20f865d0c5e0a7cb61827504fa3d948c180c7013e003c37282ab04562b348a983712c2a4d0c55d45f581420a7a21dc67f087617d42ad8902854f0a9c15582ad0e7d240e33f94190bea25a41ac42c784ea25cc163441f853e095cb61809f007e24fc050814f07ca09d420f827d07b1107e7ac9163045e107a1ecd69307b23d923cec2af0d7e106420d829f04ae0abcb61809f007e0284256849f28b91a2e1be93bc855f0a7c12b82af2e5a0f9413a879d0142027c0a7803f127e240c7ac9111042e1a2a481c29f04ae0abcb96879d013e00fc8ce80a12a120f9413a828904fa3d9488e917d052a069c0d181851206460c2e484b69207085c21e80c7080f00c4025840690bb0e045e1479d855e095c35187752e0608f42fec613084b1a8433e829087b3466c117885c855f10941f2829f04ea095c050814f125e253449f890308220abc15882b5055a0f64b4180290d1609f47b2919122e613cc0f595b30bfa18343ce919f27121c84078943f05d208dc8a9468b9eb245948af860903d50abe2128257053e25344818411125e24fc050814f07ca09d4157894b2d0600a4345827d1eca46448b984f3009a01843ce87a127122084078962b2da60ba48cf85fd22a61c844a9c237287d1a2e8b2868b08861a34229915916425a6c8b0494d807e38d2481c92f2d260a7c050814f07ca09d449f8903055a107c13e8f6510bb07ac8c8441fad260f947ac915f03d713ccb6981eb1042002442e43d9853e028413a825729ee12dc3c083d91ad2357c9d48d7d083e45641319124920724bc49f9693053e02840a7842507ca09d44a596830052253413e8f65233608bc8c884f312062bf24a6cf5922ca458caec86b722ae2bacacf844322b1252e49f829f014209d412b94f7096e1e041ec892d27520264b8d8ac309e65dc249fc275215209f484e492f853e02842128257002a254435187a32e065b0c0fb809f007e24bc14685d10b62184c3d186a32bd6028420c87732b3e12dcbb783cf09ae22dc49bc1c9158524bea7b8293096e069c0d185a5030924b657582b31581240e00481ea8fff01dc496878e884b0a7c050842504ea095c481826304fa460c8978f6500ee0a34b4180c7125a003c854841b055e10f4225917d232e19fca0c8cfd269a5b3c2ce918906b2139c3ff941315850abe57582b3055e2b0453182372825240e14f80a1084a09d48ad9165089a09d47ac8257053e10948b2826722420a3403b915b018e0f943048903228e106c11b8697115606eca67877b0fd60972494d77310291cfe522838715991096212867d2f7e1a82212c29f04ae5b0c65d809f04ae0a7c14981a3034e53dcadf827507ca00fc2128263224a3d4c21e80c701421a8c57593a70e7e0612212d5bf1eb244848ac909d018e10f4212916101421a8c57593a70e7f16945744425a2b210f427c873f102e20749ba8867084a259ca2e850f22be16fc4784635a9ee12da2fac0770cfe50642fa843a854f5b741bd837d16590a7e13a96e1053e1afc153440780c65c043cb85cf2bd90a9e13a96e112ba0a7e14f827b04ea401479482a7081a555a153c275053e09ec80296e1054e101c794892f045e19f449486b10c6a40244809556925f08bc13d867d07ca400c49786b10c6a2404804492f8d462db4398845d201124a6a3f8cde91c334fc66f440784ea0a7c13d90051ffe101c13a829f04f640147ff86bb1e52031c20d8adb0ee21dfc463cadf06fa2afa427d49f1f451b96537837d14bd0a7e13a96e1053e184c153867d0d7e1a8214fc275053e095c7fc911122c60a24b898f58853f09d415396e1053e0f9437288091eb21b0413a915b0812555a404c6130cfa24da372c275127e0a7e372829e8fe7) (q (ReplayFast.packedGroup 6 0x1a2c39f82b9074a29141c08aa6855b1dd415648d5849a337a3cec27b04fa101c04d8239046617d4849879d0d4f101479d45f5813608cc30d85f5052219f4c8345f58136186c1198424880f026c9f495912cb2178430b85152cf6101c8f285f50d4e24b446a8aa10e224afc13391f491ab101c49846a784c609f4907920c8beb1ddc3bd95ba85330a64131827d0d4d101e04d93e90bc21454b3d86172b2208cc46a892d0bea0a643c2840691ab098c13e86a711a9258e48e83ff2da12576201908a929b4a4413f9048929357144a442c788060b1a2fec5fd129a4af438992ae929b1c4438a92b2927b415413291f08533101c49e84050531042e4a6810b1f0525361f583ed1f11252e49e827f080a415249ec405257524beb92975f1fb60fd47e042ad87560ab487e434badb2422215cd7752085093604d824d27d6078c9bf861b12790a6613391f0849b24bc14c82b90136093430b94c50695093615c824d048124be15c824d01365b149f445fda4a6493c387924a85730a6412683e5013608e4497893d0c361eac00885fd2a560ae22fec5fd052924be04d823900825644b41892e928708e420d42999a7e0a6249fd6cd04b60d642f882d08573245418882a7057209943c291f0927b09341f2893b8f3a24742d282b904fe1e1495d492f849a0f9446a85f5080e1e14496d1f104ce4aea20fc41f125a0a6c669838716a124b6527838716412356131827d234a48343c28f8a8533093404d82990c2e08e44a787d9852a068c0d494be880f3edc1338f808533082c12683e50532101c050843b0fb24d5a203c299013609341f282892a1223549ab93530f3a1694157891d080e231c15c491d9f6e09fc7984903a6a662d246ac04111a90a6604d824d07ca186cac887ab002200a4481952b122a0a9c188843b05320a6c5a782b98f0a415214cc04b00c61e5c9b1891d05320a2c15c8a44923b290cb39808f20a92456131827b2016408c3c28f2c92070934148809b11c7186c33e990890bb1b0c350473f85621cfa3ecc687055e1e7613e827b1e76424c8098785922a0a743ec467f925a0ac415a8d5e8beb468413391bc8b4b403413f91bc858f0b1c8f74311a342099480642a79f020994798424d8136093418882a70b4a026c2fa935703c2078c00880430bc209740a094aa8beb026ca4d8311854e169404d823328261e749ab85f50d0e10ec976834b298a05940b885df0bc24cb410482592fce0c441ac45f58b4a026c11982a70696026c2d2879d26ae07cc11983f1054e504c0f385f50d8e1ddc2568aa50cfe238a2fac3f10bea1ca433f468b802a026c30d85fd0f4617422fec1a7034658fc0c042ab8efe29c2153c5fd0b4a0a9c3bf82ab16550ab630d95648557026ca4d82ab0eea3022155c85d0136078c5e1861d0ef6301c36f905904fe4afa153c5fd1156169434593570d8e1dc425682a726a60ab482a90571e6208bc155893c855b09fc1568fb725764a6c117844514c51a2e04d85fd29350ab615882ad01122c9a2fec09b0466558c2d2879d26ae1e14343809b04660fc4add843b0ee21a2c2fe82ab2dd11e1604d82332ac616943ce935703e6026c11983f10f0a17d43638777095a2a94471d3530bfa231e13f80c11f6d17d61f8809b0bea09fc7db80c1154a213e6b7804e8beb22f42fa884e8f0b1e143bb867f117b079c095467f84f609f433f909705d61c223c2c78503ce19fc427c729163d212e16988bc8f3b026c119963f02551e161d2804f154a1cfe15a8b6712391a2e34582b1053632f41c38b4c8d171a2c39f467f84fa09ec57345fd84160f9482a90571e62412c2ff86b70b8220649b398d720a10fc61f8827d04f641122fac94320a90a7e14f826304f6405a2d2c09b27d6026c02082330a2a4fa42ef85e10bc659ec04f95eb003201d41ad94d10411145604d84a9808238d2253cf4709e63ec221dc93b05620a6c658441f856a0a74521838715450fc681a827f24a10b1e1329050855f5bbc155c27f2de10a7e81a826523b909d6a2e841884af568c20c424d846a4dfa09cc51b035503360d5811722e1026e13a80cd04fa026c7ac40cd819a09d47b2809b819a093412b81392a12026c06682c7055e09d414488e30efe1e14337823d30820a7c13e91111eb2455cb1887db103e17049a99158853f0abc04d825702725424471877f0cde033411e98410f0a09d4144911d1eca00c4b4091728273033413a8139083e04e4066827504fa0aaa09cc13907e21b1404d413987e2033412b829f058e0a343ff893f04ea04e48b28609055e1dfc3b8877d0f0a19bc050814f07b21a342298dbf1aaa3d64121831b03d620c21eccacf0562351209cc3f10efe09f4066827504ae0a7c163828d055e1ffc49f83f107b219bc11b813922a50f6613e877f0ee2129c0a783d8883f09347ac42ab9eca093620182aa82730e941748ce28137107c14f80cd058e01dc157827504ae026ca8484a90d8e1dfc09c866f30821dc4a6f864f049a10ec7ac8967018e2b42254c2572a12033415782750a2a169413e84a91eb1169606682751eca12a620482aa883f033413a915b04fa460a04dc0cd055e09d412b809b0d8e1ddc3bf877102721e141268f5922b6031c56e8abf14c207cc11b8ab5064a451a126c27d1eca460c06388c68273033413a824c8137033413a81390136) (ReplayFast.packedGroup 6 0x352c6a788611aa515ee56c8adf0e862afa2b6c6fd00520e6402285a502fe347c7ca976907b115a62b686c30efa15a22b6c6a50c325cac0224569aa661bf40ce8d1f1f2a11bc97c451381321dfc04c8771005208f4146809907320e440dc835126d612e620c841b095a517213dc7b70ad215b458342678216099c497409984f60264313829304fb06a40d1812c84f7026425c89150ef600a41c487750af6144ca0c81bb04f62354120828d04f915ee30e93112cd61eaa13ec12b00525314a98817d0bc65264976857b014a508c13e90750f3a09fc98546ab8d561e1413f88c726351e1684a87851e79245646a824111aa04ac04c84b9051a00a402188e3837e17d4470c775072d235619e84b8918f47543c28fde90974a0c812479d95c60ad46ec44b984f60264014879d1096231c1c694190a2652d425c48c7909600a41c88241049e212c3ce8289004607d42b5812a90971e740dc80990512008c1198295035202dc2d0812690070104b41479d813209ec4018241013209ec4018029071e0d3caa3839912b607cc42580430ede2c7c157874d0f39212e0f9809904f6200caa3895b0f5618743948b1f10960abe190832b055d200e1198295034606a44018043024d200e1198341052a02dc0d481a3163e00a41c7824f2a8e256c14480230f5616b430e81270aa6036c561930b0dc209fc401908c8f3b4a143ce82e5243609fc81445138a264fa2447c0df2845212e942884b04fe5bd2425d03f0e1e410a3edcff108863faa3cecfe504fe4352355d1d504fe405233fc35102ce0e52313c2330521026604c82428beb0a24011824f06a204e204cc33d0131177637e827d097d0ace9d382b28b7f440c13c90a489734bb433f42b3892e2bda04cc243068209ec04c937d2a8a0accbac8cde85672c7c11e827b01324d7414681f50486082c01483e5049a0acc0a784b926fa5a4c268c1eb26b50aceaa2802907324d6c387874d097d0266159823d03ea07dc13d80290142059c04c8cdf0b7e0a349b594930b490266014817f02f2059cb618289004651b435588bf002619fc04c856304f25a2c56184d10bb90aceb8e8028854f5e4415982a68b7f0f94a7b98cf23f916967ad8279125d145619e82428a271784b4a44b9aa923f8413f90a885731de415c441f83165842203c28900460a34127888e87e33d6cbaf82770623620c20683f51e650b1e6ad8290857353dc99884b90a250abe55982b51a310ab6171902e854f0ad4563429fa74e2aaa14cd5c3204e09f613e8299160a0ad4711429985320ad47128d0885333324554427dafbe09f459182b51c8909f637097df1a260ad4558427b80521d44351424d8512008c09081230b4206ac1a8838e81370d4403f96708053026c126802904f609f414c8617278e4eac008804326ae096cbf2872702550a66126827d005209ec14f877f176a0c4414f827d04f6026c014824d054e1dfc14c8bb4854f59ec2f093aa84fb026c014937f04fa09ec014824d053e1dfc28a891d129619ba14fc27d04f6026c014829f27d60b1a13ec2a70efe09f4014824d0cdd0a9e13e829f80520934b84427d84f6026c01493eb054d09ee04d80292935098e11789548053093404d84070052098c9ab829f0c2e08d411c87ab298a003c008801304b617a413d891d04fa0fb44b1894d2c520f8423597ad285e24fa13ec2630052101c9ab868704f60abc12682b884f7101c131809b053e185c11c83f1298a093413e827b074a3cec7f882e912ba0ab214fc29f04c6101c188c2a7058f252c48e42a784fa09ec79d840521250a7e014840704c64d5c343809b049a0a7c11982a7055e0ae615c877f12690ae6014824d1a7e5dea153c029049a16fc126977b28261dd420f429f84c6101c49d42638052101c04d861b0f560044a958263054e0b1c15c8029049a2564126977b0eea2522131c4070052026c30d87ab002254ac15c8239053e58fc126826304f60e947968fe305d20ab42019020857300a404d861b0f560044a958407049a0ae4153893d080a256404d82b9080e00a430d87ab002254ac49e82a7080a1e1418882330026003c126977b0eea0eac34f95c5033e06841ad85f110950ae6014809b0c361eac008952b2c7e101c126826304f63cb48118fe3080a2454119829f074a0ba4156cd3f19c500a6203809b0416093414482b9055a17d430b82350f56531448e95090b4a003c0149629009625341f696310fb61e7c9ed8063118e3f9a2fac2ad080e189c1f885f50eee1dfca7d82b9049a24744a58aa50562338c353cd150642354a313c5f5055a1df4363809b049a08cca8484b28beb0ab420382b9049a24744a588e0855b0ab404d82350bea238a156c09b0bea58fc345809b0c360ab433e86c31c590ab62fa809b0c361eac12081f7001e0ae412682ad1a520f7cb1194f6855b026c2fa82ad11a90ae6203809b049a09f413d879d05720fc41d286a70c2e08d43d594c51e765424313800f1fe258a4174906507da338a353c27d080e09ec15c824d212624b43bf87710d4e33d2496c27b04fa101c15c9093080e0ae413e827b049a3cec20288e085730ae404d82350f3a238eb1f873f8d5a0a5215cc09b0f3a09ec1318407049a090415c88e329ee633cbd542b985721dfc126877119e91a2e356829285731e7404d824103ee09ec20382ad11aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99498a9191247600e406595fa84cb09e489e919304ca4632133c65527d1099606586cb09f6222c717425788064d6a085c43d20dd026e30c93110d3d026604c87710135026604d877704ae026c08586c7013200a43bf8a7104ee250413f824107320e440a0826511ee099c7068dbb319e11ac0d5817702e64bb421d426582160264014834f108e0994188427f8132026c085877f15421df439f8277128214f412b86c700520a6c133830d021609fc1a5430d87320e440a093e902e6177c24383df08d657ac18681aa8537095c04d810b0efe026413b877d0d0e211c550873f128214f40ca843a84ef026c3bf8029053609dc9a8839884ef026404d877f14e20a6c120827704ae00a41cc81b907221c4447b8e0d27750a6e13b810b061e10fc1f2809901361dfc3be873f154229c412b86c708f200a41af831b04660e4447b93ed0d561c3ca61829b154e1b7c566430f81361dfc050802904ae010404f82772bd605cc5f7830d02f204aa186c39127d223dc2f1830c84ef026c08586c704ae200c04c86870efe10ec256802907324bb40be827685370a6c65e86df194109de1f8849f04ee17a4c01427787e2096c00884190f56177c1f1425781361ddc12b809b021602643bf877d14e21cfc55089410a7a0c3c13b935a861f026404d810b0efe29c411e824304ae250401491fd128e5b5213bc029047a026c08580a102e6189c0b386c7013259ecb4185e90b4a50d4104830f0355095e04d87770136042c04c80290efe29c411e824304ae0e641c8814104ee4d7447b93ff2bd6584a13bc0290136042c3bf809914e20e6410586c7087612b41f28687082e4df40a780292d263ff4976827904ee05f42688ff084af118c04d810b0d8e12b49ae809900521dfc538823d014205cc313816727ee0c3c12b44638132026c085877f14e22a8436384ad0052105caa28463097d105e11e967b014219fc2f48173265a1ed48b8410b8132042c538877f01350a6624383e28217026c3bf810a84cb568c31f94928217026414c861b0f560044a95810b0136105c4a0843b0efa1b0c39f8f85091e0994b9d441781360d76361841a853302641ae89410486042c19c829886bb0264121823d0fce1062085c09b0ee2564411e8243013254b404d802907320e440b981670c4e105c4a0810b128e0d7220bd591047a090c20b84ad2b9225dc3dac30f27ed105ea9688f7128e105a39fd7d305625f420ddcd5519c61b7c6a941258ee20e6204dc1250f3204943ba80992e0e06ec351873f0482568c188809b2f965d6a04dc0992e0e026c39fc0992e0e0cf4092427f84ca09fc9054711a98a058c2ef91708a2b4224388908c887f10fcc0d9092887f099413f920c8377049401481bb014205e421f41bb8a2a0104014973f01325c1c09280a103761cfa3c2c48707c11cfe9f485df22e20cf41204515824a026428a97068c4f003cb9f932c84bf097c3f7457ba65a0802294c5df29890fc6007801929c61eaa14cc099047a568c1f8410b81323d6c2d282612a5a042a092c0992bad026e12b8240813304943bf81250eea049404c809b0d4614a421f80d905260e74021803f26b9081e31b8298824b026c39f82930352068c04c82912a4a0a2401180290ee20e441cc85a127760c2c47b4099824a1dfc014809901360494149829100a6081c2ef81e3016606a40df857b26ba187e31b81268af71dd42bd4125813222ac3bb8099013622ac149829100a6081c2ef81e3024a4d743b8809901360a4414980530f69049604d809900520a4c05981a9034618dc1a181248af75714c6444638e1e4d6a126d15522660b9484d409b849a0a240118029037e026c231843f022654942d088e0813715ec126861f01361dfc04c97090c4e0c440f081e3179a003c2ef950907bd189e04c86268af709343bd809901361dfc30f8c0700520f943c2857b18122f0c0f081e30dbe003c2ef861d040e1aaa3c2c24d01361dfc04c861f2a8a1dec603802926b61c541d491148cdf154c093461f805201dc31b824d037e0264050838902ce5a542f483a9298e187a313d8492e1115ee1c581e103c60044b2f424d8e7e1dc4014857b02260e641c8834f049a546a2bdc73f0ee21ddc04c8289004600a43db809b01321e145e686270cde0c462bd83112ebd189e04c86268f6f0a540d181a9016e0e641a188f28f0b1cfc3b880290cfe1e1408980a1037223e41c8828d2e991e1601480770c6e1e143ced4a305291e1604d809927d62f342d284190cdd1cfe04c88aa8c4f2f3420c457b84fe24ba04dc0290ea2026c3bf86a2813700a41cc809b07220d3c04c86a303721ddca63857b00520e44127828900460e642b595c90686187e103873e8af723e4089824d851a0c62064c0ab0191026604c877f049915b627c88d88ad3236427e943a849b02643b8824d05220a4c02980b30352068c144802300520e642b581268a271c1c203c3212ec50f6686289093016464a126c0990efe02643b8824c86a306d433b875f2c7109360148399049a0a240118391049e0d440dc94c70ad604ac0148399037208cca508294849b02643bf80990ee2144c121831b047a0a340fa81f701320a24011802906be0e641c8825106a209341a08975080e524c2b486c708f21df42b684b308ee587c60b859d26be146425e861f0b4a1b641ec857b0562) (ReplayFast.packedGroup 6 0xa4b8b490b8086242a4a0c1b123c524fe05987de927b00f4aa84471805211c234dc34f0bc61784c28825c8d331a6c34c82470a31084e0188212919b06c4466493b8372329a49acc4f174a0adc5404931a4c610f493541ff8c7e07fc4b4492d85e60bd486b492998ee31cc2998c708fef1fdc845844f25ed0c462758310882f091c20b492599723582188c4f10621248e285850d0b3a135a48ec2f505be44fa48ac2211f8d243608592d9088a41ea085c44b0215242eb3385e326e11a9e353831d1af10bf67d0925924fa40fc17e927a921314cc6eb47bf8f7e387a47bc01f028e59da479c4571f4923a65e58c051782300c0288bd0857f0a2c15f48e3ad5a43848af82e1244523866678ca9199a328c0288cac8e331b7c38c415782ae336a189c3131d9523665bd8df90f7a34ea44dc5370a7a226a0ecc1d919e1042e227810a91ab3124634832b1841231e3708ca48fdf0de45d846f998921fbc37c48c1aede323a3eccc310fb2307a400cc4710011ede3db981d18b522ae44b8f57042e443a44bc20d0442087c7b64891865a1f6c62c488b810210d2438d419301e50c2436c6ab19012186bfa8c5a908f3e84110914e8fdf2ce41bb8c20860b1c1c3fa88b5060a0b7c38d47678dc260a43b347118e221fbc632853b192d1fbe29b853918d11f6e194832f0e111f661bf8b308f6f0de41bb8b4a8e83225c9e1473fa546115c826440988121cfc8b182251f691cfe11382311eb11026927914704523e6a1f9c3f30812325c2978c8888131d042958c8c87e7321439f8c8087df1edc1f7840907e64a323dbcfad253e0fdc94447b5814a241a3d6d89b18b20c8c61e4795a29e088c93d4793a652134cbbc4747985621c461347418a721cfe2998c7e8e23317c642853d19011be662494c318c91ab63a094ec8d575fb4643469f80722d541be8b5886df0dbc5aa468186c60dec5a9467f85a25b522bac6371bd2375c2ba8b788c6f2e143d646278b0e1d1a1cad8b124da113c8204151810a16ac0a38394802f37740a88d5916e6376c00b8dd6840f2f1c103461f80b204541f145dd81aa037c28545a580fe4daa27dd88b112209bc140912e89a3400c4869050897f177c2f586f8887f13c4212c2ef1c250fbe7d483ef1f610fc60bf946285734ac44859190855f115cb78426184c2115c815886d0fb50986873886d244d095e8c782311ebd081e4608709065e335204cd27d11d2453a01cc37507020e0c5b54029840e095c014809900720fc43bd88aa840f095c04c80390c26091c014843f04c21dec19e877509a2559411d829303ea02cc3568553040d098621f8257013200e43098261046e1092130c43f04ae00e404c84bf055e197c66f8261057208d4b1f86ad051d098604c865f087e53dc12b80390c264fa425a877904764cc4c678260855f10fc25f94fd04ae02640148b1f09a20a4c05986ad0c6e256c15797ce887f095c04c95bb067a10fa25fc0390132095c3ca446381fe0e62139c6130d49095e01c86bf013100e6014809904e600e4455877b0fd6095c27d935d056206fcb83824708c612fc15381ab00f602dc12e85530716177225fc4fb04ae4d6c139803911561dec6038099222a1c4c3ba9471097d118e04c8273007222ac0df84632e0d13ee04c8273007222acb8380292d8618dc0df84638256049c153c1a90d2e0a52139c77f0eee0a9c01c8a7104ae091c014846326ba4d6c3be827309f60a34092849f02c625d227dc115052a068c05980b7024e15ac1a1974d071d118e153803914e2026401496c30c6e118c34b979d024d118eb6186370f390ac603f9734854f095c0148099007229c42d29115054e4d6c38984bf0efa09cc095937d045617bc9c988c0854f2b2c1a94257813200e49bf404faa3a0a5201cc04f056200e404c82a70cbe1dec12b8cde85630a9c1a082b0809f00a41538793009d0a9e15387810382118c1238099005213ec11b8295035202cc05b81270ad616fe3b98398854f118c01c809909f608e411b8295034606a405980b70b7e0cf458f82a70072091c9ad81270a72154c56145bf88c6026427d8237052a02cc0d481a30c3e00a227dc4fb0b7e4d743138463007200a411d828d0eea1774095810101fe238a313c4fb0b7e445401c8b1f08c608ec0f982af12b516fe01484630b4b5b0c31b812a89f7118c04c84d18c2e08d43ec4463807256ec19e80392b76026421fc2b1078708ec14dc1bf0f324fbc14d42b18132185c21d40398efa1dfc01c8099048e00a421f82b1046e0a5405980b70ad60492158c4630052026432a8039087e53149ad937d26ba196c32e8247222a08ec0f981f5056203fc2a9824f071d0ac6201892307860ac46a985391a9d118e01c809900525b0c31b843f825608dc3ce40398072026432e877f128210fc12bc25726f910fe04c8655318610eea62812a80731dfc01c44178d02146201cc0990d8a00e2133c29b047500e604c865b0cba25043be873f0ee21954105826700725d9c247843a807300a455089410e7e14f403b967b2afe18dc2f88345069e02840bf86fb0071099e133809887e31d443fd43df8c1a1844304919e80730f6401c431189e6441a187c07908ed0c3630b94c4853718bc8b84261a2d609848fb427f9e6e0fb483042798c26249213bc44125cd0996201892881974c0431f40398b7e)) (q (ReplayFast.packedGroup 6 0x80c01282ab8f025c0a103c7ad313d080e3be802483ff00943c093ef04fa070409688f9022263042b640c389625f0a04cd8cf062d009610181ff004a00a43bb86d4804b080c0148baf03fe2e745d58a55004a2c9415c80290406295401282ab06be2c945d781ff173a2eac04c812b01d24fbc5cb8399071e0cac3ad886f10221f04b488ba90ac64ca432184c9174e14cc7d094c3018640fa012c20300522ebc0ff8b9d175609f409593ef26a225d407f820704be2e9c5d28b971f421b840638024855700a41018baf03fe2e745d5812b164a0aac15ccba50a721604bd98b9685571364b6b8b9706ee0cac92591470a7a42f20ffc7750efe1a8c04cc2ab2e060dfc3ba812b2dae03fc13e93ef12ea4d440ff8203057205e40be83890ef61bf412f88e9013219245d7409981320db45fc857f18150ae61bf877502565b5c07f827d27de25d4101877b0dfa097c15c8b97133a24ca15cd77105fa0ae21bfc38b0ef60dfa1c5c37f0fb60aac1018799273600a45d58baf175a2c945cc8ba714aa14cc03484a110fe1fd42038bb107162e5c5cd83212e65101e38381b1080e2e5a04cc0990a2a212a3edd56306ff0aacb8142fd84fa230c09542ab86fe07fc3bb877f055609f4101812b27de4d440dc897501fe04b412f82070ada37b431882fc86ff1dc40ff86c708f21dfc101812b01d200a45d58a55164a2e745d08bb101160dfcc2747af837e166a1b6d30d231a0a1484342ab825609f44618293055507fe1b687db03fd1b565ce8bad057a29521b6c77703ff07fc47d827d052629c20ffc1ff11f65c0a0ffc12b04fa080c46181ff06da5144360862d29a61b521b6c1ff025609f446188fb27b218cc10187af26a221c45f4935b175e2e745d38b250e0a0db45cb487184065eb4a89802917562ebc5cf8a550a7a5abc6dd88708f5f04ac13e88c311f6247c3d741ff8d7e07fc095827d1186080c44884ad26a600a45d58baf174e2e8429981949123080c36ac0290da91ebe47d812b27b218cc10189290f5e2eac5d78b9d17322e9c52a847903662242461c1cf007e01dc28d88c28f5f080c49486d597562ebc5d38a550a665aba0ffc65311f609f448f97ad0f5e18fc06593930daa26940ff491f822a149c5e6856c91f706fc3bf827d0f3204b408898c1052a2e52455c4112b1d22461928d8290e306545d04649976223ec5d24203840619243edc77b2e0519263bb82028bcf18b43c242038256080c4a043158fb6354c1968ce28407080c33486c50256080c9ec82150c5e37b409681a3108e179c438831501b200a44838711123e1ebc080864900b625741494871840604ac9ec82150c5e51446f6812d037e06e44238bcd3182067448f814917fa4452101c203128204aa101c12b27b2080c42346598fb6224460f420391561964455970310e2267c02d82030d821052101c99f10e222ac10181fd14e1080e43896df133e18bc6f6812d0372052409593d91156080c49487ad26a6499c4a64929840e4452438c8ab10e2196632c970290e321c4455970290e31afc9f7899f0c5e37b409681a30256527414987ff0ca663040dc93d9115600a44388411095a544c9a9892924ce087c7fe4871824a21c4c5a894c933f04ac9ec8214915704ac4558941adae08b2455c1bf025a04443cc812b27b2630410a487d90fa1c22162c2c51281211e423899f0456211a44bc4750172527210ac8ab112e085218bd7ad2d6e0c5a28ad08f050a14524d5c3e1003226aa4d3d2f507fe0ff47e8479588864b8a12bc79504ae089c4d349abab620f82101c62f040526a601880608cc718543314913ab4a1052377c81d0e1e244a374c6ef0ba61ba217ac2f5248d269e1128fd0934b094416949a3a7262f3429049a188060fa47ce499f843e3d7a100c7af0402569408e8526933b4f048af82eb232525864b091469267453c92582f524fd1346c3b8c5085730ae449984d09333488417090dc92230bd4b87488d9222456a241c4831119243624c97108217042c4cc890c866f0cdc5c34933850e24ca27dd89d09f5066e0cd8ce516ae0dfc67f4685890a1a120cdc19b1ac60e145b1419b86ee066a4cdc4f309b6437a4ccc45520d125260d28948932f05dc0b581aa932b05d40a440238052008a4c9c2f32c0d25b60b98167035524ae2ef946e8047008c49582a312d915b614a8a708ad315b42b449918ef21dcc37e40b1a4ca02c422090388b631bcc2d8498f805261d24c6c029044642f24c5c5f1086502be285850d1622155405740e1b0b2037607080dd03552626014821f310d261e714850c92ef25dc9d38aeb0916373214fcd032f7a0a7a267c2df05ea44e21c3c4cf105d0dee1c3837b19d9261606c94ba92cf00a44b347eb8fd662a24c1c76f0d4525fec30840107d2496a4bed5552a6525eea7b941929b525e66598bb692ef2ba46e5848d1be125ce63a821d18e5259e53e8ba1057631d243cc5eb10f12596270930292c72e0c527848b17212576041802692b7177cc7849598be22e2a4aad5a50c620bea4a6c0291c55252e63c8c7318462cec3de8c40929306840c041eb880607aa22ec40508b9240620089008593073c16447cb87ee56ca3dbc04b0f95083e273820e8ba3091c2e845b1848e16c22d0c1b90b411a063408b34807300e43db468186ea1a022b7c5850add16b6ab685ac928f) (q (ReplayFast.packedGroup 6 0xda41c18d3093f300a459782a9168d27b64f6838106ee31524f6cb4506ea2d924f2cb6718ad277e44188aa938b312cbd18c7492e72cdc5a3892d857a290245bc08b1501087610e89728fd72a1c19bcc95057a31520a6c6a30eea5c0c3518775029a1c7212fc23d01f604040908123048e1064a2f841b0fce154c25b89df29ed053635187750d461dcc12f87eb029a184c11b962305730a44add414d8f46097c19c87030242048cb1f82b90d46091c11e841b0832517c25b87e7138a53dc0d5874f00fe05342a9967129720cda3f5d63f0f460b54b3387030486184cb11835b034a5c34add4299a7f61064a36829884bf27944c786a30eea2794a4d82eb125a0d0c0898ad705d61a1418584650fd622dc6bf911b04bd27964ad87a3294604ac19e89e50c361744add49e582560cf438e812b067a4c9c4968685031624da496d3870d4522de25b89e486df1a0466d836f183d1c76014948485b33b6434342b98f461a8c4f695910e3a00fcbc296832ede54a43b980ff285250040b0816d007e027c03988f901fe22dc15c82d8916f03fc01f809f00e605b4496812111b91c764f695eb2b221e8c35188b713f21c744c749f98372564434282d302821d3c0c2471d8ee606e424f871d13f20b447b094230572520c16cc02905b127e619c94868e3b1a1438e82ea843b27e410e8497151127e65438499192927b635187a3128a27b47b08775037227cc9a58187027e59c44fbc2932b7527ce3a786a293db03e407e966712c254a41ce867d2fcd2586b3387030226546a4a2c94928cd0b6660e8c271846309461482d9183524b60dc824705aa0bacb3380d90e0603f40a088f90cf212dc15982f485d724b44f682eb128a4272175c2eb05d242aa496c961125a455417b909a85eb0bd493882eb05de456a116c41108ed0856116943f04290bd693882f5229527c6389871525f927be0da97f093db0bb417382ef21d127ae7e78fd893d3106420d84ab07c5243e02196c881bb03741664465921e1194c0690a48af361342bc49e78a7214bc6f0490fa1c2243c8af49e399f614cc67c40e581ca278a4f2c2b31119278e33c847293735ad44dc49e1838251b24bbd643028625da2b9c6eb08e909ee13d85728a47036c29149df80fe24ca4eed8872325276e2cf95a093b30ea43c149d788fe568a3e3c2370f8d135e52d8a5d00a229ba010c5070042135a4ead8bf016e02ec1ee49d39fae085c8e645799bea15e471e49cd939a2c6a4e8c217041a3d72010c0210a19273e54e8cd10a722a624ccc99905e60b6c86049cd94a22c8c3de8abc8ae715cc58049c7843208bc7bf4573963a15cc58949b9938e4ccc24c849515b126de00a89b7127525562ee8922873f13c41cf466f838219ba0e2d295038a1c3ca7a9054921353dcb0f94da8c6f376c4848dd285f7255417d97fa866f18dc4dc83368fcf1f9c11e49778ac6590a23fd4f7319e0a42159c977056611fa4e5c1f3047906062e881a7034606024e2c41b08d610624d3c39d0525201603e96208f23269c20083fb08063f22198c9c5217a458c8888f592a3e1e44402431385ba42820abc1571a460cc418941578662055c691490dab3a4d0422281c505c6487a23fc90d15ea11fc57b4679816a19e24e4cce516c60dac69649c7ad6a4ce46c849c5a17a3fe2244c4891491270eabc83428a5b14ec2968e30938305c409341c5838a4162267c4cf30b905c60b88165035526fe20d93b9082915d64dd8575029926ee4df89ba937b5334a8b4571b10e459a16cc57105b125964b289bc93674c5c272930492cb13dc27589648aeb13ac4d943378c6e0cdc2ba49bf89d613dc95947bf83721efa4ded2ff09e2136c98349bba55a13c495c49b98aea15c42c58b8c8abf050c2af49b7830e04fc2b5491d8e060b4408781268f7f0624a0d9666852f1efc68f414d923a0a5a071c0e30299201622c8804936b00dc7ff44cf899e617a48ec91d23320b6c91f49b1936226ce4d982df2add26ce91e82db232526c6959922305c6457a4d7c963149a12345c046b58cf61ad23dfc89b0f7d24468b0909d02aa3fe2446c88d1222461417b90a0935b111422b92ee8cb31964a9f495d82da24e2348c17502d24fda324c6490d212246448895d06560c7469249a5847e0092448c95d1a2e0c846b84407809618a420341ff83fe22424cfca8701162d124cecae901122de238bd6ff0e2d25763848ce7064a3362346c68d0dd9250624381ab114e02d40134933890e06ac03d802683ff634c0ff43e7a9ae03141f3491f80525f6a0ffc23b03fd1a9e353891f0e1124a62478493150d247e66b832519c523ee6118c770656312a474cbef0f1d224e1ed83dd0bd258221a5c34b0806100479c4891848200923f7c7ef179d21f601495c68fdf2f245f282d917cd098e20282628adb15b45cb87ef173921c650f85a8861f01cc18747ad88ae1eb2425c02914f51f6e145976c8f5b00dcaf146f38ce6578a36ac44b089a4c32324d3b7077115b62b68be106ea2f12322c64508aa115c9404645a08a114c8204643966e022c53c448b98e631b42458a7c8adb0e0c1be8bbc8a2b0104bc24407a84219121cdc6f30dee14621c5cbef013902f603e80bc86ff0e6c90c436d9f4e0be47a24317a56613949534315862a2f4c5df832b17d90ae6384889310f9080e3aa86a2804b) (ReplayFast.packedGroup 6 0x540c595486d94821ac44fc484596961f245a48a41036a1f662898b308f931dec4968b368f770cac59847459402009237ccb450d671acc59d46e38efe2d1a359c49714811ab633d8b6c8d571f2420d469588a623b205ed57b01791a0697992f68207040c28446758c5a10446c3464d8cb61974296c02930090a5e14b8d1f113614b2146c28d0ffd097601795a684b7073c28d825d04b60e74a8d42e585ca5b8a2eed347080617722d7c0290b5d17761f48fbe8b5f543c59245a5af8612ea2c4c9eb080a26ca2bbd7152df1126e2bb822f04323dba24acc37184631dc63c8051188112462488c5d18ce125463244918936123c2488c94893731cc24d8c7486df609462b436b86d60ddc61f414b8a1a1b9408c895481c71a04071814b06dd15be0b193768a9b21e4ac445078c8a3622266cf6110e110d621a886d0f7631ca231c9d11ee510d62c4886c87ab364cac4438b84ce090a1bdc37718490da66398c23186e2cecbdd8c4a86635f7cb768c3086330c642c0857f16950c966a48d1d064a369a194c7452486467c170910a863f073402d8026863332642c68b4486270a1c7ac430b86520c7c61942af8bbe211213bc6070d2a4edc9cb419b8072066a13ac7912af60672130ca15172d07f6229872e838b114c13b419b86f61f620bbc8d50df105ae2ac888a829730fc1b58b36828f0abcb7740e386d20dba05ed493047d02a64cc91390626456a03fc6b32f69013e3b8877f00fe118c027407f80fe097c054982f0eee013c4c2877f06860c2c08085ad14e101fe02780a904be106c3bb82470efe105407d8101024660bc1a1864d138656940fe854d134e154c03f974e8153013c12384b1095a03fc0908123020203ec054838b0efe02f419c818b059a0b4428385eb0be2178c46485ae817b12c426c877706860c0418580bd0b5e141c46893d52a260f5c013814712660d6a05ec6c507ca106405e814b126658f205ec90b066102a6027816b0cba10641a0820b0efe02a428380fb0202048c09080ff095a12c423c86b109b2097c123838b017a13241eb856f004e038c0cd81572c1a4bb2071d2ad25723ecc48092b4817b097c32e841904160f9413a85ad017a287c1ac856f028e10d4976819b23723ecc2f992b4817b02f40ab92ed141a278c46c8a12817b038c05e416b8efe02a4283804f01f604040918121048e1ddc1a186c50832098435683d7099a269c2d280268153013c07d81010246048407f84ad096211e426c85010b5e287c3bf80a906820ce432e8419041616bc2b380e906360f941c594f104ea16b40b58559017b4de424380bc82d7055c0e240a982421dfca00877706861b14130404f84be02a43bb982f0ee2013c3bf83432a2635fc1ea877d0d561432027c25f01520c643bf83430226142c28686c70c9a29c42ee8399072205ac0bb859d27aa19d402745dd83c617749ea88d112d20944b1e45dd8d0a00a49f943198ca6106a054c7710a1a12c405485af0d8a12b42ee40a98a1a142c3bf84b108f2261c264859d01521b1425c879c8153097c0508a7106720e641f2818b0dc6055c01480a91295098625c83188153098405445dd8372127ca5182990bba17ac49149e393c61c2250cc44d143110d62ad84348663446c01496f306612866227905693a7274c11782191ef1107ea89841e93bf00a460c49518eaa286249cc0a102ea24e212fc25f12a20d7432f841a8aeb0cf4add435d86ba15d43a4809a937f18644df49b79a8256ea34fc1f32a1115d650e87510dd50ed630183b48ad306e44db437b86f61a7a12fc25f0e92287212fc25f0682254212fca1d06ba254412f8339067a15a4b1f8a1915861c744b2818b0ea215d22b4ca1d06ba28644a8833d0672097ca518ac32b761c742b48311052a062c11983d88dd70d740a6425f943a1dcc1ae8a1d1432097c2864275846e09d212fd63f12a2091c25b825f0dd6277a50ec6a306bb254432e835c8d57187ca0594f08b131aac2c48c98943700a4606495d814200fc4ae495192a21dbc50d49838eee260a50dca1b0d4526fe3d186fe92a325444df8a1b8d7e106c4a8c9510d865c0a50cc75b0299285eba58c82942b2e6c5d88b9900a22eba509cd5d15d20a946624a118b6a16e42dd8e028ff71b043fd4a0f8352003246cc8d90a6634dc5ba87bd1bcd282e2c3858515d927365268a470b06294a492c63108311ece25c823c8be7180c2f945779f6a085c8dd456f8ade1ecc5bc8b930aee2e32470c4b903fd07165058a0d038a2494a9388e115d107160ab81c5139a283ca938b691b0a022cc274a0f9b02238615288e0941b3ec48db92952abd282e38481c519ca549c67d4a079f66030482947c98f9210524d9d8bd136528168b0922505ae4932488ca051222055450343878eaa0e1a503c2e1205528168b082e12449280e00480649403197c39445f3806217ca4f8c2191c6d15e64f8932a85d754bc175456f8ade15e24d7d35329990e0e1c18c4691bb1414b58415180320542182c321060903360e680cc8ff300fc46e45f38c521fe21fac3f50be51d9e29c87668ca30ffcc4b42638062098a28cc6510a31258e62d96fd1939123663e9141150e123463d448992c626bc2508963091226ba4ffc295058e069c1ac49fd9e6a08a483e45d1ab8a25642e843818b56061a1b4c3810d020da45ad438386ea)))) (q (q (ReplayFast.packedGroup 6 0x3163ab809a80db03148d68f99009608c48a2821101a601b491b861107fe04dc0639700826f01b491b844b087a113c4b940d39f3207f41749235018a46b40258231228a0844865806d246e0ffc09b84f901a648fc226844f0aaa490cad0903285d303148d6804b04624514108806d246e0ffc21e80d38c22034a0fec06d246e03148d68231228a18443db8f9881df100c10d406d818a46b4118914500da1f34238406d85d248d41fc8231228a18a4921860b018a46b4106802926da4d8c42896312462567c23391db007a19cc03689f1049640cc920800700164ea420880ef0a96224c2eb850f098e48e42aa923f247a13ac0fe42e98c52490c22182e887f33e6406291ad0c52490c025863524620fb41fc46358462451406291ad08e21f449da828b23b618a4921860b0052567c91a81c305524812314c0c5235a18d43148289051654b48ed4629818a46b431486c10462451423887cd26c60834b18923108221692314c231228a03148d692411f3218a423887cf26ce1f349b18611041a00a420296730d1e1e1a31ad23d05d240cc11891450c2226041f89241080258ec7cc43f18cf60c62174d23d018a46b41189145041a00a40848f98818b0fc4062903301823e62062c2e92482031435d92370d6e490c1f882bd05521ac401486850d461dd43b98635181d1a1670280a11ec21a8a062c3f104624514174924104461814014879f248600f423087d5103e1a1491b80c507fa40cc4c683b9089610f491f92352b1a19ecacc81368d0b0ba49208231228a1814111802908c21f3c9b3986524621f5440f879f24860fc47cc80c1080a22847d190330bda1364386835d1b7648d4220923f2dce3084af286848f3f08c48a282e92482088c3028029007a11843ea87d10f9e207c9da93670386619491a92310f3e26341dc883f0c56114c8199237247e119cac693a90f8f15540e4479f85d249041f283fd1b7648da1f8cf9905d249042028231228a0ba4920822300525292174c2e920663e640608231228a0884014861108c21f543cf87a7103e0fc43e392370f9648c444ac05b0ce91f2e02683ed31a91f1e1ff8e3a87e340cc1189145246a260448b42e99f320fc417443f98462451411080290c1609721f8c231228a088401484610faa207c05083f102f2432a174c23105d21a148658029046245147cc822103ae1f5440f83f18462451430896d324790ba67cc82e924860fc491b89990d8208c48a28029044211843ea879f005e0fe420892310f9648f21fcc613245218bc11892730f8e1dec90e82d514450fc611891450052088423087d50f3e031c1ff800085d33e6491e802904624514110899302110a1e3028229279e0fe444a426581f2579a118cf9905d208c481980412b22490c1328c012482098e018826284cb114c221923f07e248d2118c9c304624dfc1868f990416432c0608265247908c64e18287243a49047cc8231080a3e8c41087a11ae5270e04382e908ae11544c09243247e186c33d95e085d30a1cab19229050e48744e18029074a307c17490cb061a58fcb6b924124861adc62b877729f65cc24e1d229050e487401483a5183e0ba4865830d2c7e531492092430bc21adc62b87712c8e2002143c2871f32630c92095912066030401489b3880a097c53d42879f320a1c4ccc40324790a1e92182870bf249047cc803104c6264e22b8453088625ce819923f2b1a48d2143c28731864902143d243050e48a44b9903308ae3e64865802d04c525ce7cc90cb005a490c600924104c6114cb73923e850f0a1c020898512e649024c2c239278d25ce9218609050e3e649f58233235a1adcbb688030516476a143d0cb1f32490c8198457050e054c30493c510421ea4060809492ab1554b0f47c589e6100c3e24263880a1adc2ff802904c61754324494b89e6264c9c580f0929305e4474c123024223a23f3c7e7048524b60148bf09247248cb948fdc9247100c20293129217271c8e948ed8eea1dc4b8148d98efe270a468c41908ce106a3cac795261902e605c856a845b08b423948c995c612746eb48b78096084412e489b982631d41548a7c90db5a5443648718b7216dc6ef486d8562060a422d8a307791f6645b8c6e8f931364a1189648f771b0c3dd825f0b491eee30d86130d51163e2c7858519311be60cd85fc8dc71e645e646b383365d92354c2430049173692292492c4a493211fc1e70e4208fa2d7c12112910cee3bb95ba86331b04c54415f8b9a1df425a40ab815629040af8b3706321ddc5a487711696057c59b85af0f761df45a286a90676549c5a094af16851aa60af819a8b5f1df437c415f82be16bc19e8781168a1acc19d939b168116be3bf8b2a867714cc19d4319857a2d1a055c319167e02ac5a2878112e514de0f3824286332cfc055877d168902ae2de86f9148206d42de833b0a7214ac29b8b4916822ce4a69811526420efc59e80ab0ede0c6442186a90eee2d1a19dc33b166621145a58a41036a16bc59b877b0fb22d222d7ca41036a21142e3888710261f245a38b4b0eee21b45a4433b94821b8c59b887116920cec2d782a529f62cba438c6e3166e29040da88451696171c443881310db007459846e38f921b8a422c7c90ee22d1a3e4c6b112e61dd43e48b49148206d42e3888710261ac45a5884516662cc400e8b3710da) (q (ReplayFast.packedGroup 6 0x4e3a0a5c17500f21554acc80df1b4a17c40a547cb8082518a3e3c0c715111f0e6a48be3056e2b4a376c4fd062213e4987455b8e6e181c3e1413d827a156c617934c84ef1bb42ec82768ddb181c37688ad11491db6015876c8d930ffc9e2468d88064382339cf4d1f2e0b947ee43139e520c4c7b2457b805254445cf447d8da659b217cc0d90c72599c0be89af0cf22582125c44304950a2e0bd847c84e3088499d424b849641c434189ac8497182422992eb0f1243cc12392e505f2010440192010ce609c43468fc527f65b4c40b936d0d92068428d811300d6092c144828b238608cc2bd46c9808224e2346c78902550be63c490f325ca45ec17c80a089d317243a585b285f3053c0bf929905060bcc4a5420f8806083a0c6c2f90c0e1b24274818d10b221443eb88a90d1a1e2a138c2712dce4a62307c6130c1d03be01880ee8d2b113434a47298cbe1ca23cfc3a3123d02d605a8bb88e8306dc4f741518022054210ac20b04290bee31882fa839f073c49940e583a20392394c341109d126639088dc890312642408d9c8c93621c7fb46178eae1d5487146058e561bc21c0c01503720e022f6c3410e51146632b85188b9b1eecb114589b152090a288c411096e09f423b425d805224d210dd5090c6254ca0e1c25d2216086c88481c31fe6102c7a741c39e9e0974885821b22121adc2e685890c12070c13185ed045e04ac226844308a642ac87b90f5220e18141dd85f3103242c49b382332baa2fac5fb90ef11a2261c28895a484373d3c10d85ed2156082c9bf421b9e9e00a42e6825d2216182410d8ff308ae0304324421b84ba442c7a785ed2156185c2e685890c121d041dc88210f424eac7a785ed215617342c4821a8e833d3c2f690ab0b9a162412e910b0c121134221845321ee43d48838605077620843d08741043708d411c821a8e833d3c2f693ad2155181626c80df039117b601485cd220a09748858905044243dc41f9887217a3fcc22184d903920c4487a80dfab3215542f88da509aa5afc06f45cda20a100c7a7421ba162086c86b458980623d3a12ec5cd03860974351835d8eea5c0a12ec20b0386097c12e85a521ed097612e90ab00521f2c1ae988684bb564412e8f4f00523fcc060949b047226cc884425da9360974302861b038608d42c490b1005209143cf425d8bda18140e1844504b918168848f4f21ae08ac30d8029038656447f980c10c0a19c620286030c91181622286a10cf643d21aec1c3089e10f422586a31fe643d488389db0141097644190f483873d3c12e910b03863fcc1ae91090817115c131435d9e9e070c7f980c1005600a412e910b0d62102c85c835d2156088441f85fb120a0fb487a90f72b3e43ba1aec25d221600a40e18ff31e9e030422b86090c0a0d74324d7010427001c10946059e9e08acc6190d68817115c30487408387097488581c321ea19c40148f4f0d6200c4304844306ba19221e5c44304c5070e0e185152155070e7a781c306bb100c88241c384ba442c7a786b100522464110802f26761f449da81c321ea621c85e8453220e13643b8877d0f8e16a212ec25d1e9e08bc1e5425d8d7e44240148f4f06ba42ac302825d21ee102c063964484bb44240148f4f279e1f5440f825d1f450d761ae85edab223fca1e5c6bf22110d767a786bf221200a406084050c6a29ea143c603045e0f2c9b7986484bb442411180290d620a1c9e7825d21de1f543e7881f26ce44243588405114217b426c870d06ba36ecc67949321ea11ac2578771088a11047f991070b6605a44ba47cb87fe3d3a3dbc32b18591e7e148983284bb42c4014860504ba44123c3c2d700d91cfe23395be8c6b097c09545cda95a435a2c4d62321710976108804b080609722afc67b0aaa5b3c00f84d50bc61d3c361959480a7052402980570dc90ba614988af05d20822269c03f013d046601384870232149a0cfc803033d0d56561858919bd067e05081e702f205ec0b68161298a178c18693eb007e2574af5809f035201e407f812112c223e408a94230e52067c3e4855f1a7e310c44885cc833f067c1aa4497953a2a6c2998cd08917036cbc7447dabce236a22dc7731181067e0cf81a70282243a20fc45b271d0df620f84d286c737746ea8d351a4236f46e9433f87060cfc1b1437183724fec0c2436399da30c41b18ce0867f1cc4400837106fa336a03dc07b04aa04aa133c48b04ce2a1c23e8a7e84cf120424b8c7a84ab0cfc1a0823f8eee5c0a03dc0f901fa01ec1a0833f0242546c1ce8a7080f701eca9481b9028203f4347863501fe091c13e9351014a1a143c9838902f2054411f826729ee262c47b423f8e524ffc47b407b8372050407e868f0c6a03fc03b807b049e0954a9b88f9004a0e341338729047e2bec8b84267804a634c133468f848e166a31ad3510c691a160a089bd06a918d60be80ff01fa03e40a081b9048e1a1433c94cf0a360d640be89bd010618d2342c17d135e4d0c31ac76f03161de4b0c46299f4e0b8c7c6460f8f76106a2ebca190e7d0d960e4850b1b4d0d864e4836516ba0d845ab436586ca0ddc66e454b892e58da154c2a918cd131e5698d89092e368a238c773120d0fe6014891f13be14f460a40ed801203b2174c64f048508c627e88de83fb115cc254137844a0bb407b40d38c1e00bc177822503b9) (ReplayFast.packedGroup 6 0x1de47ca86fd0d4e49fa150c1bb0542524c1ee81fe854306ec0be807102d214941d282a08a4b0674baf817b0b321dcc0dc81211b6227046d28481832a07c20ddc0a728cd01c63b985a30b3218ac3c081bb093e04ac18d9467022601c4053c1110b9209d2038cd491a9635546a68d1500e2029c385885b1a5622c403d98231aa506ee31587810b32168c3b981b901fa05940dd85f326a21a1c24085c90ef2067437e8d490d4e4862240d4930f0a179c2ef87ab134906ee2cc81bb0a4a0f720ddc0f901fa091c0dc8121138219e41ce85a302f618ac3c085990ee61a2c3bc877d033a1bf40dd8abf1a8a120497c468b9b4a247cbaf8db1032a21f2315c7810c550f760dc8247024203e407e816502e219e424383dc8d0f2394a5198888ce71494a69462b8ce6534c2d1862a8ce7168c31585990a4b045412381b928ce03e407e8165128214942f599008c571de46b545f3837202922ecd2ed03e10d8e1b18cf68aef60640f8455b88ae07c2126c2e115c906be12681af03860b8403641af85c61aba0d6c0ab035e06b453c449daa421324c53449ba496451c7cd883d2491125627c86da883f0bbc0e142a9805230441548a7a87fb2e74a938baa85bf1dec3bb82de86d322f435442c985920d6a1a2c39900f60e42172c40122250b7eb8196352b750a860e083e51f4204b44428111080a0fb493d957b24b109de15b8a8c8437499c0f8c27706d21df40148c7718e60b9401481f118460d1461b8707043629f41508c4b03660c6c10b96390bb602ac63788b318e1086e10d802914fa07c423c86c70efa31cc24e825f18b9086e0148a7d068a30dc0f8831b043618cc32e865b18ba0b7c63b436983e20d0410d434584360ce40f842a184360cf40f8c21b03e20a8411d81f304ee090c32e865b0c661dfc0148a7d18ba30dc63b86cf05bf1c1c661877d18e50b760dc89268543086c13b98d10efe07c4014824103e60a8423c82dd0e521b3c61b8c7705be0b963b88c7885bf00a453e82770efe312c0d9877d18e65d8410b8c6f296202aa16ec2770eee0a8423c821b03e209dcc68824103e607d43bf824700521b3c63b8c5d12fe27543be88f518e614f41b442a1843607c413b98d1048207cc363959104ee1ddc3bf802914fa1b3c7cf427784ee0a82151c1c10a9d0a8601489c484ef086c3ba8d3f0f021dec0f89503005209dc1c48c7718ea08746398c3718f2308c05596a70e0e0c84a5e86b7288a1c6213bc21b0eea1dec0f895030052125210dc9670efe253210bc587114507c643e877f0052226a0f2c68330f503d6a18821b0d0d025e233889281271d641cc40138416446c014841f006e17cc10b80930432004ca4d85770d6e229422b9561102e1bcc7b887e91ed25b5ca7281e328323d04485869b068a0b947b540138126086430182170be6107c01b80292236082c24d80970aee1adc45284570f5a558440b881d10361bcc2ec8f7110a222249da8f6907fa1a4c485873b28fa55cc4e98f4100261f847ba8d8b2719025e88d820b2935024e10b85f3083e446c105862b0126526c7be409389363dec01b80870052082c4528457102e20849b187b90f52024c485947d2ae63d34a208013012e0254003800b05420aec07a87ad05ba17547cb81f106026162049c8a510364ed440e888910421ea440b936308ae00dc014820b0ab609dc66393dd05be3d3415d82a30baa3e5c0f280930bc6001c381830103e118ae88d82171ef617cc20f820b293615dc452881726da1fa46758f892dae53940f181e10bc21a6c00896330ce5085e88d820b042e53944854217845e085c88d841f0be6030431590af0052082c345849b04ee526c8e8427785ee115c39b82768d1700dca4d91d1114a115c40b88210fd21ea4ad7961d2346470ca0c8345069e0b948d5462b84165b5a2f9d11b041617cc11782170c5642bca3e890b09e24722315c4f3239117ce88d85f30c563d342798fd08c57082ca3e890b09e23f422f9d11b041608642f98f4128fa242c2788f768be713cc7bb441f883e446c10585f304324fac79545f3883e446c10593eb1e71107e88d820b27d640421fec73727ba1a4c2ec863d0dcd098e35f87550e42026a102c69525b6110497d41fb8f7e18e20b4c8ff015b0fa40564117aa66225a084c029279d03361fe82230c55014e7a3868d021242742f990e70c121db4872840b0d6e098c7f384530886200c87190db216603343ed90ad00a608cc10240cd83fe00542f98109213a1db487390e508163f9c131845321c6110c86d844d21ba010403c809d02d205d44018053040a1a2c20f81fb022e03342348690883f17cc873876d21ca098c22990e308163f9c029844321b61adcad1820921b217a420f8286840b4eac2ef85e1100208123b6c109213a17cc873876d08ae3f9c020898502551db601485f321ce18249e288210f421ea442c8fe701821db400389a890b317cc8738609278a20843d080310212427442c90ad042e577242cc2352759042601482210212438236dc4f70385042620185f321ce042441e883b107e114c221844d21be13647f390e321b6037c86e461787da1b6a2f9cf470052438430b812b0be64274110883a8be7526c11c823321ca17cc856461789b23d444cd84eb0c2e4f92427cd732c9a1db21b0c77506c102460608090900353dc9c747d188ce))) (q (ReplayFast.packedGroup 6 0x19f40768771084609cc202841c81db00a42da877d18c901862dd85b70b6a0eb40a58f2701da398c0308e830052071c35886c11e4a10141438eeb0e7e0284632978d18c5071e1d6814b1e4e03b42d2406183e2042477d80ed075a115479080611dd6070e23385c909650186731802b009a0fb40fe882d0f4203040304109888a07c2076ce6303863c940768efb038e3a9c1f2814b1e4e0eb411481091dd6567c39f8eb91d063c6c1359887217a20f422a84d91e26157c790410983863c940e38ea707ca566c41687d70211070e0768efb02963c9c1f883ac81db071c75383ad0c2203b479284111cc6072477540ed9cc6088474181c71d4e0f940768eb9320620dc9ba87d7102e4f3cb59826908823b74b738f2081db071c75382290c22088474183e502963c9c050968304be053c01f8ecf03860bb4076954a8443071c75383e50c2211ea0e3c3ad0052071c107c5bb0b6a12c42568c7a838f052c793861b2c463ae4350867b1df600a4c8188370fca071c14486a303c31dd4add415f8b6e16d46478b13056a38e20a5ce63075a057c1108efb041e052c74184570816030479284a3082236ec756414b84423bec0f08ea70396052a110c20f03c64dd440b85c11cc5084e22181f082bf3bac0af83ed1cc5057e73181e11d4e072c2dd85b9009a0f24413883304263a0c0f1815f1df5084e2dd85b9009a0f249b9881700560846304960e83c3398c0f08e8308ae084477583ed1c1207f2108c1e11d06398c30583ad041e20fc23d821104523bec75688951e49083e73184031e3507f62dd85b9009a0fb41e441e1875a07843e6937503c63bec731860b005208840e48eeb08ce07c49d484531e42155478d883d1e25078e22198ec83c3398c017860b03b300a413841c9805200f42dd85b9044201341f6933b10560f220afce63029707c42298f210082182403c809d075a053c0bd81c302963c4c1078f1a816b44540af8f9f07ca49bc32480b5310e452c8a98609042619420afd11507ca10440a8c15124ce1914c0c815f1fee3cbc41d883d09e213cc81e904719de3f920afc8f302be0304308883f0c2e49720afc45722a5054632480b50182621c8a49153020701340fe40b5b10e3d5a056d4a308e9029e64c952718b501c6038877d0ee61a8c1f281b9015a03fc05a80a712ba0544a75815f03921e0489887792836061c255833f11165c0c1058102839302b405380fd01f21df40b8839d0f0256ea0afc0ad014e03f407c877d2dae518419e815f037704f40b8415f815a53142f080a712ba0544a7580712dae03fc186841b095610cca30831b01f2178c26a8419100e02d43be87730d4606e4a0d856912ca4bb41eb836282a302b43c0877d01fa03e40dc80a702c606ac09ec39d2b75029e05680fd01f203fc03887730372091c0d281a90226044408a81210a360094053813d02fa05e43c0913107160e4425585f502a219fc3c9898a814f531418680a6827b06e4038877d034a044c0568121004a1e041c5820b016a1d1412380fd0a3604440d480ff0ee61a8c1f2813d137a220416a833f02be05ec4dd98b682bf02b409087810ee6044c0dc807107ca1df435180ff016a06a4088824701fa146c3a28025041606941c5813d137a220419f81150ad253ac27d88e51242126a09ec5510106093c19f8103828e2bbca9e8570816b02b407f8990815b02b4057c77d055502b603880ad28ce1e0409582a7129d02b60389467022a0444056823d124a27a2056c77d015a04ac3c0823329460a54add40adb1a601c40f081e3093e003c053c5df13d101c60f880710efa1dcc35181b902be44c405384672f1a1de43c092ed2bd61da4056949307c255ec2f580af2d1612fc3e48ac2815f25740cf8121134902b608a895d093d029e0dc807102be1de43be87810ee6534c0539467294624ec0878477061e5e1405680af02061b44a3d813919bd02b603880a7127606e40af94a308ee519cbc280410efa1dcc351942b021e044c9fd812b29a61de43c0814f015a1584ae9888f07be364c1a1820b016a04e62ee975e816b1a8c7ca88d303863f7c0f59314815b057c23b87810ee6587c67e85f10cfd029e03894d30372057c3bc877d0f021dcc12380ff01f203f437e867908ee029c9af89652c3e02b40d5934d0f620d52056d4d3014e4d7c07f80fd0ef21dcc12381130242146c448830f015a23dc1b186452b8a58fc9398243121225e2056cd9312b225fc28340a781fa091c07c867908ee03fc0dc9643027a02d409c40718b3219cc2d181c900e201ec296407183b2072403883a30ee606ec0be80a707ba02b2053c1d90372029c09640ad867e02b20ddc1bb03b10a86a34946683b31de40ec81c900e20e8c2cc85a30ace1dcc0dc8f9505425d54089831528ce270419280f901fa0e742978cc1054a2b52150c3a31f2a1a9c192852f1b662b5467982a11b550c963848db915ba370c150c379036618120ecc071074616642d185670ee636a45698da103661cac3bc81d9064a3e54b248cf083b30e8cbaa87c2839306e42d185990d0e159c3b982a1074a04aca33831b02260d9403d834103b21fbc0e4872515f65d140094365874a0a840dc85a30b321a1c03887730dfa07241b28da91b3e2b4ca9d8cf0874b0a8403881b901f203f41d2812113820e743cf43a580e20e8c2d1877326a2) (q (ReplayFast.packedGroup 6 0xc40308367062a00cc03083ad1e290ed601980611d4208c475243678066018474782311d2504ee0c6806131e6063472e803300c204ec01d82311cc104ee1b3813a875b08c478c4367806639840308231007a39240cf8e4a827704ec72342318c1a08c21aec45303e109a6030860d027600cc7408e7d0463114c4228734842739742298e60842339247498e8703fa110ca06418d84d2063403082111cb600c41b38e8d06ba084cc6282311e12205c2aa9373275207f42338ee484270f941f684051dca084c78b43679cb600c40198f1900c2122c78484e504da56347784365806200ec724436387ca100c1f48e5f1ca6119c316816b114d084e233867502d612cc2e584868423018401982111cc2084c030860d09e20c641088e5304d206342dd85b51caa563423387d1275217a44c3861f15ae37f2108c4f104210c662dd85b90b6a0fa42a0886310ce4dcc40e831886bb00cc0308f191d1a3bc401d84fd04d90c5627e82118b7216d4108426f8806391a136c1e3274a5ec2134c13b1cf604ec03085b90b6a13c47238211ac56100cb28418d80c206341348211084d09a627a83a0842304ec1e2818d04220184134848b075d09a626e83a0831b08440308033078204ec1e28269079a07c40c683af08860ec42aa89552b320f442f8826d3202109c46b826b84d6108a0c6c03d0b6e63d474a9661031a0ec4ac6842684d3084409d83c500660f04134806084d7100c1d04269884600c4303826904d60ef440b937503c61f2c1d8426b8082110ca3183b084d3181c0a7817b02fe109c1b382f70f8a0e82108c06100660f0409d83c508260844229873510ee20744779397079a067c213421180c213b41d0413b8276018401983c10742181c01b845709e20ef440e886709e216e42da85410806108a09dc55b0275083e2dd85b5142213246fe415f8b7216d46f0414b8b7616e42da83f731dd04ee0a5803300c2183401b8f1909e209a41aa8f231df204ec77481531cc23c3c20198c48277018427885b90b6a0fa4b28813a82a716ec2db862d08ce39841ed84031b3213246ca414b82960f94030860d08f600cc2dd85b70b6a054c27e84f131e63a3478c8ef10aaa239422b8dc90a2e37a20a9c153029600dc1f2803300c204ec40b937302be115c77481fd1cc1057e2dc85b5038e12b4255815f1bc213246eb41c78b7616dc2dc8dc71b9213246e2415382960f94030860d08f600dc01985bb0b6e1044107813b038e20747918ef510ee115c39a846702a63c72107c03300c216ec2db84f131e63c64778855508ae119c6e441c780c2183423d8037006616ec2db813b04d6207478c8ef110ee115c39a84671e2a054e2aa8dc882970f940308037318a00cc7878211102e4dcc0a58ee308223c341348f08829707f472c403380c2052c019831502a6071c18a83e504be39b42dc85b50f76173473d86a11cd613c4389867b0a7e39d443193753205054e030803302960c540a9867b03be1eec35041df8b7616d410784ad0962372c0468af482a70184019814b062a054c0e3c029041d054e030860d00660f9423d80370d461cc41b18ef30eb63b4c1ae813b10421f5c0ef8e990c36588c758826f038e02ac0a984a486bb2dc40304315878a18341f2847b06ca0ec2134c4f104d503c633d885c806700cc0a5806104d21eec078860d31e60d5473d8e7d08820d7473f86c1062a16dc2da8817103a4dd443b990307e216421aec5b90b6a1c3c200853f2c9e0ed2078c061029600cc0788268863351941e44269878a0e8430684f106a903c636189f2806700cc1ae814b00c239d41d88e87006e03c47798ef109e209ac77a874f069103c622f881726e603c476f81fd1ca903c61b1963f1d3213dc22f88210fae1cc401b83b10f763bc41358ef50d8218b4332956504164e74758403386ba052c03080f104d200cc18c84fd1de209ae2dc85b504d50c66030814b06ba09a40788601075909a607883d71cea09a43e98835320639ac33e802910ba1e2c30d8e6684d31b0c43b888909fa1a8c39882691cfa4f2c73782f729ba1ba2078c3d70b7216d427e80f11cea39fc30986c10632588c3d88e6b0e1a640c73d88350867219c2a143f19cd61cc4ab240f189fa0fc40788ef487bb0f7440e40f18d820d2418c87310f620d8c393870d1de23bcc76193cb05e203c476943f18c1a0d521eec15510910f5e1e283b10c1a0eb627e8354874b16dc2da8e551cba111c7aa435d829601841ae83c506cb1fcc20e83650e620d8c3a7841286cb19ec1b284130d4a59f430d83cd075a0e943e993ae875b13f4272842731fe0eba1d2c5b90b6a219c1d0870f080214fa1b2c5b70b6a117c22a84f7104220743eb88770b260554213963f275e0f321b1c5b70b6a117c22a84f731490d7633d87bb10b90d5622298df274a5972192c4551e2a0fa47734315ac56391a155c8a11c8d0a961e2845508250a1e20083a084e34f34acd426b88021bbc09d40f18b7216d40a98543292203c2134c5b70b6a11042c8414b829603b435181c9839256fc110d4f703c1072601480a1038f16dc2da845a82971df407680290b7616d463d94f70efe3052076c0ed0efa5f0c076c0ed04be54b4ac880290cfa16ec2dc85b518f632245d9820f06321a8c121835c81db00a42da80ed2f86325454382bd0d461dd462a40ed8d86) (ReplayFast.packedGroup 6 0xc941aa83738a0a140c2ae4355932200ca192c07100ca00ccaba940107ad0be6032844508aa3bca101c0650066111422b84551df2080c779426b80e2233a0e8c1d104d60f4c0f842878b7616dc2908467093a3722135c0d10066077e33d81de83f71ab401941df8c321d24361869c83a303442e481d1006633bc28280d100ca16dc2dc85b503be37847138e1503f6115c2158dad095a38441aa41df81a20744233803319de58420e8c1d10066141467781df2c2209aa0efc0d10b9200cc06880650b7616d42598dcb0822115c14387550cf6077c41742a586e65f82143c065006e3c3c7608f191e4604ec26d944b062909ae06880650b7616dc2dc8e01142237ec6e3859907660eb46cb41fb8b7216d46f083b31c2907460688065006616e42da81d10fba1b4cb34826b054a07ec677966f05f20044143832508ce12acaa08de11c2a115c1aacf0f09b63c62192c16b086e4d4c2f0847d06b50a1e0198cef0b7616e414393931b2d0a1e0198cef0b6e16e42da846908ce55046d58dad0ab2172c47c41fb81a200cc3ee966904d616dc2dc81fb064a4ca41ee82871b550c9601987dd2cd20a941aa41fb806603443ee966904d60a944c8826b006603443ee9669054a07ec008832507e20df4a2a83d30b7616d46e543f180661f7436980d12cd209ac15283251afe50921e9c06508ae115478f43258b6e16e42da932907ba119c25583f0854b00cc2dd85b70b7216d4282850326524e4c7138e01095636aa135c0332cd21f74068806507ca09ac1e9850327260a9404b832487a70f4c01980d104d61b4c0fd800f07ee10843b78700884300cc30c86151e46101473043f787ca1b4c3359589055e18646c3892e83f759a4369863903f60e3403d86fc87a700cc068826b07ca019422b83d287e3550471343dd8b7616dc2dc93931c010f4e01996690fba0a9428183558da61f74a12811f06aa119c2934355932212ca152c5bb0b6e4ca44388dc9050f119caa0426b87ca1b4c3ee850519de09ac09c9393012d09ae390958881a30194068855b07810346019826b084e0a9428295850b720a1c1d785b706aa00cc1358427054a59bc1e980d10986214c43285b50e1a150c1d0428784d60a9401987550c32109c28282872b2e1c8420e435589b60e82152c2a503e109ae03280370b6e16d413583c108ae0d5420984f907ba57ba1aac35509e60e821aac03307e20ebc27f806504d60f0422b86090b6e0d541d885551ba909ae01983f1075e1b4403285b90b6a09ac27f83f72b7a0ec4386844531be0e8441a84f3086509ae03280370b6e16d4152841309f205542c98877103a09ac1db42878c0600cc03283f707620a1c23d43f78cf65b3c00f87e087e3019401b803309ce638442b881d114a0f0430c83f10eaa07c422283b12b2a1afc20e831507410fc627398e110aa21d403285b70b6a0a94c718412812300a4015809087b7138cc7043d78b6e16e45c4887101162c221e2c1df096d0ef604680aa876b16d4047899e875b16ec2dc84ab16fe371c0458af086cf3ba478f8f19029713bc0a542ab82e20412137c1e700650186acd80611cbd034e2e7842d10c5019673d80651cfa13ac2dc85b504de23c443488670f42207449e8e6701a60aac73f40d39cf6034c7328033299217e47238e6901de39b2137c26f1cf5019673d826f1cf616dc2dc80651cfe180c1b3886310ce4dd4428881d075a39e426d83bb000a130a1d6c0d31cca0f1401986d131fe39d40f199031d0239ac30c87550d8655921b3c0651cfe0d9c739803301a639942828e7b078a16ec2dc85b50a82151c26d870d0e2a39e473695b70da255d428f812331fe56f42ab86fd1cea3a040d58597088611ac6e5406586ce39cc73d83c5006616e42da8615082218b403288690a8e1c34362866080cb0d9c739862d078a104401986151c8e0194390866680cb00c43eb87a101a63994019820b00ca012c7348499046a08dc7378e671cda0b9c44f43679c8e39ec1f480d31cca00cc2dc85b5006207f441688290f42219cad985410416136ca3e8e791cce08941148e6d0bee39fa09dc6cd01a21ff2069c0d31cf6207443383671cfa16e42da813a81a70d9c73e85b90b6a034c4338e7b027709bc47840d3827639d441480d31cf5072e33d87491a19034e1b38e7d0076034c26c80e9006616ec2dc83150a1239fc368826f076e0eec49e84530b9e399c74083c7039610843168e7286cf00ec06984d9006613fc73c8e7b31c2215c40e83151cfe098c74086092da6391a18ac401281104ee01d80d309b200cc1368e81027639f413184ff1cfe39e473d84010c0663f4c70413b888207c2069c13b1cfa16e42da8e7b09de00ec0698e7f04d3180c2008231aca20eea069c13b1cfa39ec27783c50462104406942319cf604ec73e84ef01d216e42da8e470806368c4f08d9e827704ec2798e7a827704ec723418d84e2594a09dc0330b7216d473d840309be39e42a086d110ce2074b6986092bee3a02069ce730296391a030c5bb0b72636a019c033031a63cc03040338276063401980610c1a00c41348315033e0ed41d6823107a23be422083bd06ce20843eb80d287a300fcbc243ad831a04ec0188269062a00fc0198f1f04da5e14779436780c218341de881d10ee00cc2db85b504621644766873912923b6a18ac18d0276))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc6d782b518c100260048e8b06ca3924201808c8013002406983e50806396472f8005000600cc7298059003201e403b957b1caa39349c999030fba20d409d8e4e80b30014729862d048e000c02c94012af501663c78059003600fc0b0816d1281034e069803d0006023403084eb0f123c2a030c5b90b6a0182046c5b90b6a136c04640d38b7216d41378e9d09b6392c0188403011b15042db85b910c6219c428881d0982174c1dd4009880216e42da80091cb2136c1378e4b00c3594449e40098802180c2dc85b5006208c4001803309b613ac1458f0a800b00cc2dc8005011a00247848e591e1a034c1fa8e8b041608a4a3e8e9c801302341df813900c24dcc40b8003006600241d0841d0846034c450842709d6036c46d8412801300cc368808d077e04e40af818d0296159cafb810901a603c40048f188213057c0c680330da2052cafb808d1d22180c084414b86ca02341df813900c24dcc40b814b0c060eec0aa81991d19052e046814a831b0d9404683bf027201849b988170066136427f83bb0c06052e78b8e911cbe052c78e415f80661b442819425077e534a069c5bb0b7216d41f484f30a82034c18c408d877e00cc046815f07821afc20a81898e925714390927282bf057c04681891cc207f49b98817104e20cc78c80032bd6063477c99031d6e5a0c401803f1d4a3a4c30896d2831b0efc00180332f0a1f8401f83671d25062600186bf0b9a07241a4415f811a00140018f0f0d7e39640fe8827106607ec777990301da3ad20a9c0031d0e037c747408d82be054c304835d09b20234002803303120d941dd881726e607f472c84ff1cb9062601985050a063c2a0afc08d000a00cc1d083af0846182400486d103fa0ec49b98817278a5b4c229842731fe104a0a9c68303e2110c2298609000a054c0018e591cba037c72a415383fa4dcc40b80050006054c7848eef1e165b4cac68e8a82a707f49b98817000603c4b6981091de60f447474109811a000c01980df042205ec27440f180063c5406f8ef081a3000cb2c8032811b0fb41f48e5a806f00cc30e80f0801316ec2dc86090886078ca0693750792205c68740058b7616dc2dc803709b60fa404684c309820014004408d8b7616e44298857104a20741e383c90b9e519201bc003006600dc27384e11d1a01961458f14806f019440b9373006d01962db85b900ca130c26080050ba60eec1f68e5a80cb214c412803783fa396a004c0090ba6255c1e44003800603442e4815f006e3a3403284031c910196046806502be00dc747845502a616dc6c6408d82be00dc7468109011a0344019818d1d22072c749860903120c64742418982be00dc0328e8f08aa0234068846703110636032815f006e3a3c22a8e8d02a6042404680d10b7616e4200818d1b123a1424e84671b2d0626084815f0b7637140e38508806f01940a9855b006d054e084808d0006034401985bb0b7212ac25886ad07a637140e382871b8d00de04680d10066054c0ef810900ca00dc2db85b507a63c7c78c8f23031210c418a41538212023406880330b6e16d40e583d31e3e3c640c4859310e621dc428881d07b6205478783e902a63ba2084c1090322066627c8f14832304240af8e8c831b180c032803707d609c41dc410982be0552046c15f031a0424046815589e613ac747408d80ca063417c808d31be4dd440b810902be00dc1db8403074a3922046c109031a0be40af80650b6e16d47798e87011a05542c98877103a205420183a482133bc40848064831b03442e48002811b057c0c88e86800707c40468003076a0192046c0030b6a293403285b500062de4046899e8313057c0328e9302aa3c7a001c15f0b6e16d4001818907a611b46f4418982be000c0c480330b6e16d430c87570d4a19eca4c837c800716dc2da80031bd216d42db80651626023464740038066000c068859d0d860e1a001c199000607442ce81f102be034403285b5088a115c77c8e9308ce155477489f5031a368a0e8c0d100ca16dc2da8de91b6a111422b8ef908ce3ba40c6c3e91e31000e0cc815f01a2019401985b70b6a12b40018de908ae080c749961f1d6e06342d395290eb2386c6a18edb13ea13cc1a38d76831b63e42da85b70b72389c01985a909fe5842001c19901a212b4001820303e1000e2cf859d0332034425683e50ace16d423385551c86057c01986d900061dac3b185b51d263ba44fa818d1c3a388435e889d0e79066606884b3078a01920c8c4f31de1057e1b9832503a2057c17c803300ca111422b8ef90eaa586c1aa95830ac9057e019815f0da20dcca128355064a07442da8dd7075a52340c885632ede0d840d385bb0b6a372c0198477079e363c3b7874d1be614ec76b4191864a16d41aa81d1075a523469c83731bae03a401986d90ec606640c88df5054a00cc0af86d106e6509406d83250b7616d46e589fb06aa050c1eb43ad8066057c3688373284a036c19285bb0b6a372c4fd83550aae0eb42d983d792ea03f433c43ad86aa0c942da81d100ca5dbc4ce8c7282bf0d5419281d11412057a152c2a516f10dce1aa81d106e600ca1aac32503a200cc2db85b506aa14141bec2f91bd10d561be83548277215c09d437d8b6e16d419285bb1c0e074406884ad040637a21aac5b70b6a0c9470d8db5076637a2192c1d10066) (ReplayFast.packedGroup 6 0xe2a061c16101fa03e40dc8073073a030c2b540098042028c078877101ee03f407c80ff0eea0d0400483d5073a253a07bc16101fa03e407f80212cb206e43b782af04860ce4004823d073a45c2078c0f106e1028e078893b01f203f407b8121004203fc1a094e702321dd44d380a2823306e4579825a81ef00843a680f68213248405a40f781fa03c40dc8247070200642cd40f18e960082076c9cf263d0376123856a8187046c1c5402180420372051c7712b7500863b8802111da091c05180ed0521028e01080a301e2030c3ae9419025605e42ec40f18372028c12381412a520e341278185298e15aa061c0c3004223b412382c701db0a4c0fa8a0e818706e4051802111da19f470295370562060cb1f858881471dc406180ed1d8e028c01087750ee60acc07884a901e6256c3d1963f0c360602079d8b503e103c617a871c81db167cb4d84c48187167c01088ed0eea1dcc06187710ede1d3ca7d84b729ee2424b4d84110486200c01489210435030e3b89416814752d4010c021014624ec3a980c281bb1dc40f040c38042028c4a2402181e20e3401088ed2bd60ce4166402180421dc407680a30eea1dcc01495bb0e3a02ec2468f66804303c40bf8173071a1dc407680c3014623b43ba877312da0ce408a80dd005227dc38e886d28320f642f8976f00420fca078c0f10ee2028c3ba875d3172167c0ba80f30dca0454c44893681e706a4051946681e31dc4051877501e21d440de942b13ee546c70240f181861dc43ba80ed01461dcc3ad814d0b4a26e4446871c81db1dc43b980ed11da08cc25b950903c103b6076894311d903b647682390f221dd466f40d38272106448f40d18522542425b89028147028c068875d0eea1dc407c80fd024206ea068c77102de1dd407c80fd027a15ba051c8ed0682028cb1f825f11da08f405cc6bf04f1028e47680a3046e097c1238775024202e402d81f5005204e4bed40c3868223b205cc0fd05b9028e3b882470146201403e80b881471dcc12f84bb035225743a7810b03e1016632c805905be0c2c5ce831d173102360b7856e80cb2a1c15b8baa80c3044ca054059983e2e5c32c832305be306a02ac0250cbe1aa201bc3110dda12548804033898e232424784931601004e33d82730835002e18d8029001629545438581002629e4c15952680270c6c014877f0ef629cc5448a8b0c7a1d9a005c029150e00a42c08341067a2a2c5398a790a725eca004c12102461fe2002c1c50f29000e00280550012000c1d0800b1e3207c42218ef10ed219d2005c00900163c5400282630065002e02a8009074201640f840058012001477280090742002c00980d10012000c01980371e2e3b2474f8f09026e3a3403280030ace018403c846727de232a030c229080a00c42db85b900c213844508817104221443d08a03098501867628eef0882262201bc0d100123a7c0198013001603440048257006e3c5c78a840509fe018201bc00b00123b240098009000600cc78b840500b2574417682d705ce3a3475e8ed7007e140c01b40598012000c22084531de21cfc78c400b80120e8400980d10012000c0198f171d3e0164784800b1d1a02342708064811b000c0048f0900163a3401f840502460484132884117de0c7c75440598012000c01980591d1a00fcadb80db0a064c9408a812302c2091c5f7811880b31014004803300b2136427c8f1500c303c404695831e31016600488a111ce205c17093631d7a062c47583012a3e3aa202ac009000a3b9201bc1790c71004e0048e5a8017139cc7288a08013000c01985b90b6a002401d84f300b2002c03080371cbe3a8c20180412aee004c2a08eab10d2012cad5403780c2000c0198037008208e4ab940378066018439280370c5a1854005800909e600ec2dc85b5079a392c20895a90806199c02a85410416011cad5886880c361ac004400b801201840518e5105da00dc02c8e5f0c5a00cc30a8423082213cc2dd85b70052087c12681d701ee03cc72787cd1cb2002c4b493750cda10a472a8dbb03fd028e01b805900c2397c31680330c2a108c208800909e600ec00187250cce56a4014820b1cc21cbc85e826d0426395433a899506c5018600484f30806018202cc00909e600ec2dc85b504d1015601b800909e600ec1e68ea50cea09b474c4037800a394c00283a7001213cc01d80030b7216d420180610a823a5c431886726ea20741dd86091dd203b401b8eaf32063b7a004c0030066002436880590a06509402a81c10146000c01f80330a06091c06d826b004d028e039807526d5015600180330a06036c02a80a302da4c9202ac0030066091c06d9575007e00140398679004e083c02a84eb27223b9a051c003007e028c01985030da24daca124059884e00240198e490806016406980c31d2604242b384ff011a054a084c42700b2034c0618e93095600240aa8e8f08a6071a069c05901a618d474940d3800a3a14c7c8427001216ec2da80d31422083c26484eb02a6110c6e540d3800a3a1421385b90b6a119c1e78e870886378202cce490806109c00480330b6e16d402c80d31b6a13246d18155093e13a2069ce490806016421380090b7616dc0698d99099236542e4815481a70014742842708ce12bc74385a51d2602362e093a503c5016621385bb0b7216d46d68d9715aa)) (q (ReplayFast.packedGroup 6 0x16c5ce8bb11756085c055946700fe54941a1405b823e00949bf846314e20a9c09a852700b64ecc4d188ed048e00a49f980a900fe17bc1cc84ce8153519c1cc80a8826b047c012937f0292118cb81877d11da29c4153824700520fcc09a940b28ba4ecc02d82fb073252cc12793f30aa602a20a4c91522fd04d60ce84150af5047eb8186c72e061dc40f8811f2e061df40148059293646045d58bb10ada160c1fe411f8d7e5c0a017c02f03b10476365803d0891030e0148a1680c7018c061836c80c73d5cb5d8f3e80271a640094055800a1b1a026c34100971ca402a4001809a49f400091b3000a082c7d0823b0096018c3cb87a126c62084b1881ed24b2173c208926b0d92220c498406387ca018cc6a802d207e067c869400187ca082c11a914f1f42000401481db0f9e1182026c3e50052082c35c926b08223e8492c86090062185c026914f00c608d43cb97af2365012612398170c5a534a003c63713ce37942958df280070f9417b870f0c0218cc27a841b083211e41df962b102e208440e881926ea1e8443393670a921514287822f08ba07ac48085e50002191c39881b10b0e52f435893e1000e011c02485d50c421894311884310f6065c09a88bf0852000c351907281cb00a4060920481bb010cae08009020902b610f82ed03ad025e002823c801b00340df87752ac60d7c3bd8781071200a45d58bb1175e09845cd81130e5a19dca658ba4801b1dd43bd87812ac6091c5368a6914de296404b84d714ba044c3de8a3f14aa0a7452b95250019025e1c48a5527fa28fa03bc1b32bf901d6050807708221ddc03a877f093e1ecc15040758ed201dc25680410f56177c03a4077895a104401f809703fe027ca2e819f00e601dc14982430401025e474816d02c2121c06e812117dd01d624f83e2806b3cec79482831e61006e2b980ac800b07c43be800500ea197435f801b096662d200dc00500ea00d411b865b0cba1afc08f8194800b006c01a82370cb6197404b811f0009025e01a823705b2006c03a865b0cba1afc3be82910052082c358892901ca12cc90192f7238a5abc15f90788037047401a82370cba1dfc0a4400580ea001432e86bf0c9e091c3fb84810036025a03ac11d006a1974050877f00ea054c48f4075800a00d408e80a12dce63440a5807502a70a9ca334075ae6e05a403a82f30efe286a0a5c11d01421da432e849f2af505263ce891e80db3e5468e8cf11a660b0c0364075b03e100c03a411d806a001408e817b11d1047632e8035046e0014014865b0d7e193c362877d0fee1c44483811f0a02605204bd79308ae09fa00dc0970cea119c007801b023a12cc0b585cb1281047e3be811e8067563409540058066054c01a865b0052195432e86bf01ee349ca3d931111d205245258cfd000900ce35f80330295047ea8480e4806700d435f811f000a01e4269877d0a1a00dc35f8035023e197401986c50d01047e32d80290cba047c0a4c77d11d203fc388411f8052196c32e850d0efa1c4201ac12b006a07fa072c77f07f1032e4e68a0b284e2c72061c2ed083d01d61f48f48806b197432d8655288e01d401a8029018629ec3628f9e818700d432d865d0efe1a9c0f9891e806b00a403a865d0d7e00d407280cb01861202072c65b0caa1974a23864d110a1c42065c7f703e1030e6dd97930ab609fa01ac0750cb6195432e94470c9e091c9f7827d0efe030c2a980cb006a524cc679817110a10bc042825307f100d606580350efe196c32a865d288e09f49f780e52a262482072c65b0cba248448381c111f1032e32786bf0cba196c32a80750efe091c0618553006a032c362819c8197091ca4998cf302e385c233819511f500d612380c30aa601ac03a82350cb6195432e94470d7e082c065927d207e3e848a780352bb617ec02687d524c649643d38dbb08a249aa065c2470186154c07d810101fe1dfc32d86550cba511c13e93ef00ea08d435f864f019623e408981c101ca132cc0b863f05a61dc41cc82c881cb196cc0340cb848e082417482530106093cc0b838f08e2055c9228f9b228e40d42fd92508187196c32a865d288e01d411a86bf0416011c02d80c3134200d693e903f1f42619c8a780350492576a061c65b03f21dfc490409988ae1cba03ac0c30292030c3c782350cb6195432e944700e601dc174865d0132524c187807700f201cc03a86550d7e0a4c32e80992926030c32d94470c9e0a6c47c81c128ae1dc4362841705960e4c0ab802907de11bc48381768133030c01f82350cb6195432e94470196068c08f878f00ee01e41749513272618fc04c86c501c9047e06181488197196c32a865d288e0292061c65b0caa1974a23864f019605b43be803f0cb6195432e94470d7e091c061859b02f601e400281f0819705840b6803f048e05540af80cb023e25020afc9d7051a568a0aac16d02c24cb4123815482074d6cc4390031ebe46448b780c10205055601f951304125b0c291802682a71afc0a5c6c5090504f63b886fc82770dec6274137a63e07c208dc29f1bee0cac6ab40f780120282078cc5118aa316453c864b18ad030e07f82968033003c00c868e80130024476407f82421682001c00300fd028e00187328043315438b8c58801300243a680208013008405196590372091c07881610012030c46188f90526) (q (ReplayFast.packedGroup 6 0x15e02b8115021e55ec07086971c1608d40d281a102260e2c002820b035206bc16a829300ce2024a7f8130821f038434b8e0b046a06940d081130716045410581a90cbe043c0d782d500520a4c03394ff016a04a4b138a8b150e14cc541410f9c16197c34b8235034a0684089838b000a082c0d4862f039a043c2a781332d8602d2099c5b10135043e32f820b0dfa03dc3a480b481c31a5c7058235034a0684089838b021e06a431781cd059a04cc07087df0a9d04ce089810f05a2178c16681a9034206941c580050416002403d85d1012602d409588c302f226f2070c113021e0b442f18e0b046a001434b862f026619843bd811303520684070818b06fe2b0a099c113021e0b442f181a9034203840c581a507160014105812b264a02d41bf85d10eea2b0a098d11513420542094c12930e6030481482e31fed04a63148f56823f17a42f08092821b1de425d40f5a99a0b32064c2ef0f0d030e35f97c2815f1a8c3b786a30ea21eec350867b029a14441b440a992a21a8a051c6131629024e33380050cc101fe01486b90f8d01a657989a680cb00140124061983e30ac3a18c3080bb11540f8405981ee1a8a011c44d03e1004e002800d80261dec02c86b1002600a40578b95180e008c5d5800d0a6614e45d38ba5037e1e64a36810101f616b45e694d2801b008c009802900ba008c0148a55015e2eac0da80590d62301c4c784a10a262e6436f806100260cd4ab1800d06be213405540618052008c02c86b1131e02bc5d58a55094206d460380130ebe01843ba8bb12ec65a9c18d800d015501863b287610ebe00a4011805914aa02bc5d5806910fe22d443d86b1180e004c49680a300bb1dd45d84023815e00a402c82bb150e1ac4603863d172a008c0098a73065a06fc4768a8d0dbe017405580610e3e22e445888230fe2019453a83352a4a044c2d0948680cb06fc014870700a229dc1c4868902820eac16094c7060e01fc0c781850ace170a030c02900ba02ac02c82bb015e2a1c3588c070a6614e454188b3018501760148059057623b4546801314e606fc3588c07065a02bc543863d172a06c4c1385870ece0e14299965b01862a0ca3680e9020203ec0ac839d02624daa02cc013005201643bf8bac80b3004c02c83a900490166009877b0052016402e8c9b00c230ec19388ed193a019434480ab01262e545e68359034e0a52049c0290f023254616982729a614cc6454065858200a402e88ed193a004c3bd8c9b00c230ec1938781192a30b40c586df2802322ca8393812d49018600983352ac501763bf801280b3004c3bf80130052016405580090ef6326c6228c9d004a30b4028833518750166009877f00b1016e2c281f080b3004c3bd8029172a301c6228a89026606fc0578c9500b6123402e80590a66322c0f8808b2916431a02ec029151225ac009877b180e0cb4a6088ed1939016e00995090dc625ea02cc01300522a244b5877b180e32544768c9d304e0b12009c8ed047e004a00ec3b303e1004e00997030052017400e805900c2315202cc029003a316402e8c5b0a72016c055802927e60164c13405b8052007462c8c5b00ba29e40da857f0a721b74009847914e2091c9f980590a265fac1c19877186624fc62895250ad6127a00ec05d0052016c5d78bb1005229540d98093003a0192049c01300c25c0a00ec303110e204c00e93f280b7017400997030052016c0328061896207c41d9857a80b7016c197809300ba00a429c97d927e50176014805900c2017412e801308f25c0c01480a9175e2ec406480f5015503260148bb1019204a45d340c9822600a4a7c939301922ea2054c0610226017412e802900b6024c15b80a9150653e49c98a85019312f417f940b015502a6014811f0e0a004cb818029096201c42bd80ab035a190429a8cb480c300a402e801308f25c0c10380c900c202a402d8093056e2a0c0868065096201c42bd80ab035a190429a8ab6821b06dcc0040a980c201740648029040e2ebc5d88ba7021a02a4055812980e2047e03285db27e502a600984792e0600a410b979b00ca203c25884af10be15ec28e8ba280c300a4103805d04ba004c23c9703015202ac0308bb101eb085c07a4061ae0600a403080f58efa0192064c02917320adc53a40a981fe06e41a1812880c3004c23c80290126085c45980aa80bb09740098479005231645ce8a7900ba01c407f8c55036a2184184887f0fea01841038c330152127c62840a99b0608640f7405d80525c0c02e877d18a9017601481ad015629e45ce8c5b18b2097400984792e0652f443d886b015208bc115805d1b0615ec62884ad03e23134012815b18a653e41a140a9802611e401480ab035a316453c8b9d2e0602a42bd8641081e0efc02c8d832e7102a601484ad03e203246264093805209dc62d405b80520d4c15b8c5880275c0c014805b0efa099c014970300261df453880a9176608fc12396df0d8e3b1ca7b80830ca603d401288ed296625f416582a70126047c1f9937f0176546c1cc93f3027a26c208fc04f0da2154c284409381761df408f85b3009e141404993fb06b1047e4cb934281535c0c02d877d005215ec49481f080275c0c3be86bf11da016c538802903e225bcb3e826712523b1c009857a80b75c0c3bb811f14e20094153831b2e06091c01488ed0efa) (ReplayFast.packedGroup 6 0x162c4868755137e0d045024045800216b406c89fe802b0034000801501f61dcc2d6804503ee07d41cd8553127e0baa021c0d10cea176201fd49302710076ad180d2801f04c4019400182020002005c0452b75000600e8001005200fc007804300162a2c62c870901fa02ac072837709e23542007c0c3000203f4092400b818603240078001005200fc02180f114e603f4005877103360f9a005c47903e200a45398a1b0636022c1a58c210efa002c0cd806080870324000800d041600a4021803f01fa02ac09d9765217a1f647fc40f18dc203f4072c0c30086032400e8001007e1dc437e819b08b2248c7dc90592c76459a061c0c9003a003c000803f2b762b0c58f80450e3a1b8407e80e50a76030c12f85bf0ee61bf40cd92bf257a3ee4205905881cb0004014801d00860034add80c9047a07a45618b1f1396015c07e80ab001e011438e86e10e0e0c6c38d88b111761fc440998853072315c53c85bf008600fc0788d5105b65daa064c001001a0014add800f008a1dcc000800d000a2b0c00e8b1f0e3a1b840078237008600fc37e86a307be03f40cd83991f7241648b380e5237d007612a800f801e010c006823b0486001400080292b762b0c01081f3003a197c58f853901832484019401d801a010c121800500022b0c00e8cde801f00340218243000a08ec00095bb158607cc007800d0086090c000820b005200fc32f96270211003e3bc8043001a090c11d862f025200340218243000a000466f823b2b7607cc3178029001e2c7c442871d12420f8446340018ef6040400687750dfa00a409e80fd1a7e0e5c021833d0476090c3c081bf007e0a6c9cd827d025a0fcc14980011faa42348c9834f0182032453940f789760672078c00d067a00440789671001a03dc11b82b881ef0044b38800d047a040419c834104be1c74561951713ae2c7c66f853b25a65a7a078c01101e203dca9597c3008903de078835b034e27da078c00d00221e04199805b2a560d5c381877512b103ae01e89b4810319e4013808108e5039e36a8680810302040d540d1890607c203fc07f005263346108c6918d629ec038877f18ca62ec62488d506a2176cb258c5f18c252bc631407f80526334635800d000a02ac3bf8c4911aa1df4632807f03ca233203fcc6b18ca085c624405b801a0cf4022c00d008a0d0458f40458e3a011402d814880af00a40a58a74808b008418d802900ae01141bc886f036e20444118303158622cc055821700d311e42488bb309190116010802914f206d462b84a1001a0ce461985130a7a011466f405b801a1c7419c802900420c6c004800b015606b466f84910a7a171c43f8887116a204cc1c8c3318ae18ec8bc40578e1a008401486df00ae176c54182bd1915015e53c81b501e10116005870d0f05002e3b8800b04be03dc06881f0804300a43f5400b84be00340f981f503d200a400480af035a02ac18d87710e3a0d0458f800b01d2048c0908069158600843f585810a72170ca27883110fe064c61987f52a990086055837713da30cc2c085390b860c1443f400b80161b64057800d0ee20d0458f80f70e3a07cc0148009035a02ac0228ac301d61d34029837713ca27b46198a79094214e438391030d6e0082022c00d068208cc0f981f703ea00a400480ab048e1bdc1cd804529464fec149805704a2094c1c7836b004e146c02980e709fe2442005c0af001a08dc3b8871d046600a400480ab063605140058329214e121435b807f00b63252005c0af001a08dc3b88341163e1c7411981f303ea00a400480ab07ca0c6c1058123024201a456186e1083611e4005814b066e1c1c2a5853913b901a612381010aa603ec0344145801a0d0407b8771046607cc0fa80af07ca091c0c59401029a0364091951702a204040a2839d26ed054658f871d001a082c0148ac307e61b848c99315107e42320a6c7710e3a002401494a30526595c232850b07e501fe0148f430652429c03f86b7192a549c62b414b98660af461d41498052258a09ec3312e3104d66c9947a8267175c0f8410d821a58aa094c6150125044e201897081bb036c36880dc81330a1404c410d90421e8407740e182265baa063c613307e0d0404940c399be02be19e800c8117022c1de40678c26024a019cfa1015e031c033803303e102fe00293ac815f07c4057803324f902be05f927b0d7e0384935810d0312030c057410d817e49ec35f80e124d604a41f28025047618bc0869272825349fc0638029229e211c85e84f706fe04ac245927881c302fc93d86bf0052453c42384610faa207c30880c708f20ffc36490bd089624c493c867b1c22566490c4033818e110c2299263006649e2063c0bf24f6031c93e86bf207e220c9e481f0818f1a0c2bb40bf818e498c31980bf24fa1aa42058515207d031e05f83cb24f902fe31980bf2fae49ac063841b109502fe07086c3017e564481f40bf8052009410580bf018219c42228e330d41043e03a841881c318cc3544067ab2249f202bd687059e1d343f6400181c21a5c3178ded046a06940d081130716001408a8057035218cc14987ff00ce00a414480050416197c05a96270b9a3e7c5448a83150e2a2c299800081c31a5c095406780521c7460d8c2714e630843bd87810e161c246618c2a80af043c70580050c5e015c30a87210cc1)))) (q (q (ReplayFast.packedGroup 6 0x528c14a805b0976373a02dc91b00b5011e023808d27ea004c3928615001a0cf437d877300150236023810101f617dc30a87250026254c046809b014a51c4a0087750b5a125a052c09b002603c204fc0130e4a51c419e87828137011c08080fb0c2a1c9400989530f0216b44a7408d8032019c474813680b702340978a9d19a20ce43a08a910e2d011e30a87250026254cc61805b0bee00642a686fd04160cf4a008773008e104425b83e500ce542447480ed000e040a023c01900ce011c0f8405b8e4a1854009805b10f21bfa02dc01329461c9430a866b12a6630c033833d1a4e1dcc04d950900b60a3a04dc9cf151e1d344714095836606dc543409189a23162046c11b053e37dc6ab848930f21c7a044c615195d021627f80de80b74d4c25b805a80ff07dca84406780ce097c03f4067af86019a041d081055a3ffa03fc6bf0d861e4400ec771003901a6087841a80bf169c02f406781e2003202dc2b300b500fe002818900ce00fc0954067800a197c04d8775018a005201fc00504be1d2401f405b840a07c2028d5a501c901361cf831680671adc0148010803f18b40334011802200cc64a8807001900460198c950ee630b4026801f002200cc64a800d0682327462b831b1876326c36f805100e231140d680ab073255c4406889929720754648404d80661e0464a401f8022159c64e831b00663254006807106820cf454481ad01560dbc64d8c57185a0e6436f86f10e5632442ca86fd00fe028482c4011987600cc64a878118ae02140198c95009a1e0454495bb01560044641812b0ee603a40558033192a1e0462b8c9d06de1634bcd88110f8201fc0ae4011806632543c08c57048e0a8c3b98011003e32744d3979b048a093c405834d188901360198071192900ce02d8033015652c4026405b801a0c6c0349722806716f4044803318ae56ec02d80831936012c16f849118765eec61640838106315a019c089001a1dec64d833d00661e6461683211875022600680890ef60cf464d85332736322a044cc5700d202243db8c9a809b01343bd804d18ae022603482df1876021618e8c2c809b320cc04800d010a0c6c0269722810b326c042808918ae320c29c9809037e2a243ba81b5193a4f8c43f88b5185a033c9a78c3a81130e8cadd40859906326cc048a89036a4f8c43f88b50a7200340428c572a0630ec3ba8c9d019e30b2042cc9b01071edc034c04d00d260b40554069801260c464e404b80960032026c08300d2322c299853119360134633406980d230b2026c04d0019020e616883101065bda034c5bd074656ec0349527022e0de40048c9c810720c4004811680ff022c0448c7480fb0284085406f8032519a036c07100523152035c0190255017e00c8370808f23a4241403f8e4a04d2015c01911d100763bb807e8033003407c80ff01fa01c400c83410672048419e801d008e05c41ce803f01ea00acac2963f04be00a438889b1143500fe07c80fd003204840238171073a00fa015c0ff00320d0400486fd01f203f4090804702e20e740b29587003a0cf419c802b041606e4123805f07ca106424381cf0ad61a14014806b00fa0cfc09e9059028e213c7dc405f848e034c4a085290fcd011e00e81b9003204844ae81870286506c19e834101fe01c40148009067e1bf409e8435257100fe00e801902420ce407c80fd0372046457c85f1028224741ac401d807e03e407e8019011a0e7419e83390056007411e403f848e03e407e8019011a0e740b1833d005606e401f807d0ad6121c069403f82fa05e4b1f85d8803300ac07c80fd007e00641ce8d3f02fa05e41c4829304865064a7085d8803300640158242803303fc01f8775008e1bf401580f901fa06e40cf94c50bbe17842f1805f02fa058c1c480190d1e599c12c975504fa029404287c9117e01b43c2813880bf558c01fc03f008f00ac29b85ec807f06e4052803f005623840048046807f00fc07f8071052e5d543538032807f00ac0dc824107ca029401f402b80565d5432f80f901fe03f40dc824700121bf402f833d1a7e4e6c9f7868f02fa0e2418682cd0716269c12980830a3225dc36b405f8056197c0048005008f01c43c1402b800a01c425d802b02fa03e407f9587001203f400280710372011c2d4805f02660cfc266963d00f6364c08f80e10231017e015817d1a7d011e00282470c2623f4ae295650afa031c096402b801200ac002807109761a8c023817901a1011e03884bb0372061c4ae876902420454061956319bd00ae0048141027e03f40dc82470056166c19e833e805701c4002816102c603fc0a1814f041603f40b282470b56011c015827b09760f9a015d0531f6600ac0148a0700be1e6c3d28091012a01bc9a486b5252d01ce020809f00e6091c05087690b565a0caf589a7024a02fc3d585df0efe06e49b5807501a5009e01381f50b59049605f9698822f0ddc1ba80aa82131d3409a40f180b615d203ac07513550396002811681bb089c17240ad805202b206bc50301b903260148c1481870f9413a408f81162a2c0478a50806b00d4189828505023eda022c39100120e3a00ac6a32b76003400080092c7e1c7402281f3018604144d3867d0029030e004800d2b7601140f980a10f461c0c0f8871d2c7e00a4055801f01ae0d641b5967113ee53dc40280fb1586) (q (ReplayFast.packedGroup 6 0x10405d807f12ea01d409c4041814202bc01d8777006211e401e801d03e200a4004835f063601841fc89df01925c9c62d88612fd500f600680690075004e009803a806300c401dc00d014200241a0807113b100d612387ae804f091c0134033848e0202015c2470cdd008e1238552803f00cc0174015803e3cc400a806700810056095801f1e62010401d81d3003e3cc400a81f108ae3edc03386a8803f00540178023003e3d6402c8fb70052088c0158fb303e2118422187d51f56207c058958d094e24f2015c05906ba3eda00fc01f03e214542218faa803f56447db4015802a00ac00f803c805700d400a83e531a63d6400d8fb90052235c0158052807b008c00a8fb108220f94c698f591f36087c889804900a63ee401488390bde3eba01ac023002a10441f298d31eb23cc401e80351f36087c41f80491f6e3ee43a48046806b00f4798801507ca634c7ac80670036004c7db80351f72115c41f9543118a082c02982e310f201e47c7403d802a007e32f800c802b007c009877b0052007400a8011128e11fc0b44015802a00f47dc801b05f900f601198d3003e004c2d28fb7003a00a47ac803d0e4e3e6a01ec03d0046087c23087d5103e3ec40b484f12b3e5ec47d540159e62007c009877b31a6003402e8067007e0054031871c80bb634c7ac800d0416007c7db80990e4201747dc401f8026008c334801f1f3608dc25a947f2a1256ea00fd8d31eb219a4105803d063602247dc82ef113e1f5440f80850c5a007c0498fb70046582c7d5805d2f610216c698f590cd2082c18d80891f7201267d88169087d01062ad8fb6807758fc7ac40239f5a00ec01186bb005d008e0208f59061a008a01dc0411eb2008c186803a8047008cc4880be8047008c04280671f36014c7dc82f100823d6402480a30e39021601180411eb200fca4d40239f6e008c7d6407981b2584c1068f6e80833eb402080231f6d01060208fad00ce028c7cd8079087a220c7d540799f5a3ec41fd898880bb13c47d840419f5a624402e80411f6d017601780cd1f5901060338f9b1312019c7cd844f089610f47988fb31f565634029802f01ba3ec201dc029018a0042017c03b249e019c95d855b005e415201dd4ad0076010495d819f0ab64152020c03b033e4154051861b00824ad40f8844525321d3caca4041833e017482a403b95260032017c02f0082458c95080c500f24aec0338409312200ec0149887089610f495a92992b1a19ec0298e110b8a4af201dd2a100f24aecc48804100ce10248b19055089e00ea020d2a100f2010495d407980464a82020d59120aa113c0f8403b8052621a017c1f101a2092c22992b5005e0f940e18d28805f07c40688453256a092c03c939100a600ec3048029010e010495e8085005e4aa492784e7077620843eb80ad018e458a020c0cf11ae458a017c1f101a2114c95a824b00f24e44029803b0c12021439192a909ce0eec41087d7005e0024069402f813a3ed4020802f22c5034e37e93110871034695d805981460162067d055018f07c406395912575031e02097850495030e259803081071034203403180260312012cf35004a028c01897830186420404180250146031a061cf35018600c47ff8611005d0096012903b00ce003410580311e6a5e0c063c0d320f1009679a80311ffe1844075800d0416009484082ef03ba030e06187d4804b3cd4041802500623ffc30890790806031c014801d01a622dc01f8913201d009683c802520ba0fa420a801c810700c47ff822513fa006c81d4025a0f200c47ff808320763cd4201822522263fb4000907901060094278908109d641ec81d80311ffe3cd4112840322263fb426d90772b6e147c06d84d9073a0aaa012d03b20f200c47ff8f35044a100c8898fed0226210421282d7201e4204817802503e61f72041c0cf00ce41e401880d12f063cd4201806700623ffc30888b7201e18c49d980d313fa198c84080833165034e201803101a63ffa068d0791e6a100c03380311ffe082c06880d3a17a621c41e84f109e64da42419077210233bc7f640d180ce00c4bc140cfa0f2033c00d907d080202fa067d07921023cd4278870d00623ffc2018841023a403c8178341276500c601880c7ae7602fa062c0a30d8d030e40f962b20f100c6c61812b207641e479a840301864204a6480d728fa403c83b803f01de136c018907e81873cd408687e3201d02fe20d801c816b028c35140a588320072051c0a50d7e019c12180a30875007600e8cdf001a1dfc05f87750f020cf40df877b00520aa4610849118ca29ec6358c690d3e02d205fc78126621dd419e81bf0ef600a41548c2118ca29ec6358c692a0602d60da8c350f6a144a058c3e5038604e2052c0670049027e0718c4331720cfa04dc0010255023610a80b480d30014034405f801a1914058867b01461a8432286c30729016e45584ba8093630cab14047807e1fea018c0310c12573a00dc04700361854392801312a60124a38947b0dfa027c19e97ff0a0a2b5c2ca85c929460444355822d2c3e0ae2024c74b0035011e00d80130e4a1d2c09a401b8c2a1c940098953048e1b643198047023e024c084813507aa5d1c024862d0ee6017c04680fb020216b402d84bb003502363928013008e0f54084813500be1dcc30a811f00925d1c4a986d90c66) (ReplayFast.packedGroup 5 0xbc36f86b703e2028482b98530c8500060068009067a0d04add82950352002c05b80b300562b0c03881c1024e1dcc000810501b6066c1cc86fd0099002601280090ede00243bd804b003a003c1a286b300121dec1a287770e3a00a4008804b001e01ec038838309763afa004c017001e003401480090efe03143b8877d29f611e4490801b18b2325c64f821700d602aa00dc0090ee21dfc09580190065002600b800f001a007c3ba8b1f0012009c00d8021048207d401a853902560da413e8ac3004617f43ef809e804f1dcc00f4009803e1dcc00f877500120e3c58f8017001a008401a8539158604ac00080fb134e093c0134035803e1dd40148017001e003412081f30181007e00f871d006a558a00fc00f006a558c58f801f00e200da00fc0352ac6052458f86df001e008401e806b029200a40558039035a007c313403daac6003c29c8ac3296200de1b480390bf900d600b812b04fa000400c829307320e5c1278034802f005c0df81b92b760cec4ef87710067003c006812b04860e640f386f8802f003c006827d27de04ac121824111f214a48b8400f801a003cc6983c3002e00dc006800f0f0200140d48293283204ac461805b006500de00781bf2ac6005c0d48293013617d200bc00f037e04b2007c27d001a0014add8295046a00dc006800513ee56ec14a812b118600640fa82351012003c3bc8017017a010ca00876f0a0216ca00bc00d000a003c3bc8016801f003400295bb052a04ac4fb88090052006405588c303ea08d44db820b007a2484007403d801a001402b8b1f0e0e00740148633017a2214010849112425cba01bc00d000a27dc09588c3136e00a402580250cae2484046403381e60096b13801b816a00240518033003602a40f88029043a009425b85cd04410096050806700be028c012807d011e1ab4441857880670034019801b00ce280437a80b48067028c01997c9158500ce00d8033006e00340338a010dd500de00d860f0066028c033812b27de006401b89650eb656544af4037800251d2019c067001a00fc1b4401b816a028c0048983137212ec05c80a103e200a400e80250022267cbe0808e800f12b4003401781ee0072003c77117ba0314003877d0066028c3bb8005007a0c6c3bf801b009e0a842d980e7006e005a01ec0330255001e019812b000e00f420d400781461ddc3be80330efe106c00282a10b6602842418006807b006c0274033814600cc03286c68067028c3bb8e410242048c02a8001006600f406c80bb11b20144363403d81aa00ca01dc4790196549a018c1390149004e0508071001a00c401e803b0186007400980a102ce))) (q (ReplayFast.packedGroup 4 0x14c0d6800700222a2c54397e914e50046005800d00120cf40008771033602846a84007801a00143b8819b002a00b401786c701421df4358820b0052241c00b81f10116415c2ff808309724032001c02900120c6c006833d00ce0d04000877d000a1dc436384790ace003c0cd80a7001600bc0298015014206b40d081150022004c483800703e2005c045800320b224ac14c4017950e00ec53c40138052354454597e9150d00460148a730e8e3542007c00b0012019c0068001000a1b1c23c877106821df419c831b005201bc08381150b5e01cc04b81e90022003c5398c1b0e1230ac3a38dff27ae5532008c00d000a24ac03a8030801f0004039800b001200341a0877d005211940348906801707c40068009067a019c00080050ee20e640228141037200641af86c708f20d043be831b0052018400981830ace029c00586df18b2549c64b400b80120c6c033800d00020014363847906821dc419e8029073200640058a7900da06d424f809080170034004833d00ce000400287710732006402281410372004c0c1856706360d7c363847906821df4014806106720254ab89527101a325c61c8a8711321c1c03b878d191e127c2ce83f2800300340048341067a019c18d802900222c7c0058071000208dc3b9802901561c740cd83990292) (q (ReplayFast.packedGroup 2 0x24033800d0002001436387710efa0cf418d8029003223a4055819b002e07c4003c58f140d000e0058009001a000400287710efa0cf400180190336001cbb2801c800f16cc282804e800700043b8877d001e000ca78802900120c6c006833d00ce0d04000877d000a1dc436384790ace003c0cd80a70016) (ReplayFast.packedGroup 1 0x1a002419e80010efa002c001800f06e2019c00680050d8e1dc418d819b005202ac00b81f10142001a007c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36611 : (runProg 6 (evenMask 217) (s36611,get4 s36611 0) p36611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h86 h88 h90 h98 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z6911,(R u1 Z3 1)⟩,⟨Z964,(R Z4616 u102 102),Z7465,Z964⟩,⟨(R u34 Z1832 34),Z5307,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2543 49),Z5823,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3761,Z7021,(R u65 Z238 65)⟩,⟨Z1093,(R (R Z4792 u72 72) u86 86),Z7683,Z1093⟩,⟨Z2034,(R Z5399 u86 86),Z2034,Z2034⟩,⟨(R (R Z2750 u119 119) u125 125),Z6095,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4044 u72 72),(R Z7163 u108 108),(R u76 Z500 76)⟩,⟨Z1341,(R Z4885 u72 72),(R Z7835 u108 108),Z1341⟩,⟨Z2169,(R Z5562 u90 90),Z2169,Z2169⟩,⟨(R Z3016 u90 90),Z6639,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z718,Z4328,Z7275,Z718⟩,⟨Z1517,Z5168,Z1517,Z1517⟩,⟨Z2361,Z5748,Z2361,Z2361⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z6782 u68 68),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z6941 u108 108),(R u65 Z29 65)⟩,⟨(R u24 Z982 24),Z4680,Z7581,(R u24 Z982 24)⟩,⟨(R Z1892 u33 33),(R (R Z5330 u86 86) u90 90),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2594,Z5849,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3830,Z7046,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1188 24),(R Z4811 u72 72),Z7715,(R u24 Z1188 24)⟩,⟨Z2050,(R Z5420 u90 90),Z2050,Z2050⟩,⟨(R (R Z2802 u86 86) u102 102),Z6219,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z594 76),Z4172,Z7191,(R u76 Z594 76)⟩,⟨Z1398,(R Z4902 u72 72),Z1398,Z1398⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z5618 u102 102),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨(R u128 Z3108 128),Z6699,(R u128 Z3108 128),(R u128 Z3108 128)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4396 u90 90),Z7296,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5199 u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z5769,Z2386,Z2386⟩,⟨Z3359,(R (R Z6824 u68 68) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,Z6978,(R u65 Z67 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4752 u72 72) u86 86),Z7631,(R (R Z1021 u68 68) u88 88)⟩,⟨(R u34 Z1929 34),(R (R Z5354 u86 86) u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2667,Z5869,Z2667,Z2667⟩⟩,⟨⟨(R u24 Z365 24),Z3873,Z7100,(R u24 Z365 24)⟩,⟨Z1235,(R (R Z4850 u72 72) u102 102),Z7769,Z1235⟩,⟨(R Z2104 u33 33),Z5467,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2897,Z6443,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z647 79),Z4244,Z7224,(R u79 Z647 79)⟩,⟨(R u76 Z1440 76),(R Z5082 u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2264 u12 12),Z5694,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3200 u64 64),(R Z6732 u68 68),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4480 u102 102),(R Z7365 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1770,(R Z5231 u90 90),Z1770,Z1770⟩,⟨(R Z2475 u64 64),Z5787,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3456,(R Z6854 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3722,(R Z7004 u108 108),(R Z163 u12 12)⟩,⟨(R u24 Z1077 24),(R Z4774 u72 72),Z7661,(R u24 Z1077 24)⟩,⟨Z1998,(R Z5376 u86 86),Z1998,Z1998⟩,⟨Z2694,(R Z6023 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z449 65),(R Z3990 u72 72),(R Z7123 u108 108),(R u65 Z449 65)⟩,⟨Z1296,(R (R Z4868 u72 72) u102 102),Z7807,Z1296⟩,⟨(R u34 Z2141 34),(R Z5531 u90 90),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2981,Z6575,Z2981,Z2981⟩⟩,⟨⟨Z702,(R Z4288 u86 86),Z7244,Z702⟩,⟨Z1501,Z5138,Z1501,Z1501⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z5723 u102 102),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨(R u63 Z3238 63),(R Z6760 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4560,Z7428,(R (R Z911 u86 86) u90 90)⟩,⟨Z1815,Z5267,Z1815,Z1815⟩,⟨(R u113 Z2526 113),(R Z5803 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,Z6884,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z6916,(R u1 Z9 1)⟩,⟨Z969,Z4634,Z7478,Z969⟩,⟨Z1836,Z5311,Z1836,Z1836⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5829,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨Z261,Z3765,(R Z7028 u108 108),Z261⟩,⟨Z1129,(R (R Z4796 u72 72) u86 86),Z7698,Z1129⟩,⟨Z2038,(R Z5404 u86 86),Z2038,Z2038⟩,⟨Z2768,Z6143,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z524 15),(R Z4128 u86 86),Z7171,(R u15 Z524 15)⟩,⟨Z1366,(R Z4889 u72 72),Z7841,Z1366⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5569 u90 90),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u63 Z3036 63),(R Z6655 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z722,Z4348,Z7281,Z722⟩,⟨Z1529,Z5178,Z1529,Z1529⟩,⟨Z2365,(R Z5754 u102 102),Z2365,Z2365⟩,⟨Z3320,(R Z6790 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z6959,Z35⟩,⟨Z986,Z4692,Z7587,Z986⟩,⟨(R Z1897 u33 33),(R (R Z5335 u86 86) u90 90),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2598 49),Z5854,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,Z7051,(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),(R (R Z4819 u72 72) u90 90),Z7720,(R u24 Z1192 24)⟩,⟨Z2056,Z5439,Z2056,Z2056⟩,⟨(R u63 Z2814 63),(R Z6275 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4188,Z7196,(R (R u76 Z614 76) u108 108)⟩,⟨Z1405,Z5066,Z1405,Z1405⟩,⟨(R (R Z2241 u111 111) u123 123),Z5639,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6714 u68 68),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4412 u90 90),Z7321,(R u79 Z751 79)⟩,⟨(R u128 Z1645 128),(R Z5203 u86 86),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2395 u102 102),Z5773,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3380,(R Z6830 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,Z6983,(R u1 Z89 1)⟩,⟨Z1045,(R Z4760 u72 72),Z7637,Z1045⟩,⟨Z1934,(R Z5363 u86 86),Z1934,Z1934⟩,⟨Z2672,(R Z5959 u68 68),Z2672,Z2672⟩⟩,⟨⟨Z375,Z3878,Z7105,Z375⟩,⟨Z1273,(R Z4856 u72 72),Z7776,Z1273⟩,⟨Z2110,Z5496,Z2110,Z2110⟩,⟨(R u49 Z2920 49),(R Z6475 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4256 u86 86),Z7229,(R u79 Z659 79)⟩,⟨Z1469,(R Z5086 u86 86),Z1469,Z1469⟩,⟨(R Z2268 u12 12),Z5710,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u128 Z3214 128),(R Z6739 u68 68),(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4504,(R Z7389 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u33 33),Z5237,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u128 Z2494 128),(R Z5791 u102 102),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3465,(R Z6866 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3732,Z7009,(R Z167 u12 12)⟩,⟨Z1081,(R Z4780 u72 72),Z7667,Z1081⟩,⟨Z2007,(R Z5380 u86 86),Z2007,Z2007⟩,⟨Z2698,Z6039,Z2698,Z2698⟩⟩,⟨⟨Z459,(R Z4004 u72 72),Z7127,Z459⟩,⟨Z1300,(R (R Z4872 u72 72) u102 102),(R Z7811 u108 108),Z1300⟩,⟨Z2146,(R Z5539 u90 90),Z2146,Z2146⟩,⟨Z2988,Z6595,Z2988,Z2988⟩⟩,⟨⟨Z706,(R Z4300 u86 86),Z7257,Z706⟩,⟨Z1505,Z5146,Z1505,Z1505⟩,⟨Z2349,Z5729,Z2349,Z2349⟩,⟨(R u63 Z3242 63),(R Z6764 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z917,Z4576,Z7436,Z917⟩,⟨(R u34 Z1820 34),Z5273,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2530 113),(R Z5807 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,Z6892,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z6929,(R u65 Z20 65)⟩,⟨Z973,Z4652,Z7567,Z973⟩,⟨Z1850,(R Z5317 u86 86),Z1850,Z1850⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5835,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨Z268,Z3800,Z7033,Z268⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z4800 u72 72),Z7703,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2042,(R Z5409 u86 86),Z2042,Z2042⟩,⟨Z2776,Z6159,Z2776,Z2776⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4144,Z7177,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1381,(R Z4893 u72 72),(R Z7846 u108 108),Z1381⟩,⟨Z2191,(R Z5584 u90 90),Z2191,Z2191⟩,⟨Z3086,Z6669,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z730 15),Z4362,(R Z7285 u108 108),(R u15 Z730 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5187,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2369,(R Z5758 u102 102),Z2369,Z2369⟩,⟨Z3328,(R Z6809 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3661,Z6965,(R u34 (R u1 Z39 1) 34)⟩,⟨Z990,Z4708,Z7604,Z990⟩,⟨Z1917,(R (R Z5339 u86 86) u90 90),Z1917,Z1917⟩,⟨(R u113 Z2636 113),Z5858,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3858,Z7067,(R u15 Z320 15)⟩,⟨(R u24 Z1196 24),(R (R Z4825 u72 72) u90 90),(R Z7725 u108 108),(R u24 Z1196 24)⟩,⟨Z2073,(R Z5455 u102 102),Z2073,Z2073⟩,⟨Z2859,Z6319,Z2859,Z2859⟩⟩,⟨⟨Z618,Z4196,Z7201,Z618⟩,⟨Z1416,(R (R Z5074 u86 86) u90 90),Z1416,Z1416⟩,⟨Z2247,Z5662,Z2247,Z2247⟩,⟨Z3177,(R Z6720 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),Z4448,Z7337,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5207 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2399 u102 102),Z5777,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3413,(R (R Z6834 u68 68) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z113,Z3697,(R Z6987 u108 108),Z113⟩,⟨Z1064,(R Z4766 u72 72),Z7641,Z1064⟩,⟨Z1940,(R Z5367 u86 86),Z1940,Z1940⟩,⟨Z2683,(R Z5983 u68 68),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z426 1),Z3882,Z7112,(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z4860 u72 72),Z7786,(R Z1285 u90 90)⟩,⟨Z2131,Z5506,Z2131,Z2131⟩,⟨(R u113 Z2946 113),Z6497,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z679,(R Z4266 u86 86),Z7235,Z679⟩,⟨Z1481,Z5099,Z1481,Z1481⟩,⟨Z2318,Z5714,Z2318,Z2318⟩,⟨(R u128 Z3218 128),(R Z6748 u68 68),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4528,Z7395,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1797,Z5254,Z1797,Z1797⟩,⟨(R u49 Z2510 49),(R Z5795 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,(R (R Z6875 u68 68) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3741,Z7013,(R u1 Z213 1)⟩,⟨Z1085,(R (R Z4784 u72 72) u86 86),Z7672,Z1085⟩,⟨(R Z2025 u111 111),(R (R Z5384 u86 86) u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u49 Z2706 49),Z6065,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4016 u72 72) u102 102),Z7146,(R Z482 u12 12)⟩,⟨Z1304,(R Z4877 u72 72),Z7817,Z1304⟩,⟨(R u34 Z2150 34),(R Z5544 u90 90),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2994,(R Z6611 u108 108),Z2994,Z2994⟩⟩,⟨⟨Z710,(R Z4308 u86 86),Z7262,Z710⟩,⟨Z1509,(R Z5157 u102 102),Z1509,Z1509⟩,⟨Z2353,Z5736,Z2353,Z2353⟩,⟨(R u128 (R u127 Z3292 127) 128),(R Z6771 u68 68),(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨Z943,(R Z4592 u102 102),Z7441,Z943⟩,⟨Z1824,(R Z5281 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2534 113),(R Z5811 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,Z6899,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z6935,(R u65 Z24 65)⟩,⟨(R u24 Z977 24),Z4668,(R Z7573 u108 108),(R u24 Z977 24)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5325 u86 86),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2572 113),Z5841,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z273,Z3823,Z7040,Z273⟩,⟨(R u24 Z1184 24),(R Z4806 u72 72),Z7709,(R u24 Z1184 24)⟩,⟨Z2046,(R Z5414 u86 86),Z2046,Z2046⟩,⟨Z2781,Z6203,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z551 79),(R Z4156 u102 102),Z7184,(R u79 Z551 79)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z4898 u72 72),Z7851,(R (R Z1393 u95 95) u123 123)⟩,⟨Z2199,Z5605,Z2199,Z2199⟩,⟨(R Z3093 u64 64),(R Z6683 u108 108),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4376 u90 90),Z7289,(R u15 Z734 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5195 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2378,Z5763,Z2378,Z2378⟩,⟨Z3352,(R Z6817 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z6974,(R u1 Z43 1)⟩,⟨Z1011,Z4724,Z7622,Z1011⟩,⟨(R Z1922 u102 102),(R Z5348 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2657,Z5863,Z2657,Z2657⟩⟩,⟨⟨(R u79 Z344 79),Z3863,Z7081,(R u79 Z344 79)⟩,⟨(R u24 Z1200 24),(R Z4836 u72 72),Z7729,(R u24 Z1200 24)⟩,⟨(R Z2081 u72 72),Z5461,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u24 Z2875 24),Z6347,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4220 u102 102),Z7220,(R u15 Z632 15)⟩,⟨(R u76 Z1428 76),(R Z5078 u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2254,(R Z5676 u102 102),Z2254,Z2254⟩,⟨Z3196,(R Z6728 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4468,Z7349,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5219,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5781,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z6838 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,Z6991,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R (R Z4770 u72 72) u90 90),(R Z7655 u108 108),(R Z1071 u86 86)⟩,⟨Z1948,(R Z5371 u86 86),Z1948,Z1948⟩,⟨Z2690,(R Z6007 u68 68),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z440 65),(R Z3982 u72 72),Z7119,(R u65 Z440 65)⟩,⟨Z1292,(R Z4864 u72 72),Z7799,Z1292⟩,⟨Z2136,(R Z5514 u90 90),Z2136,Z2136⟩,⟨Z2965,Z6519,Z2965,Z2965⟩⟩,⟨⟨Z694,(R Z4274 u86 86),Z7240,Z694⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5114 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2330,(R Z5718 u102 102),Z2330,Z2330⟩,⟨Z3222,(R Z6753 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z886,Z4548,Z7412,Z886⟩,⟨Z1808,Z5262,Z1808,Z1808⟩,⟨(R u49 Z2518 49),(R Z5799 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R Z6880 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3756,(R Z7017 u108 108),(R u65 Z227 65)⟩,⟨(R u24 Z1089 24),(R (R Z4788 u72 72) u86 86),(R Z7678 u108 108),(R u24 Z1089 24)⟩,⟨Z2030,(R (R Z5389 u86 86) u102 102),Z2030,Z2030⟩,⟨(R u49 Z2719 49),Z6079,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4032 u72 72),(R Z7158 u108 108),(R u76 Z486 76)⟩,⟨Z1308,(R Z4881 u72 72),(R Z7826 u108 108),Z1308⟩,⟨(R u34 Z2154 34),(R (R Z5553 u90 90) u102 102),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3012,Z6623,Z3012,Z3012⟩⟩,⟨⟨Z714,(R Z4316 u90 90),Z7268,Z714⟩,⟨Z1513,(R Z5161 u102 102),Z1513,Z1513⟩,⟨Z2357,Z5741,Z2357,Z2357⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z6775 u68 68),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z951,(R Z4604 u102 102),(R Z7456 u108 108),Z951⟩,⟨Z1828,Z5296,Z1828,Z1828⟩,⟨(R u113 Z2538 113),(R Z5816 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,Z6906,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z6912 u108 108),(R u1 Z4 1)⟩,⟨Z965,(R Z4620 u102 102),(R Z7469 u108 108),Z965⟩,⟨(R u34 Z1833 34),Z5308,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z5824,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z7025,(R u65 Z239 65)⟩,⟨Z1094,(R (R Z4793 u72 72) u86 86),Z7685,Z1094⟩,⟨Z2035,(R Z5400 u86 86),Z2035,Z2035⟩,⟨Z2753,Z6099,Z2753,Z2753⟩⟩,⟨⟨Z503,(R Z4048 u72 72),(R Z7165 u108 108),Z503⟩,⟨Z1343,(R Z4886 u72 72),(R Z7836 u108 108),Z1343⟩,⟨Z2172,(R Z5563 u90 90),Z2172,Z2172⟩,⟨(R Z3017 u90 90),Z6643,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z719,Z4332,Z7276,Z719⟩,⟨Z1518,Z5169,Z1518,Z1518⟩,⟨Z2362,Z5750,Z2362,Z2362⟩,⟨(R u128 Z3316 128),(R Z6784 u68 68),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z6943,(R u65 Z30 65)⟩,⟨(R u24 Z983 24),Z4682,(R Z7583 u108 108),(R u24 Z983 24)⟩,⟨(R Z1893 u33 33),(R (R (R Z5331 u86 86) u90 90) u102 102),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2595 49),Z5850,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3831,Z7047,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1189 24),(R Z4812 u72 72),Z7716,(R u24 Z1189 24)⟩,⟨Z2051,(R Z5427 u90 90),Z2051,Z2051⟩,⟨(R (R Z2803 u86 86) u102 102),Z6223,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z603 76),Z4176,Z7193,(R u76 Z603 76)⟩,⟨Z1399,(R Z4903 u72 72),Z1399,Z1399⟩,⟨(R (R Z2237 u108 108) u111 111),Z5628,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u128 Z3110 128),Z6703,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4400 u90 90),Z7304,(R u79 Z744 79)⟩,⟨Z1606,(R Z5200 u86 86),Z1606,Z1606⟩,⟨Z2387,Z5770,Z2387,Z2387⟩,⟨Z3373,(R Z6826 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z6979,(R u65 Z69 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4753 u72 72),Z7632,(R (R Z1022 u68 68) u88 88)⟩,⟨(R u34 Z1930 34),(R Z5356 u86 86),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2668,Z5870,Z2668,Z2668⟩⟩,⟨⟨Z366,Z3874,Z7101,Z366⟩,⟨Z1236,(R Z4852 u72 72),(R Z7771 u108 108),Z1236⟩,⟨(R Z2105 u33 33),Z5470,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u128 Z2899 128),Z6463,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u79 Z648 79),Z4248,Z7225,(R u79 Z648 79)⟩,⟨(R Z1442 u90 90),(R Z5083 u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2265 u12 12),Z5698,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3201 u64 64),(R Z6735 u68 68),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4488,Z7374,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1771,(R Z5232 u90 90),Z1771,Z1771⟩,⟨(R Z2477 u64 64),Z5788,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,(R (R Z6858 u68 68) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z164,Z3725,Z7006,Z164⟩,⟨(R u24 Z1078 24),(R (R Z4775 u72 72) u102 102),(R Z7662 u108 108),(R u24 Z1078 24)⟩,⟨Z2001,(R Z5377 u86 86),Z2001,Z2001⟩,⟨Z2695,(R Z6027 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z450 65),(R Z3992 u72 72),Z7124,(R u65 Z450 65)⟩,⟨Z1297,(R (R Z4869 u72 72) u102 102),(R Z7808 u108 108),Z1297⟩,⟨Z2143,(R Z5532 u90 90),Z2143,Z2143⟩,⟨Z2983,Z6579,Z2983,Z2983⟩⟩,⟨⟨Z703,(R Z4292 u86 86),Z7245,Z703⟩,⟨Z1502,(R Z5139 u102 102),Z1502,Z1502⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z5724 u102 102),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨(R u63 Z3239 63),(R Z6761 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z4564,(R Z7429 u108 108),(R (R Z912 u86 86) u90 90)⟩,⟨Z1817,Z5270,Z1817,Z1817⟩,⟨(R u113 Z2527 113),(R Z5804 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,Z6886,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z6917,(R u1 Z12 1)⟩,⟨Z970,Z4636,(R Z7481 u108 108),Z970⟩,⟨Z1837,Z5312,Z1837,Z1837⟩,⟨(R u49 Z2548 49),Z5832,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z262,Z3793,(R Z7029 u108 108),Z262⟩,⟨(R u24 Z1130 24),(R (R Z4797 u72 72) u86 86),Z7699,(R u24 Z1130 24)⟩,⟨Z2039,(R Z5405 u86 86),Z2039,Z2039⟩,⟨Z2769,Z6147,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z525 15),Z4132,Z7172,(R u15 Z525 15)⟩,⟨Z1369,(R Z4890 u72 72),Z7842,Z1369⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5573 u90 90),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u63 Z3037 63),Z6659,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z723,Z4352,Z7282,Z723⟩,⟨Z1530,Z5179,Z1530,Z1530⟩,⟨Z2366,(R Z5755 u102 102),Z2366,Z2366⟩,⟨Z3322,(R Z6791 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z6960,(R u1 Z36 1)⟩,⟨(R u24 Z987 24),Z4696,Z7597,(R u24 Z987 24)⟩,⟨Z1911,(R (R Z5336 u86 86) u90 90),Z1911,Z1911⟩,⟨(R u49 Z2610 49),Z5855,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,Z7052,(R u15 Z309 15)⟩,⟨(R u24 Z1193 24),(R (R Z4822 u72 72) u90 90),Z7722,(R u24 Z1193 24)⟩,⟨Z2061,Z5440,Z2061,Z2061⟩,⟨(R u63 Z2815 63),Z6283,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4190 u86 86),(R Z7197 u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1407,Z5070,Z1407,Z1407⟩,⟨Z2243,Z5653,Z2243,Z2243⟩,⟨(R u63 Z3127 63),(R Z6715 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4420 u90 90),Z7329,(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5204 u86 86),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R Z2396 u102 102),Z5774,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3395,(R Z6831 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z6984,(R u1 Z91 1)⟩,⟨Z1046,(R Z4762 u72 72),(R Z7638 u108 108),Z1046⟩,⟨(R u34 Z1935 34),(R (R Z5364 u86 86) u102 102),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2673,(R Z5963 u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7106,(R u1 Z414 1)⟩,⟨Z1274,(R Z4857 u72 72),(R Z7777 u108 108),Z1274⟩,⟨Z2112,Z5503,Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z6483,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4258 u86 86) u90 90),Z7231,(R u79 Z660 79)⟩,⟨Z1470,(R Z5087 u86 86),Z1470,Z1470⟩,⟨Z2295,Z5711,Z2295,Z2295⟩,⟨(R u128 Z3215 128),(R (R Z6743 u68 68) u108 108),(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4508,(R Z7390 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u33 33),Z5243,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2495,(R Z5792 u102 102),Z2495,Z2495⟩,⟨Z3467,(R (R Z6869 u68 68) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z194,Z3733,Z7010,Z194⟩,⟨Z1082,(R Z4781 u72 72),(R Z7668 u108 108),Z1082⟩,⟨Z2010,(R Z5381 u86 86),Z2010,Z2010⟩,⟨Z2699,Z6043,Z2699,Z2699⟩⟩,⟨⟨Z478,(R Z4006 u72 72),Z7137,Z478⟩,⟨Z1301,(R (R Z4873 u72 72) u102 102),Z7812,Z1301⟩,⟨(R u34 Z2147 34),(R Z5540 u90 90),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z2989,Z6599,Z2989,Z2989⟩⟩,⟨⟨Z707,(R Z4301 u86 86),Z7258,Z707⟩,⟨Z1506,Z5147,Z1506,Z1506⟩,⟨Z2350,Z5732,Z2350,Z2350⟩,⟨(R u63 Z3244 63),(R Z6766 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z922,Z4580,Z7437,Z922⟩,⟨(R u34 Z1821 34),Z5274,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2531 113),(R Z5808 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z6930,(R u65 Z21 65)⟩,⟨Z974,Z4656,Z7569,Z974⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5318 u86 86) u102 102),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u113 Z2568 113),Z5836,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z270,Z3810,Z7034,Z270⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z4802 u72 72),Z7706,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2043,(R Z5411 u86 86),Z2043,Z2043⟩,⟨Z2777,Z6163,Z2777,Z2777⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4146,Z7180,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1388 u95 95),(R Z4894 u72 72),(R Z7847 u108 108),(R Z1388 u95 95)⟩,⟨Z2192,(R Z5585 u90 90),Z2192,Z2192⟩,⟨Z3087,Z6671,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z731 15),Z4364,(R Z7286 u108 108),(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),Z5189,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2370,(R Z5760 u102 102),Z2370,Z2370⟩,⟨Z3341,(R Z6812 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z6970,(R u1 Z40 1)⟩,⟨Z998,Z4712,Z7606,Z998⟩,⟨(R Z1918 u102 102),(R Z5341 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2647,Z5859,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z340 79),Z3859,Z7071,(R u79 Z340 79)⟩,⟨(R u24 Z1197 24),(R Z4827 u72 72),(R Z7726 u108 108),(R u24 Z1197 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5457,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2860,Z6323,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z621 15),(R Z4200 u90 90),Z7215,(R u15 Z621 15)⟩,⟨Z1425,(R Z5075 u86 86),Z1425,Z1425⟩,⟨Z2248,Z5665,Z2248,Z2248⟩,⟨Z3182,(R Z6722 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z766 15),Z4452,(R Z7338 u108 108),(R u15 Z766 15)⟩,⟨(R u34 Z1723 34),Z5211,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2400 u102 102),Z5778,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3415,(R Z6835 u68 68),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,Z6988,(R u65 Z126 65)⟩,⟨Z1065,(R Z4767 u72 72),Z7642,Z1065⟩,⟨(R u34 Z1941 34),(R Z5368 u86 86),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2685,(R Z5995 u68 68),Z2685,Z2685⟩⟩,⟨⟨Z429,Z3885,(R Z7113 u108 108),Z429⟩,⟨(R Z1286 u90 90),(R Z4861 u72 72),(R Z7788 u108 108),(R Z1286 u90 90)⟩,⟨Z2133,Z5507,Z2133,Z2133⟩,⟨(R u113 Z2947 113),Z6503,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z688,(R Z4268 u86 86),Z7236,Z688⟩,⟨Z1490,(R Z5103 u90 90),Z1490,Z1490⟩,⟨Z2319,Z5715,Z2319,Z2319⟩,⟨(R u128 Z3219 128),(R Z6749 u68 68),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z864,Z4536,Z7396,Z864⟩,⟨Z1798,Z5258,Z1798,Z1798⟩,⟨(R u49 Z2511 49),(R Z5796 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3493,(R (R Z6876 u68 68) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3742,Z7014,(R u65 Z221 65)⟩,⟨Z1086,(R (R (R Z4785 u72 72) u86 86) u90 90),(R Z7673 u108 108),Z1086⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z5386 u86 86) u102 102),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u49 Z2707 49),Z6067,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4020 u72 72),Z7149,(R Z483 u12 12)⟩,⟨Z1305,(R Z4878 u72 72),(R Z7823 u108 108),Z1305⟩,⟨(R u34 Z2151 34),(R Z5545 u90 90),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2997,Z6615,Z2997,Z2997⟩⟩,⟨⟨Z711,(R Z4310 u86 86),Z7263,Z711⟩,⟨Z1510,(R Z5158 u102 102),Z1510,Z1510⟩,⟨Z2354,Z5738,Z2354,Z2354⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z6772 u68 68),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z948,(R Z4596 u102 102),Z7442,Z948⟩,⟨Z1825,Z5292,Z1825,Z1825⟩,⟨(R u113 Z2535 113),(R Z5812 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3574,Z6900,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z6937,(R u65 Z25 65)⟩,⟨Z978,Z4672,Z7576,Z978⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R Z5327 u86 86) u90 90),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2574 113),Z5843,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3826,Z7041,(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1185 24),(R Z4807 u72 72),Z7710,(R u24 Z1185 24)⟩,⟨Z2047,(R Z5415 u86 86),Z2047,Z2047⟩,⟨Z2790,Z6207,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z555 79),Z4160,Z7185,(R u79 Z555 79)⟩,⟨Z1394,(R Z4899 u72 72),Z7852,Z1394⟩,⟨Z2212,Z5606,Z2212,Z2212⟩,⟨(R Z3094 u64 64),(R Z6687 u108 108),(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4384 u90 90),Z7290,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5196 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2380,Z5764,Z2380,Z2380⟩,⟨Z3353,(R Z6818 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3675,Z6975,(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4728,(R Z7625 u108 108),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1923,(R Z5349 u86 86),Z1923,Z1923⟩,⟨Z2664,Z5864,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z346 79),Z3864,Z7095,(R u79 Z346 79)⟩,⟨(R u24 Z1201 24),(R Z4838 u72 72),Z7730,(R u24 Z1201 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5462,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u24 Z2878 24),Z6423,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z634 15),Z4228,Z7221,(R u15 Z634 15)⟩,⟨(R u76 Z1430 76),(R (R Z5079 u86 86) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2256,(R Z5678 u102 102),Z2256,Z2256⟩,⟨Z3197,(R Z6729 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z787 79),Z4470,Z7350,(R u79 Z787 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5222 u90 90),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5783,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R Z6849 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7001,(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R Z4771 u72 72),Z7657,(R Z1072 u86 86)⟩,⟨Z1977,(R Z5372 u86 86),Z1977,Z1977⟩,⟨Z2691,(R (R Z6011 u68 68) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z441 65),(R Z3984 u72 72),Z7120,(R u65 Z441 65)⟩,⟨Z1293,(R Z4865 u72 72),Z7801,Z1293⟩,⟨(R u34 Z2138 34),(R Z5521 u90 90),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2972,Z6527,Z2972,Z2972⟩⟩,⟨⟨Z695,(R Z4276 u86 86),Z7241,Z695⟩,⟨(R (R Z1497 u95 95) u125 125),Z5127,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2339,(R Z5719 u102 102),Z2339,Z2339⟩,⟨Z3223,(R Z6755 u68 68),Z3223,Z3223⟩⟩,⟨⟨Z887,Z4550,Z7422,Z887⟩,⟨Z1812,Z5264,Z1812,Z1812⟩,⟨(R u49 Z2520 49),(R Z5800 u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3505,(R Z6881 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3758,Z7018,(R u65 Z232 65)⟩,⟨(R u24 Z1090 24),(R (R Z4789 u72 72) u86 86),(R Z7679 u108 108),(R u24 Z1090 24)⟩,⟨Z2031,(R Z5393 u86 86),Z2031,Z2031⟩,⟨(R u113 Z2732 113),(R Z6083 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4036 u72 72),Z7159,(R u76 Z489 76)⟩,⟨Z1309,(R Z4882 u72 72),Z7828,Z1309⟩,⟨Z2155,(R (R Z5555 u90 90) u102 102),Z2155,Z2155⟩,⟨(R Z3013 u90 90),Z6627,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z715,Z4318,Z7269,Z715⟩,⟨Z1514,(R Z5163 u102 102),Z1514,Z1514⟩,⟨Z2358,Z5743,Z2358,Z2358⟩,⟨(R u128 (R u127 Z3297 127) 128),(R Z6776 u68 68),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z952,(R Z4606 u102 102),Z7458,Z952⟩,⟨(R u34 Z1829 34),Z5297,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2540 113),Z5817,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3579,Z6908,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z6914,(R u1 Z5 1)⟩,⟨Z966,Z4624,Z7471,Z966⟩,⟨(R u34 Z1834 34),Z5309,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2545 49),Z5825,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z244,Z3763,Z7026,Z244⟩,⟨Z1095,(R (R Z4794 u72 72) u86 86),Z7687,Z1095⟩,⟨Z2036,(R Z5401 u86 86),Z2036,Z2036⟩,⟨Z2765,Z6135,Z2765,Z2765⟩⟩,⟨⟨(R Z510 u90 90),Z4124,(R Z7166 u108 108),(R Z510 u90 90)⟩,⟨Z1363,(R Z4887 u72 72),Z7837,Z1363⟩,⟨Z2181,(R Z5566 u90 90),Z2181,Z2181⟩,⟨(R u63 Z3024 63),Z6647,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z720,(R Z4336 u102 102),Z7277,Z720⟩,⟨Z1519,Z5173,Z1519,Z1519⟩,⟨Z2363,Z5752,Z2363,Z2363⟩,⟨Z3317,(R Z6786 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z6944,(R u65 Z32 65)⟩,⟨Z984,Z4684,Z7584,Z984⟩,⟨(R Z1894 u33 33),(R (R Z5333 u86 86) u90 90),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2596 49),Z5851,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3837,(R Z7048 u108 108),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R (R Z4813 u72 72) u90 90),Z7717,(R u24 Z1190 24)⟩,⟨Z2052,(R Z5428 u90 90),Z2052,Z2052⟩,⟨(R (R Z2804 u86 86) u102 102),Z6227,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4180,Z7194,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1401,(R Z5057 u86 86),Z1401,Z1401⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z5636,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3112,Z6707,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z747 79),(R Z4404 u90 90),Z7305,(R u79 Z747 79)⟩,⟨(R u24 Z1617 24),(R Z5201 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2390,Z5771,Z2390,Z2390⟩,⟨Z3375,(R Z6827 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3686,Z6980,(R (R Z87 u68 68) u98 98)⟩,⟨Z1023,(R Z4757 u72 72),Z7635,Z1023⟩,⟨(R u34 Z1931 34),(R Z5360 u86 86),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2670,Z5872,Z2670,Z2670⟩⟩,⟨⟨(R u24 Z369 24),Z3875,(R Z7102 u108 108),(R u24 Z369 24)⟩,⟨Z1259,(R Z4853 u72 72),Z7774,Z1259⟩,⟨(R Z2108 u33 33),(R Z5477 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u128 Z2902 128),Z6471,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u79 Z656 79),Z4252,Z7226,(R u79 Z656 79)⟩,⟨Z1447,(R Z5084 u86 86),Z1447,Z1447⟩,⟨(R Z2266 u12 12),(R Z5708 u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3202,(R Z6736 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4492,(R Z7378 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R Z5234 u90 90),Z1783,Z1783⟩,⟨(R Z2478 u64 64),(R Z5789 u102 102),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3460,(R Z6860 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3726,Z7007,(R Z165 u12 12)⟩,⟨(R u24 Z1079 24),(R Z4776 u72 72),Z7663,(R u24 Z1079 24)⟩,⟨Z2002,(R Z5378 u86 86),Z2002,Z2002⟩,⟨Z2696,Z6031,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3996 u72 72) u90 90),Z7125,(R u65 Z452 65)⟩,⟨Z1298,(R (R Z4870 u72 72) u102 102),(R Z7809 u108 108),Z1298⟩,⟨(R u34 Z2144 34),(R (R Z5533 u90 90) u102 102),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2984,(R Z6583 u108 108),Z2984,Z2984⟩⟩,⟨⟨Z704,(R Z4296 u86 86),Z7246,Z704⟩,⟨Z1503,Z5144,Z1503,Z1503⟩,⟨(R (R Z2347 u111 111) u125 125),Z5727,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨(R u63 Z3240 63),(R Z6762 u68 68),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z914 u90 90),Z4568,Z7432,(R Z914 u90 90)⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R u113 Z2528 113),(R Z5805 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,Z6889,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3615,Z6921,(R (R u1 Z18 1) u33 33)⟩,⟨(R u24 Z971 24),Z4640,Z7486,(R u24 Z971 24)⟩,⟨Z1838,(R (R Z5313 u86 86) u90 90),Z1838,Z1838⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5833,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨Z263,Z3794,(R Z7030 u108 108),Z263⟩,⟨Z1167,(R (R Z4798 u72 72) u86 86),(R Z7700 u108 108),Z1167⟩,⟨Z2040,(R Z5406 u86 86),Z2040,Z2040⟩,⟨Z2773,(R Z6151 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u15 Z531 15),(R Z4136 u90 90),Z7175,(R u15 Z531 15)⟩,⟨Z1370,(R Z4891 u72 72),(R Z7844 u108 108),Z1370⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5577 u90 90),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3071,Z6663,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z726 15),Z4356,(R Z7283 u108 108),(R u15 Z726 15)⟩,⟨Z1536,Z5183,Z1536,Z1536⟩,⟨Z2367,(R Z5756 u102 102),Z2367,Z2367⟩,⟨Z3324,(R Z6806 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z6962,(R u1 Z37 1)⟩,⟨(R u24 Z988 24),Z4700,Z7599,(R u24 Z988 24)⟩,⟨Z1912,(R (R Z5337 u86 86) u90 90),Z1912,Z1912⟩,⟨(R u113 Z2623 113),Z5856,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3848,Z7057,(R u15 Z315 15)⟩,⟨(R u24 Z1194 24),(R (R Z4823 u72 72) u90 90),(R Z7723 u108 108),(R u24 Z1194 24)⟩,⟨Z2062,Z5450,Z2062,Z2062⟩,⟨(R u63 Z2824 63),Z6291,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4192 u86 86),Z7199,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1409,Z5072,Z1409,Z1409⟩,⟨Z2244,(R Z5654 u102 102),Z2244,Z2244⟩,⟨(R u63 Z3128 63),(R Z6716 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4436 u102 102),Z7331,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5205 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2397,Z5775,Z2397,Z2397⟩,⟨Z3403,(R Z6832 u68 68),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z6985,(R u1 Z92 1)⟩,⟨Z1048,(R Z4764 u72 72),Z7639,Z1048⟩,⟨(R u34 Z1936 34),(R Z5365 u86 86),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2679,(R Z5971 u68 68),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z415 1),Z3880,Z7107,(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),(R Z4858 u72 72),Z7778,(R Z1282 u90 90)⟩,⟨Z2113,Z5504,Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z6487,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z669,(R (R Z4260 u86 86) u90 90),Z7232,Z669⟩,⟨Z1471,Z5091,Z1471,Z1471⟩,⟨Z2300,Z5712,Z2300,Z2300⟩,⟨(R u128 Z3216 128),(R Z6745 u68 68),(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4520 u102 102),Z7392,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u33 33),Z5245,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z5793 u102 102),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3488,(R Z6870 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3735,(R Z7011 u108 108),(R u1 Z200 1)⟩,⟨Z1083,(R Z4782 u72 72),Z7669,Z1083⟩,⟨Z2016,(R (R Z5382 u86 86) u102 102),Z2016,Z2016⟩,⟨Z2700,Z6055,Z2700,Z2700⟩⟩,⟨⟨(R Z480 u12 12),(R Z4008 u72 72),(R Z7140 u108 108),(R Z480 u12 12)⟩,⟨Z1302,(R (R Z4875 u72 72) u102 102),Z7813,Z1302⟩,⟨Z2148,(R Z5541 u90 90),Z2148,Z2148⟩,⟨Z2990,Z6603,Z2990,Z2990⟩⟩,⟨⟨Z708,(R Z4302 u86 86),Z7259,Z708⟩,⟨Z1507,(R Z5148 u102 102),Z1507,Z1507⟩,⟨Z2351,Z5734,Z2351,Z2351⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z6767 u68 68),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z940,Z4584,Z7438,Z940⟩,⟨(R u34 Z1822 34),Z5275,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2532 113),(R Z5809 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z6931,(R u65 Z22 65)⟩,⟨(R u24 Z975 24),Z4660,Z7570,(R u24 Z975 24)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5323 u86 86),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2569 113),Z5839,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z271,Z3813,Z7035,Z271⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z4803 u72 72),(R Z7707 u108 108),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2044,(R Z5412 u86 86),Z2044,Z2044⟩,⟨Z2778,Z6167,Z2778,Z2778⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4148,Z7181,(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z4895 u72 72),(R Z7848 u108 108),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2193,Z5598,Z2193,Z2193⟩,⟨Z3091,(R Z6675 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z732 15),Z4366,Z7287,(R u15 Z732 15)⟩,⟨(R Z1550 u86 86),(R Z5193 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2375,Z5761,Z2375,Z2375⟩,⟨Z3345,(R (R Z6813 u68 68) u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z6971,(R u1 Z41 1)⟩,⟨Z1000,Z4716,Z7611,Z1000⟩,⟨(R Z1919 u102 102),(R Z5342 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2655,Z5860,Z2655,Z2655⟩⟩,⟨⟨(R u79 Z341 79),Z3860,Z7073,(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),(R Z4828 u72 72),Z7727,(R u24 Z1198 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5458,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2871,Z6327,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z622 15),Z4204,Z7216,(R u15 Z622 15)⟩,⟨(R u76 Z1426 76),(R Z5076 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2250,(R Z5673 u102 102),Z2250,Z2250⟩,⟨Z3194,(R Z6724 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z767 15),Z4456,Z7339,(R u15 Z767 15)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5212,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5779,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,(R Z6836 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z6989,(R u65 Z127 65)⟩,⟨Z1069,(R (R Z4768 u72 72) u86 86),Z7652,Z1069⟩,⟨(R u34 Z1942 34),(R Z5369 u86 86),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2686,(R Z5999 u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z434 65),Z3886,Z7116,(R u65 Z434 65)⟩,⟨Z1289,(R Z4862 u72 72),(R Z7789 u108 108),Z1289⟩,⟨Z2134,(R Z5510 u90 90),Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6507,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z689,(R Z4270 u86 86),Z7237,Z689⟩,⟨(R Z1494 u95 95),(R Z5104 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2326,Z5716,Z2326,Z2326⟩,⟨Z3220,(R Z6751 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z875,Z4540,Z7397,Z875⟩,⟨Z1799,(R Z5259 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2514 49),(R Z5797 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,(R (R Z6877 u68 68) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3745,Z7015,(R u65 Z225 65)⟩,⟨(R u24 Z1087 24),(R (R Z4786 u72 72) u86 86),Z7674,(R u24 Z1087 24)⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R Z5387 u86 86) u102 102),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u49 Z2712 49),Z6071,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z484,(R Z4024 u72 72),Z7151,Z484⟩,⟨Z1306,(R Z4879 u72 72),(R Z7824 u108 108),Z1306⟩,⟨Z2152,(R Z5550 u90 90),Z2152,Z2152⟩,⟨Z3003,Z6619,Z3003,Z3003⟩⟩,⟨⟨Z712,(R Z4312 u86 86),Z7264,Z712⟩,⟨Z1511,(R Z5159 u102 102),Z1511,Z1511⟩,⟨Z2355,Z5739,Z2355,Z2355⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z6773 u68 68),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z949,(R Z4598 u102 102),Z7443,Z949⟩,⟨Z1826,Z5294,Z1826,Z1826⟩,⟨(R u113 Z2536 113),(R Z5813 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z6902,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z6939,(R u65 Z27 65)⟩,⟨Z980,Z4676,Z7577,Z980⟩,⟨Z1871,(R (R Z5328 u86 86) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2576 113),Z5847,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3827,Z7042,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1186 24),(R Z4809 u72 72),Z7711,(R u24 Z1186 24)⟩,⟨Z2048,(R Z5416 u86 86),Z2048,Z2048⟩,⟨(R Z2800 u102 102),Z6211,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z556 79),Z4164,Z7186,(R u79 Z556 79)⟩,⟨Z1395,(R Z4900 u72 72),Z1395,Z1395⟩,⟨Z2214,Z5610,Z2214,Z2214⟩,⟨(R Z3096 u64 64),Z6691,(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4388 u90 90) u102 102),Z7291,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5197 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,Z5765,Z2381,Z2381⟩,⟨Z3355,(R Z6820 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3680,Z6976,(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4732,(R Z7626 u108 108),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u34 Z1925 34),(R Z5350 u86 86),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2665,Z5865,Z2665,Z2665⟩⟩,⟨⟨(R Z349 u72 72),Z3866,Z7096,(R Z349 u72 72)⟩,⟨(R u24 Z1202 24),(R Z4847 u72 72),Z7731,(R u24 Z1202 24)⟩,⟨Z2083,Z5463,Z2083,Z2083⟩,⟨(R Z2880 u64 64),(R Z6431 u108 108),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z645 79),Z4232,(R Z7222 u108 108),(R u79 Z645 79)⟩,⟨(R u76 Z1437 76),(R Z5080 u86 86),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2259,Z5683,Z2259,Z2259⟩,⟨(R Z3198 u64 64),(R Z6730 u68 68),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u79 Z788 79),Z4472,Z7351,(R u79 Z788 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5224 u90 90),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2454,Z5784,Z2454,Z2454⟩,⟨Z3452,(R (R Z6851 u68 68) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3718,Z7002,Z160⟩,⟨(R Z1074 u86 86),(R Z4772 u72 72),Z7658,(R Z1074 u86 86)⟩,⟨Z1978,(R (R Z5373 u86 86) u102 102),Z1978,Z1978⟩,⟨Z2692,(R Z6015 u68 68),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3986 u72 72) u86 86),Z7121,(R u65 Z446 65)⟩,⟨Z1294,(R Z4866 u72 72),(R Z7803 u108 108),Z1294⟩,⟨Z2139,(R (R Z5523 u90 90) u102 102),Z2139,Z2139⟩,⟨Z2977,Z6531,Z2977,Z2977⟩⟩,⟨⟨Z696,(R (R Z4280 u86 86) u102 102),Z7242,Z696⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5129 u102 102),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z5721 u102 102),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨(R Z3228 u125 125),(R Z6757 u68 68),(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z888,Z4552,Z7423,Z888⟩,⟨Z1813,Z5265,Z1813,Z1813⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5801 u102 102),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3506,(R Z6882 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,Z7019,(R u65 Z233 65)⟩,⟨(R u24 Z1091 24),(R (R (R Z4790 u72 72) u86 86) u102 102),(R Z7680 u108 108),(R u24 Z1091 24)⟩,⟨Z2032,(R Z5394 u86 86),Z2032,Z2032⟩,⟨(R u113 Z2733 113),Z6087,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4038 u72 72),Z7161,(R u76 Z496 76)⟩,⟨Z1310,(R Z4883 u72 72),Z7831,Z1310⟩,⟨(R u34 Z2156 34),(R (R Z5556 u90 90) u102 102),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3014 u90 90),Z6631,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z716,Z4322,Z7270,Z716⟩,⟨Z1515,(R Z5164 u102 102),Z1515,Z1515⟩,⟨Z2359,Z5744,Z2359,Z2359⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z6777 u68 68),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z960,(R Z4608 u102 102),Z7459,Z960⟩,⟨(R u34 Z1830 34),Z5299,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2541,Z5819,Z2541,Z2541⟩,⟨Z3585,Z6909,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z6915,(R u1 Z8 1)⟩,⟨Z967,Z4628,Z7472,Z967⟩,⟨Z1835,Z5310,Z1835,Z1835⟩,⟨(R u49 Z2546 49),Z5828,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z247,Z3764,(R Z7027 u108 108),Z247⟩,⟨Z1096,(R (R Z4795 u72 72) u86 86),Z7697,Z1096⟩,⟨Z2037,(R Z5402 u86 86),Z2037,Z2037⟩,⟨Z2767,Z6139,Z2767,Z2767⟩⟩,⟨⟨Z512,(R Z4126 u86 86),Z7169,Z512⟩,⟨Z1364,(R Z4888 u72 72),Z7839,Z1364⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5568 u90 90),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u63 Z3025 63),Z6651,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z721,Z4344,Z7279,Z721⟩,⟨Z1520,Z5174,Z1520,Z1520⟩,⟨Z2364,(R Z5753 u102 102),Z2364,Z2364⟩,⟨Z3318,(R (R Z6788 u68 68) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z6945,(R u65 Z34 65)⟩,⟨Z985,Z4688,Z7586,Z985⟩,⟨(R Z1896 u33 33),(R (R Z5334 u86 86) u90 90),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2597 49),Z5853,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3841,Z7050,Z300⟩,⟨(R u24 Z1191 24),(R (R Z4815 u72 72) u90 90),(R Z7718 u108 108),(R u24 Z1191 24)⟩,⟨Z2053,Z5432,Z2053,Z2053⟩,⟨(R (R Z2805 u86 86) u102 102),Z6231,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4184,Z7195,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1403,Z5062,Z1403,Z1403⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z5638,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨(R u128 Z3115 128),Z6711,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4408 u90 90),Z7320,(R u79 Z748 79)⟩,⟨(R Z1629 u64 64),(R Z5202 u86 86),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2393,Z5772,Z2393,Z2393⟩,⟨Z3378,(R Z6828 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z6981,Z88⟩,⟨Z1025,(R (R Z4759 u72 72) u102 102),Z7636,Z1025⟩,⟨Z1933,(R Z5362 u86 86),Z1933,Z1933⟩,⟨Z2671,(R Z5955 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u24 Z372 24),Z3876,Z7104,(R u24 Z372 24)⟩,⟨Z1260,(R Z4855 u72 72),Z7775,Z1260⟩,⟨(R Z2109 u33 33),Z5491,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z2908 u88 88) u119 119),(R Z6473 u108 108),(R (R Z2908 u88 88) u119 119),(R (R Z2908 u88 88) u119 119)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4254 u86 86),Z7227,(R u79 Z658 79)⟩,⟨Z1452,(R Z5085 u86 86),Z1452,Z1452⟩,⟨(R Z2267 u12 12),Z5709,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3203 u64 64),(R Z6737 u68 68),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4500,Z7384,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u33 33),Z5236,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2479 u64 64),(R Z5790 u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3462,(R (R Z6864 u68 68) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3729,Z7008,(R Z166 u12 12)⟩,⟨(R u24 Z1080 24),(R Z4778 u72 72),Z7665,(R u24 Z1080 24)⟩,⟨Z2004,(R Z5379 u86 86),Z2004,Z2004⟩,⟨Z2697,Z6035,Z2697,Z2697⟩⟩,⟨⟨Z455,(R Z4000 u72 72),Z7126,Z455⟩,⟨Z1299,(R (R Z4871 u72 72) u102 102),(R Z7810 u108 108),Z1299⟩,⟨(R u34 Z2145 34),(R Z5535 u90 90),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2986,Z6587,Z2986,Z2986⟩⟩,⟨⟨Z705,(R Z4298 u86 86),Z7247,Z705⟩,⟨Z1504,Z5145,Z1504,Z1504⟩,⟨Z2348,Z5728,Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z6763 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4572,Z7435,(R (R Z915 u86 86) u90 90)⟩,⟨(R u34 Z1819 34),Z5272,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2529 113),(R Z5806 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3546,Z6890,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z6925,(R u65 Z19 65)⟩,⟨Z972,Z4644,Z7488,Z972⟩,⟨Z1843,(R Z5316 u86 86),Z1843,Z1843⟩,⟨(R u49 Z2550 49),Z5834,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z267,Z3799,Z7032,Z267⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4799 u72 72) u90 90),Z7702,(R (R Z1176 u88 88) u95 95)⟩,⟨Z2041,(R Z5408 u86 86),Z2041,Z2041⟩,⟨Z2774,Z6155,Z2774,Z2774⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4140,Z7176,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1375,(R Z4892 u72 72),(R Z7845 u108 108),Z1375⟩,⟨Z2189,(R Z5581 u90 90),Z2189,Z2189⟩,⟨Z3085,Z6667,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z727 15),Z4360,(R Z7284 u108 108),(R u15 Z727 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5186,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2368,(R Z5757 u102 102),Z2368,Z2368⟩,⟨Z3326,(R Z6807 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,Z6964,(R u1 Z38 1)⟩,⟨(R u24 Z989 24),Z4704,(R Z7600 u108 108),(R u24 Z989 24)⟩,⟨Z1913,(R (R Z5338 u86 86) u90 90),Z1913,Z1913⟩,⟨(R u113 Z2624 113),Z5857,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3854,Z7065,(R u15 Z318 15)⟩,⟨(R u24 Z1195 24),(R (R Z4824 u72 72) u90 90),(R Z7724 u108 108),(R u24 Z1195 24)⟩,⟨Z2064,Z5454,Z2064,Z2064⟩,⟨(R u63 Z2826 63),Z6315,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4194,Z7200,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1412,(R Z5073 u86 86),Z1412,Z1412⟩,⟨Z2245,Z5656,Z2245,Z2245⟩,⟨(R u63 Z3140 63),(R Z6719 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4444,Z7335,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5206 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2398 u102 102),Z5776,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3412,(R Z6833 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,Z6986,(R u1 Z104 1)⟩,⟨Z1063,(R Z4765 u72 72),Z7640,Z1063⟩,⟨(R u34 Z1937 34),(R Z5366 u86 86),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2680,(R Z5979 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z424 1),Z3881,Z7109,(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R (R Z4859 u72 72) u102 102),(R Z7782 u108 108),(R Z1283 u90 90)⟩,⟨Z2115,Z5505,Z2115,Z2115⟩,⟨Z2935,Z6491,Z2935,Z2935⟩⟩,⟨⟨Z671,(R Z4264 u86 86),(R Z7233 u108 108),Z671⟩,⟨Z1478,(R Z5093 u102 102),Z1478,Z1478⟩,⟨Z2317,Z5713,Z2317,Z2317⟩,⟨(R u128 Z3217 128),(R Z6747 u68 68),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4524,Z7393,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1796,Z5248,Z1796,Z1796⟩,⟨(R u49 Z2509 49),(R Z5794 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z6873 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3739,Z7012,(R u1 Z201 1)⟩,⟨Z1084,(R Z4783 u72 72),Z7671,Z1084⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z5383 u86 86) u102 102),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u49 Z2701 49),Z6059,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4012 u72 72),Z7144,(R Z481 u12 12)⟩,⟨Z1303,(R Z4876 u72 72),Z7815,Z1303⟩,⟨Z2149,(R (R Z5542 u90 90) u102 102),Z2149,Z2149⟩,⟨Z2991,Z6607,Z2991,Z2991⟩⟩,⟨⟨Z709,(R Z4304 u86 86),(R Z7260 u108 108),Z709⟩,⟨Z1508,Z5156,Z1508,Z1508⟩,⟨Z2352,Z5735,Z2352,Z2352⟩,⟨(R u128 (R u127 Z3291 127) 128),(R Z6768 u68 68),(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨Z941,Z4588,(R Z7439 u108 108),Z941⟩,⟨Z1823,(R Z5277 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2533 113),(R Z5810 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3566,Z6895,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z6934,(R u65 Z23 65)⟩,⟨(R u24 Z976 24),Z4664,Z7572,(R u24 Z976 24)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5324 u86 86),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2571 113),Z5840,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z272,Z3816,Z7036,Z272⟩,⟨(R u24 Z1183 24),(R (R Z4804 u72 72) u102 102),Z7708,(R u24 Z1183 24)⟩,⟨Z2045,(R Z5413 u86 86),Z2045,Z2045⟩,⟨Z2779,Z6199,Z2779,Z2779⟩⟩,⟨⟨(R u79 Z550 79),Z4152,(R Z7183 u108 108),(R u79 Z550 79)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4897 u72 72),Z7850,(R (R Z1392 u95 95) u123 123)⟩,⟨Z2198,Z5601,Z2198,Z2198⟩,⟨(R Z3092 u64 64),(R Z6679 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4372 u90 90),Z7288,(R u15 Z733 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5194 u86 86) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2377,Z5762,Z2377,Z2377⟩,⟨Z3351,(R Z6815 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3670,Z6973,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1005,Z4720,Z7617,Z1005⟩,⟨(R Z1920 u102 102),(R (R Z5343 u86 86) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2656,Z5861,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z343 79),Z3861,Z7076,(R u79 Z343 79)⟩,⟨(R u24 Z1199 24),(R Z4835 u72 72),Z7728,(R u24 Z1199 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5460,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u24 Z2872 24),Z6343,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z630 15),Z4210,Z7218,(R u15 Z630 15)⟩,⟨Z1427,(R Z5077 u86 86),Z1427,Z1427⟩,⟨Z2253,(R Z5674 u102 102),Z2253,Z2253⟩,⟨Z3195,(R (R Z6726 u68 68) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z768 15),Z4464,(R Z7348 u108 108),(R u15 Z768 15)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5215,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5780,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R Z6837 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z6990,(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R Z4769 u72 72),Z7653,(R Z1070 u86 86)⟩,⟨(R u34 Z1943 34),(R Z5370 u86 86),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2689,(R Z6003 u68 68),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z437 65),(R Z3980 u72 72),Z7117,(R u65 Z437 65)⟩,⟨Z1290,(R Z4863 u72 72),(R Z7790 u108 108),Z1290⟩,⟨Z2135,(R Z5511 u90 90),Z2135,Z2135⟩,⟨(R (R Z2961 u123 123) u125 125),(R Z6515 u108 108),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨Z693,(R Z4272 u86 86),Z7239,Z693⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5106 u90 90) u102 102),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2328,(R Z5717 u102 102),Z2328,Z2328⟩,⟨Z3221,(R Z6752 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z885,Z4544,Z7411,Z885⟩,⟨Z1800,Z5261,Z1800,Z1800⟩,⟨(R u49 Z2515 49),(R Z5798 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,(R Z6878 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3746,Z7016,(R u65 Z226 65)⟩,⟨(R u24 Z1088 24),(R (R Z4787 u72 72) u86 86),Z7677,(R u24 Z1088 24)⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z5388 u86 86) u102 102),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u49 Z2717 49),Z6075,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4028 u72 72),Z7157,(R Z485 u12 12)⟩,⟨Z1307,(R Z4880 u72 72),(R Z7825 u108 108),Z1307⟩,⟨(R u34 Z2153 34),(R (R Z5552 u90 90) u102 102),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3008,Z6621,Z3008,Z3008⟩⟩,⟨⟨Z713,(R Z4314 u90 90),Z7266,Z713⟩,⟨Z1512,(R Z5160 u102 102),Z1512,Z1512⟩,⟨Z2356,Z5740,Z2356,Z2356⟩,⟨(R u128 (R u127 Z3295 127) 128),(R (R Z6774 u68 68) u108 108),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z950,(R Z4600 u102 102),Z7454,Z950⟩,⟨Z1827,Z5295,Z1827,Z1827⟩,⟨(R u113 Z2537 113),(R Z5814 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3577,Z6905,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z6940,(R u65 Z28 65)⟩,⟨(R u24 Z981 24),Z4678,Z7580,(R u24 Z981 24)⟩,⟨Z1873,(R (R Z5329 u86 86) u90 90),Z1873,Z1873⟩,⟨(R Z2593 u98 98),Z5848,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3829,Z7044,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1187 24),(R Z4810 u72 72),(R Z7713 u108 108),(R u24 Z1187 24)⟩,⟨Z2049,(R Z5417 u86 86),Z2049,Z2049⟩,⟨(R Z2801 u86 86),(R Z6215 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,Z7190,(R u79 Z557 79)⟩,⟨Z1396,(R Z4901 u72 72),Z1396,Z1396⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨(R Z3097 u64 64),Z6695,(R Z3097 u64 64),(R Z3097 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4392 u90 90),Z7292,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5198 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z5768,Z2384,Z2384⟩,⟨Z3357,(R Z6822 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R Z6977 u108 108),(R u65 Z66 65)⟩,⟨(R Z1020 u68 68),(R Z4751 u72 72),Z7629,(R Z1020 u68 68)⟩,⟨Z1928,(R Z5352 u86 86),Z1928,Z1928⟩,⟨Z2666,Z5866,Z2666,Z2666⟩⟩,⟨⟨Z360,Z3868,Z7098,Z360⟩,⟨(R u24 Z1205 24),(R Z4849 u72 72),Z7732,(R u24 Z1205 24)⟩,⟨Z2084,(R Z5464 u102 102),Z2084,Z2084⟩,⟨(R u128 Z2896 128),Z6435,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u79 Z646 79),Z4240,Z7223,(R u79 Z646 79)⟩,⟨(R u76 Z1439 76),(R Z5081 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2263,Z5693,Z2263,Z2263⟩,⟨(R Z3199 u64 64),(R Z6731 u68 68),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4476,Z7352,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,(R Z5225 u90 90),Z1765,Z1765⟩,⟨Z2465,Z5785,Z2465,Z2465⟩,⟨Z3454,(R Z6853 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3719,Z7003,(R Z162 u12 12)⟩,⟨Z1075,(R Z4773 u72 72),Z7659,Z1075⟩,⟨Z1990,(R Z5375 u86 86),Z1990,Z1990⟩,⟨Z2693,(R Z6019 u68 68),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3988 u72 72) u86 86),Z7122,(R u65 Z447 65)⟩,⟨Z1295,(R Z4867 u72 72),Z7806,Z1295⟩,⟨Z2140,(R Z5525 u90 90),Z2140,Z2140⟩,⟨Z2978,Z6571,Z2978,Z2978⟩⟩,⟨⟨Z697,(R Z4284 u86 86),(R Z7243 u108 108),Z697⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨(R Z2343 u111 111),(R Z5722 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3237 63),(R (R Z6759 u68 68) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z889,(R Z4556 u102 102),Z7425,Z889⟩,⟨Z1814,Z5266,Z1814,Z1814⟩,⟨(R u113 Z2525 113),(R Z5802 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,(R Z6883 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3760,Z7020,(R u65 Z237 65)⟩,⟨(R u24 Z1092 24),(R (R Z4791 u72 72) u86 86),(R Z7681 u108 108),(R u24 Z1092 24)⟩,⟨Z2033,(R Z5397 u86 86),Z2033,Z2033⟩,⟨(R u113 Z2745 113),Z6091,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4040 u72 72),Z7162,(R u76 Z498 76)⟩,⟨Z1311,(R Z4884 u72 72),(R Z7833 u108 108),Z1311⟩,⟨Z2168,(R (R Z5558 u90 90) u102 102),Z2168,Z2168⟩,⟨(R Z3015 u90 90),(R Z6635 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z717,Z4326,(R Z7273 u108 108),Z717⟩,⟨Z1516,Z5166,Z1516,Z1516⟩,⟨Z2360,Z5747,Z2360,Z2360⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z6778 u68 68),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨Z961,(R Z4612 u102 102),Z7460,Z961⟩,⟨(R u34 Z1831 34),Z5301,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2542 49),Z5820,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3589,Z6910,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36611 ok36611)
