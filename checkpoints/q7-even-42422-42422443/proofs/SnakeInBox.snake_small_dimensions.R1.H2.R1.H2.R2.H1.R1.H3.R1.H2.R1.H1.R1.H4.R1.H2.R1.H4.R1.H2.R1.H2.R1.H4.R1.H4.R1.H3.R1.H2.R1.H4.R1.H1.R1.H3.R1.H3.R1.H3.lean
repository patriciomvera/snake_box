import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 112160387203096) (lf 1564823) (lf 1564823)) (node (lf 59928551710789) (lf 1564680) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 7748434228663000907788) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 9298239962830412316700) (lf 16040452267) (lf 16040452267)) (node (lf 16443400341) (lf 122606955462698) (lf 16443400341) (lf 16443400341)) (node (lf 13724936101522781798452) (lf 9002857866071852417044) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 135252682399894) (lf 109963242962996) (lf 135252682399894) (lf 135252682399894)) (node (lf 68725987057755) (lf 1004418178778546244) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 129753781469226) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 95667175669776) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512800755778) (lf 123159932829786) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892547) (lf 97863514603528) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 891816087292264508) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 9150512885654113337368) (lf 15100813465) (lf 15100813465)) (node (lf 121509793849485) (lf 1004406080392364044) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 846753702739410956) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816619602099) (lf 13422362668) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 105015306289202) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 1062930883168501780) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399648939) (lf 113261912113206) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 14966997074) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180221) (lf 891810589734125618) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127537679366701088780) (lf 7527172381168909221904) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 9298140907827865796680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876165) (lf 891820483057057800) (lf 1876165) (lf 1876165)) (node (lf 3383707) (lf 9003074060844199149628) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 25841543503883) (lf 7527055294175667142684) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532717255) (lf 860280997248581652) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 115458116829196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3342701) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 981896874993221676) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430052505) (lf 107764957872184) (lf 14430052505) (lf 14430052505)) (node (lf 16577781943) (lf 1062952873400696870) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 13825064995) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 131953878499386) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053652125) (lf 1062972122370768988) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445872510601273245884) (lf 1098981670956531768) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719763613) (lf 9298275985030361579536) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729259987013) (lf 8265105228598277226574) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 1098999263142838280) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227925) (lf 1098986069003403332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205143287027277830) (lf 3359055) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944579064422538) (lf 7527172387765978988572) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14698602707) (lf 105013293416468) (lf 14698602707) (lf 14698602707)) (node (lf 16846332147) (lf 6936741465019331723284) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685058197) (lf 109962840309806) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608357357961242) (lf 1004413780195098684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 134148204068902) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 7526956208386795044880) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 117661435084876) (lf 516155) (lf 516155)) (node (lf 1585337444088922144) (lf 76972793364488) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 120953259130936) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 963853888912719896) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 9298276037806919712880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 9395552268) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 134154512400466) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548869) (lf 3506479) (lf 548869) (lf 548869)) (node (lf 8191210140627507527822) (lf 123155503644696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 122610311200776) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 846753699786588172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740152582149) (lf 3490139) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433745) (lf 819754091852234796) (lf 1433745) (lf 1433745)) (node (lf 2007237) (lf 1004411579963850794) (lf 2007237) (lf 2007237)) (node (lf 136905641320629) (lf 882786897804951572) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 119858847760436) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 1062972120760156228) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 11945836594) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 100065222246416) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 131956428636256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1089999768121016514) (lf 120952453529608) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1157563659344281824) (lf 115461338054716) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 9150593950447406153752) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 12818939916) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 7453367388276404027404) (lf 7584210991) (lf 7584210991))) (node (node (lf 7526974222789667537028) (lf 3260771) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133603213615283) (lf 14630469676) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430036119) (lf 882810542271004722) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 846774590507466790) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 13087653934) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393259) (lf 131953610063926) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766861) (lf 852063) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719037) (lf 129754318340146) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 8043699229632225706000) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 9150666034429723279432) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 107759119400968) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 7748542345840383574084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 4765048839) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 100066027552796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 999912930287337614) (lf 122605479067668) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662171752) (lf 134149814779916) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892722831) (lf 3408241) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 1008919572671741996) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040009) (lf 1564728) (lf 2040009) (lf 2040009)) (node (lf 70926621122617) (lf 107759119400998) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10268893319) (lf 14631329882) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810925) (lf 8855337977568157040698) (lf 68723570810925) (lf 68723570810925)) (node (lf 778331) (lf 1099008066416705644) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 107759119401016) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730829) (lf 8043483061248158040088) (lf 121508719730829) (lf 121508719730829)) (node (lf 1477237857281687620) (lf 8855446074954330406990) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13282196226605860044872) (lf 6567707499954620760076) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375385) (lf 13288407110) (lf 3375385) (lf 3375385)))) (node (node (node (lf 5033271307) (lf 3490127) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 9298059818845317169180) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 14965735462) (lf 14698569875) (lf 14698569875)) (node (lf 16577880243) (lf 801722104512135188) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 3506553) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 131953073193006) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 945860937725395004) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 882798990016839722) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598984) (lf 85771570872336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564855) (lf 136353133035596) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 882786895388639240) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 134148204068920) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 1116976278525018136) (lf 778255) (lf 778255)) (node (lf 113813212455051) (lf 122605478772744) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 1062926485121449996) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 15838576744) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 7896107267041817853976) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468941) (lf 134155384815624) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091597) (lf 945832893065134092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217805837) (lf 3293533) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107552912) (lf 1135006070465789996) (lf 16107552912) (lf 16107552912)) (node (lf 14832672917) (lf 14966669354) (lf 14832672917) (lf 14832672917)) (node (lf 139104933028069) (lf 115458653700116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182728842672787832836) (lf 9664225296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 138550545711156) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725718491165) (lf 1062972120894373958) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658288700) (lf 7453331380370105925682) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 112159850332176) (lf 51129237069845) (lf 51129237069845)) (node (lf 13758931077) (lf 138554572243056) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 891816085010481160) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 134153036005436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 1876101) (lf 9298275989428408090648) (lf 1876101) (lf 1876101)) (node (lf 1062962225558880396) (lf 1004418175020449804) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 8707745985290935238668) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095555379332) (lf 3211625) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133603213598867) (lf 16912449580) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843415) (lf 1004418177570586674) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 458790) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 13087719478) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 9298059833138968330294) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 16376127604) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527037) (lf 1062947375842918450) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186381) (lf 8043708236831480463376) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007486173319) (lf 8265123241897275113548) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 13556596744) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 115461874925636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3490121) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816082649227) (lf 112160655638556) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 8707854071681992327180) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706439) (lf 3506545) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 1117015860944044076) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101141145) (lf 122609640030264) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259417144) (lf 14093533222) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 16107044931) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 113263120072776) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827035) (lf 801717702841434120) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 990902974870536248) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 9297861658262689251352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490512069) (lf 9150593986731289870426) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 81373255860236) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 120959835799626) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 10403029131) (lf 10403029131)) (node (lf 11068532865973856059404) (lf 9298077833243826683932) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1810643) (lf 1564710) (lf 1810643) (lf 1810643)) (node (lf 9224480056519836713138) (lf 990873288056438804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 9150485876150976970798) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 1062954528037240892) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 7231970447087142141994) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 8264843985735028801552) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 123159127523406) (lf 581699) (lf 581699)) (node (lf 942187) (lf 311304) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 107764756545596) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 8043591147639215128600) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 122607492284424) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712141) (lf 7231889365801174908940) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326247) (lf 9003074078436385194076) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 10805813401) (lf 7600977376260437671960) (lf 10805813401) (lf 10805813401)) (node (lf 121509793849541) (lf 1004400582834143244) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080994218402152652) (lf 1098955282677432332) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 86321394720907) (lf 3440993) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878454323) (lf 1135007169977434156) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 105014769811498) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 134150351650836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182836931263069331460) (lf 13087473688) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 67623924949035) (lf 8265123228703135580212) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441746460) (lf 1062960575552520266) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 139105067245805) (lf 8707709977384637136946) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 123154966773776) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687899719) (lf 9298077857433082495048) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443613413) (lf 990895278289027080) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 8707854098070271393852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3227973) (lf 1155205) (lf 1155205)) (node (lf 10847144907794593103878) (lf 981870486713892892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1062954524816015372) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 111060070252556) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3342697) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376486105234) (lf 1117002666804314156) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 15101255881) (lf 1062972119552196658) (lf 15101255881) (lf 15101255881)) (node (lf 16712130743) (lf 12616957990) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 13423370312) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 109963645616186) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 115461539561554) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131196) (lf 945859281344233528) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638229) (lf 9150593946049359642640) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486430125394151096454) (lf 9150593979034708475980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 15838576648) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490065) (lf 134153572876356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266259726474) (lf 123155772080156) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512453668972421186) (lf 14966489108) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679251) (lf 9003074034455920082956) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 3228021) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460787) (lf 98967723868206) (lf 134702859460787) (lf 134702859460787)) (node (lf 1794139) (lf 129757338239032) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 16375513126) (lf 2056315) (lf 2056315))) (node (node (lf 7896026202252887867526) (lf 1135019264605519907) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138551150198964) (lf 131954818023496) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585337444088922204) (lf 891789696731021320) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105535) (lf 852024) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 10200907800) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 9298276025712291807322) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 801717702841647116) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 8707854105766852788298) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 9298140883638609985564) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832787653) (lf 122610311200806) (lf 14832787653) (lf 14832787653)) (node (lf 13724936103172250681444) (lf 103364025614356) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418967) (lf 9150512897748741242926) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029609626) (lf 13154902084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 107763548586026) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 900799095143497744) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 11408850952) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 8707746011679214305340) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 8043600154838469885976) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 122608163454984) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722466349) (lf 801717703244398604) (lf 62129722466349) (lf 62129722466349)) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 113259898847256) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 778248) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 8117369110137863028748) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 9298275991627431346204) (lf 16040452239) (lf 16040452239)) (node (lf 1810629) (lf 1004406082405629994) (lf 1810629) (lf 1810629)) (node (lf 13724936103172250566708) (lf 7305793440084505690132) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 112162266251316) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 1004423676336767044) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 134151828045866) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 6715425569931664982032) (lf 12550627475) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 131956025983066) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990891) (lf 103358120001544) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 9002902924058358759484) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597579) (lf 3326265) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 8265123213309972791320) (lf 15100813457) (lf 15100813457)) (node (lf 130305886871693) (lf 882810539720867852) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211051) (lf 8707709956493916209164) (lf 7584211051) (lf 7584211051))) (node (node (lf 112710479126669) (lf 3162467) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617462112403) (lf 13690830892) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134471) (lf 122607492333618) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040563618513076) (lf 93462246801446) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 360483) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 117659958689846) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 14764728412) (lf 14832853197) (lf 14832853197)) (node (lf 139105067049149) (lf 115460666966066) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 8265042144118633463824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 8855446071655795523656) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 13153894408) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 108864805060676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 58827831877675) (lf 98966515908636) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813078204559) (lf 1004396185324437524) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 120955675049996) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3211631) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 1008918473160097836) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843401) (lf 122608700391480) (lf 1843401) (lf 1843401)) (node (lf 16577650871) (lf 1098981670956531750) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 13825065027) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811278492) (lf 1099000919389798492) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056891) (lf 909834881834975288) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 702645107706527768) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 8265123242996786741326) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 129749620686856) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277077) (lf 111063962566726) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143287027277828) (lf 3408207) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538124898317) (lf 8043681221830785957916) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309215443) (lf 1062954525352886292) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 93468420816916) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784712) (lf 3408249) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443220149) (lf 112161863598126) (lf 16443220149) (lf 16443220149)) (node (lf 104576584825608357357895706) (lf 12819333180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266875) (lf 1099008059235991590) (lf 8255266875) (lf 8255266875))) (node (node (lf 31338296188937) (lf 8855121781696298680336) (lf 31338296188937) (lf 31338296188937)) (node (lf 516151) (lf 119860458373196) (lf 516151) (lf 516151)) (node (lf 15101304993) (lf 1062926485121237000) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 1062970465587003448) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 981868287690637336) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 105012755791880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 945832893064986636) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 14764802140) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3162419) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (node (lf 59929625468997) (lf 129755190755336) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 882782497342423052) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957921293) (lf 3178845) (lf 24740957921293) (lf 24740957921293)) (node (lf 1974447) (lf 12080021548) (lf 1974447) (lf 1974447)) (node (lf 1613973) (lf 1004413778987139114) (lf 1613973) (lf 1613973)) (node (lf 16980549875) (lf 108861583835156) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496403) (lf 3539327) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405154423445291032) (lf 123157382692916) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 68725987057741) (lf 1098986074036666436) (lf 68725987057741) (lf 68725987057741)) (node (lf 68726792364093) (lf 945853783786061874) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 102264245534736) (lf 14698373275) (lf 14698373275)) (node (lf 13758963909) (lf 136354475212896) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 129749620293640) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 120958896275516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 9298167903037351002136) (lf 417827) (lf 417827)) (node (lf 130306960629901) (lf 9396019212) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 107761535320076) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816619585683) (lf 15033172012) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650839) (lf 1004410480989077554) (lf 16577650839) (lf 16577650839)) (node (lf 8121147447) (lf 11945787430) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537345173) (lf 12080021539) (lf 10537345173) (lf 10537345173)) (node (lf 102816351084699) (lf 136351656640566) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733389981) (lf 1826920) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224653533) (lf 134152364916786) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 8265060158517142978576) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007083520135) (lf 9298239987019668127816) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 1062957271447273480) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 8117477227315245695044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 102265050841116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998050958) (lf 860290892853379092) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 945832894541742092) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222795) (lf 3441009) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 1008926169741606956) (lf 33538930286613) (lf 33538930286613)) (node (lf 1646745) (lf 778296) (lf 1646745) (lf 1646745)) (node (lf 66528306077753) (lf 13288128550) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 15033172035) (lf 12282175639) (lf 12282175639)) (node (lf 68723570810909) (lf 9150485882748046737466) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 666609712007053320) (lf 778327) (lf 778327)) (node (lf 974959) (lf 1062957271447273528) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 8264843990133075312664) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477220814650114056) (lf 9298167932724164952142) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13282196226605860028488) (lf 666609714423037964) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424537) (lf 129755660517446) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2885804043) (lf 3539279) (lf 2885804043) (lf 2885804043)) (node (lf 1351112876580225036) (lf 8043699236229295472668) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16309182611) (lf 122608700391462) (lf 16309182611) (lf 16309182611)) (node (lf 16846315731) (lf 8707664924895688933396) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170764) (lf 3539321) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772796967) (lf 136351119769646) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1004418178241675324) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 11408965674) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 7379400270195359711248) (lf 10268893333) (lf 10268893333)) (node (lf 1564847) (lf 138552156323916) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 891794094777597960) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1099008059235991608) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 1134990677302935576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314784459) (lf 14965587976) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 1098955282677284876) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 16375513192) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 8265042148516679974936) (lf 2214797329) (lf 2214797329)) (node (lf 12249124496039062568972) (lf 860268902083624972) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127590605) (lf 990868890009927692) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 837769590141796396) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 945860936517435434) (lf 16443482261) (lf 16443482261)) (node (lf 16980582645) (lf 120956211920916) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931263069331474) (lf 13087408144) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1405189058262892568) (lf 7600959377255090946100) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 12839492374438441861196) (lf 13556768842) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672121417788) (lf 103366038880306) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025421) (lf 113259361976336) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 138555109113976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 909830483788398600) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 8117513251714218213436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 15302295684) (lf 10469343260) (lf 15302295684) (lf 15302295684)) (node (lf 1062970472097464460) (lf 1004423672578670604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 9002893890470824935436) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 837769598330101906) (lf 918844280247222316) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1761481) (lf 1004423675128807474) (lf 1761481) (lf 1761481)) (node (lf 16712130803) (lf 120952453529638) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626117) (lf 13087752250) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150620029082) (lf 9150503894947532996662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 16375513183) (lf 15101304989) (lf 15101304989)) (node (lf 139104664395965) (lf 882808885621522488) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 8265069165716397735952) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023044231) (lf 9150566957436944203852) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 14093533192) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 120959433146436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338247) (lf 3162443) (lf 40133315338247) (lf 40133315338247)) (node (lf 129205167055019) (lf 113260167282716) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026216531) (lf 1004413777510744084) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952557) (lf 9003001976861882023948) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 3539313) (lf 13892968591) (lf 13892968591)) (node (lf 11363716799950966136852) (lf 1135030259721961516) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711950489) (lf 122610311200824) (lf 16711950489) (lf 16711950489)) (node (lf 16712130805) (lf 14764703782) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 117661166649416) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 76969572139016) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 1062960569982206008) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 783709901133545496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490503876) (lf 9298167939321234718810) (lf 13490503876) (lf 13490503876)) (node (lf 7315742763) (lf 666609717644263436) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 13556842570) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476770955) (lf 3277139) (lf 11476770955) (lf 11476770955)) (node (lf 1351139265865949196) (lf 8265123215508996046876) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1728709) (lf 778278) (lf 1728709) (lf 1728709)) (node (lf 2007157) (lf 81370840236052) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 7600977388355065577518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1062972120223285308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 103365502009386) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 9150287701274697891856) (lf 1946378259) (lf 1946378259)) (node (lf 614467) (lf 131955220676686) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 6979633160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 7748515319844572790844) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 6863008534118911098904) (lf 1564833) (lf 1564833)) (node (lf 8634058124478226456770) (lf 12818251784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722712109) (lf 93467883945996) (lf 62129722712109) (lf 62129722712109)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 8265060162915189489688) (lf 10805813393) (lf 10805813393)) (node (lf 130305886871749) (lf 105012756152332) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416012) (lf 7231970430594467725324) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112709673787531) (lf 3473761) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284424723) (lf 12482723884) (lf 32439284424723) (lf 32439284424723)) (node (lf 12617996332616565440534) (lf 1062954526829281322) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114357) (lf 945837292588253204) (lf 16712114357) (lf 16712114357))) (node (node (lf 86321931657363) (lf 1134990677302861848) (lf 86321931657363) (lf 86321931657363)) (node (lf 94902964506261946789871642) (lf 102266795671606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305051) (lf 1062972121162809418) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245789) (lf 7305793456577180106802) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 131951059927056) (lf 51131384569877) (lf 51131384569877)) (node (lf 47833655336967) (lf 8855401035659521736776) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676933) (lf 103361072824328) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 9003002003250161090620) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1008892084880769052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322848423038629232654) (lf 1062972117002059788) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911055) (lf 8117477196528920117260) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3178861) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 1135017065582231596) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711950551) (lf 1099000916571226162) (lf 16711950551) (lf 16711950551)) (node (lf 16577880279) (lf 945859281344233510) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 13690830883) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33539064504365) (lf 112162668904506) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 1062964973599031378) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 990895278289027128) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 9298167898639304491024) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 9298167931624653324364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 16375513096) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 990899677141106756) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128655344124075) (lf 131951865233436) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470404365078690807826) (lf 945860935041040404) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679219) (lf 9932423188) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 3277173) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12148170901) (lf 100067235512366) (lf 12148170901) (lf 12148170901)) (node (lf 51133398278219) (lf 134153237332024) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 120953259130918) (lf 8389615731) (lf 8389615731))) (node (node (lf 1253401) (lf 1135030259721961507) (lf 1253401) (lf 1253401)) (node (lf 138551150198940) (lf 136352864600136) (lf 138551150198940) (lf 138551150198940)) (node (lf 1585320401457348640) (lf 9395339272) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056439) (lf 15838576696) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 900803493190008856) (lf 270351) (lf 270351)) (node (lf 99740291233317385855918146) (lf 9150666047623862812768) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 76969572352012) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 120960372670546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476885643) (lf 3408215) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 8855446047466539712540) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832787605) (lf 129757338239014) (lf 14832787605) (lf 14832787605)) (node (lf 112434676557187077582389300) (lf 8117414150532183326740) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 104465887019158) (lf 100067638165556) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956382669815962) (lf 13154115652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 108863060230186) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1008885487811002384) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 882803388063301640) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 9002893916859104002108) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 102264782405656) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 107764957872136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792429645) (lf 6936777489418304241676) (lf 68726792429645) (lf 68726792429645)) (lf 3391789))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 117657945423896) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 1826824) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824868412175078228012) (lf 801717706465624076) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 24740152582155) (lf 3359067) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384971407) (lf 11677319212) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007261) (lf 882810541734133802) (lf 2007261) (lf 2007261)) (node (lf 139104933028083) (lf 7453367392674450538516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 113261777895476) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 107764958167108) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 9003074050948594499626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 98965710602256) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 136354072559706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 458760) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 111063291478076) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 1008894837687255184) (lf 9150566928849641881624) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 130306960629957) (lf 1004410478438940684) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 9002857861673805905932) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479093893) (lf 3195235) (lf 112710479093893) (lf 112710479093893)) (node (lf 133602945179827) (lf 13825065004) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134423) (lf 860290894866645042) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 846770192460890150) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 548908) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393267) (lf 119858981978166) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 14967079004) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 120958225186866) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 8855337954478412857360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 9150593976835685220424) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449944167) (lf 945863679390810120) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 8117459212916736180292) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 8043591149838238384156) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532684431) (lf 1004400583371014164) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 9396092940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 1080976068271767596) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040033) (lf 122609103093816) (lf 2040033) (lf 2040033)) (node (lf 9150697582724241866934) (lf 891820483057057830) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 13826023502) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 129755190755432) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 13153894456) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 85772107743256) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 8855419053356566134862) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 134148204068872) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293461) (lf 115462009143366) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3440975) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 8265042150715703230492) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134419) (lf 1062972117538930708) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 97866467393556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971768328) (lf 3424633) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16443154581) (lf 113261375242286) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825607806998102042) (lf 12617244732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255135803) (lf 6936777505910978658346) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 9150269686876188377104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516143) (lf 123158993305676) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 1098955282677071880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 1098999263142838328) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 1008889885857513496) (lf 188431) (lf 188431)) (node (lf 120410416455883) (lf 122604941836296) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 990868890009780236) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 129757136912476) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155655) (lf 3195187) (lf 155655) (lf 155655)) (node (lf 2214830105) (lf 136349643374616) (lf 2214830105) (lf 2214830105)) (node (lf 51132458639373) (lf 129757338238984) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 891789696731381772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143965709) (lf 3244381) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 981883680853491756) (lf 16174669969) (lf 16174669969)) (node (lf 2007189) (lf 12819185706) (lf 2007189) (lf 2007189)) (node (lf 139104664576181) (lf 891794097059708948) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 1597475) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405189058262908980) (lf 131953475846196) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332555702301) (lf 1099000917779185732) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419804) (lf 97863514652722) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 7379535378184181071888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490495621) (lf 138553498501216) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 134148203675656) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 12617318460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 1482885) (lf 9150666008041444212760) (lf 1482885) (lf 1482885)) (node (lf 1062970472097464516) (lf 14966423564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 8117450174931155845132) (lf 7449731119) (lf 7449731119))) (node (node (lf 918820095555379338) (lf 3342691) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133603213631667) (lf 16107044908) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 1004413779524010034) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 103358120001574) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001260109995) (lf 138550679928886) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 15838576735) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 945853785262669874) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186389) (lf 9150503874056812068880) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 9298276015816687157320) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798631) (lf 13288128520) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 909834883848290372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 7527109337371195686940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 1004406080929234964) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723048) (lf 9002956940865608237068) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 3457393) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 1135026961187029036) (lf 64325524332597) (lf 64325524332597)) (node (lf 2039961) (lf 1826872) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 108858631045158) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429659287) (lf 15033983072) (lf 14429659287) (lf 14429659287)) (node (lf 68723570745373) (lf 8043699252721969889338) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 76968364179464) (lf 778319) (lf 778319)) (node (lf 909407) (lf 13288128568) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 8855139800492854706200) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1477237857281687560) (lf 9150566962934502342742) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1925227) (lf 6936642381429482881036) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 134153707094086) (lf 3490073) (lf 3490073)))) (node (node (node (lf 5033517067) (lf 3162451) (lf 5033517067) (lf 5033517067)) (node (lf 1351139265865949226) (lf 8265060165114212745244) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 133605361377491) (lf 122608834625574) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 846758097833099284) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 1004423675799896124) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 93465468141610) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780629) (lf 7526974222785304559632) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 117661569302606) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 9932275720) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 7305793462074738245692) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 95667712540696) (lf 1319067) (lf 1319067)) (node (lf 120410282221707) (lf 105014769303560) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224444023324234301610) (lf 6567806579146423091212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260711) (lf 134156257230956) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 8855337958876459368472) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601153036) (lf 1004384090159480844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 76972793724940) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 12214255660) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443285653) (lf 1004418177033715754) (lf 16443285653) (lf 16443285653)) (node (lf 139104933028021) (lf 9932963860) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836929063844724740) (lf 1134986279256350736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 8265042163909842763828) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406604316) (lf 14966931530) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852565098911132447113276) (lf 7748479285549995622450) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888187405) (lf 117657408552976) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 8043699260418551283784) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 12616957960) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 9002956967253887303740) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 900805692213264412) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 105012756545548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 108861046964236) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 3260777) (lf 1140973579) (lf 1140973579)) (node (lf 1089973376620331187) (lf 1008916274136809516) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 2040023) (lf 105015306682418) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 129749620293670) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 13422362659) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 9150566945342316298294) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218701) (lf 16376389748) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104127525053) (lf 909830483788398648) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730843) (lf 8265123208911926280208) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489772093634) (lf 9298140910026889052236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 135255904018630) (lf 14764703752) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408145) (lf 13154189380) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 13745036271621) (lf 13745036271621)) (node (lf 129204361715851) (lf 117658213859356) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 12819005460) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 1062926485121990668) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685058227) (lf 1117024657037197356) (lf 12685058227) (lf 12685058227)) (node (lf 16711753881) (lf 12818645048) (lf 16711753881) (lf 16711753881)) (node (lf 17249018101) (lf 852006) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642887) (lf 16644595832) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971869) (lf 119860189937736) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827023) (lf 846753699786227720) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 14093533240) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 810731499300421656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 9150666044325327929434) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 8707529812508821061644) (lf 7449960491) (lf 7449960491)) (node (lf 3440925) (lf 129755928952906) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624254603) (lf 3293523) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 2007251) (lf 1826854) (lf 2007251) (lf 2007251)) (node (lf 68727597867109) (lf 1062930883168108564) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 3416479) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 8043699246124900122670) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1099000917242314812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 846770195413827626) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 136353267253326) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 93462246801416) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 8117450201319434911804) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 100065759117336) (lf 1826977) (lf 1826977)) (node (lf 8043708269824413548682) (lf 14965735432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 765688909446594572) (lf 68727060930637) (lf 68727060930637)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 8855355973274968883224) (lf 15100813469) (lf 15100813469)) (node (lf 112713566560397) (lf 122604942196748) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 103363488743436) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 900822184887795756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 1062972119015325738) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 990873288862040084) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190675) (lf 10469269532) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 109963377180726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977997) (lf 1099000918181838922) (lf 123709890977997) (lf 123709890977997)) (node (lf 139105067245757) (lf 107764085456946) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 136349106503696) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687948871) (lf 8265123239698251857992) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 1062952873400696840) (lf 1941733) (lf 1941733)) (node (lf 3449251) (lf 1062952873401057340) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1220741) (lf 3293509) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1099000914021089292) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 909804097522712588) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 3244397) (lf 5301723147) (lf 5301723147)) (node (lf 1482805) (lf 927853678659469356) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 105015977410616) (lf 15101255833) (lf 15101255833)) (node (lf 16577880247) (lf 990895278289027110) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 13690830915) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 113262180548666) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832738461) (lf 1062972121699680338) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 103361072824376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 9150666003643397701648) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 9150666036628746534988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227529) (lf 115455700910088) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178773) (lf 8707854102468317904964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205138888510980100) (lf 3391821) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128654538793098) (lf 136349911810076) (lf 128654538793098) (lf 128654538793098)) (node (lf 12470512451469747699730) (lf 1004418175557320724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 81370840088596) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443154611) (lf 102266258800686) (lf 16443154611) (lf 16443154611)) (node (lf 67626206978123) (lf 134155384815672) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 1098999263142838310) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 1135030259721961539) (lf 13745439023113) (lf 13745439023113)) (node (lf 1135011022429913244) (lf 138551887888456) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 12987084341976450695200) (lf 945832893064773640) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 16375513144) (lf 2056431) (lf 2056431))) (node (node (lf 516129) (lf 918817891967926296) (lf 516129) (lf 516129)) (node (lf 99739700883462732043010058) (lf 9298240000213807661152) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 846753699786440716) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 14093713490) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 9150593952646429409308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443400389) (lf 134155384815654) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250681396) (lf 846758100785922068) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 135252682399922) (lf 9297978767246163886132) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810525) (lf 14966882372) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 111062083518506) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 1116971880478507024) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 136353804124246) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 891810587452260360) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 7453376421863937851452) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 9150422813661565763608) (lf 1826971) (lf 1826971)) (node (lf 1679437) (lf 122608700391432) (lf 1679437) (lf 1679437)) (node (lf 68726792429613) (lf 7231925394598193938444) (lf 68726792429613) (lf 68726792429613)) (lf 3440941))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 1826959) (lf 119856968712216) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 122609640030216) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091627) (lf 8707664920497642422284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42332338626571) (lf 3391835) (lf 42332338626571) (lf 42332338626571)) (node (lf 1071961176664260750) (lf 1008901980485435436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810581) (lf 1004410480452206634) (lf 1810581) (lf 1810581)) (node (lf 16712114419) (lf 107762072190996) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 1062957277017636932) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366077) (lf 846774590507515954) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 7379508356586416799760) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 138553095848026) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 115454224302088) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 9002920938456868274236) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 873778601320824964) (lf 3391803) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 319523) (lf 9298140881439586730008) (lf 319523) (lf 319523)) (node (lf 121509793800333) (lf 1004413776973873164) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 7305793435686459179020) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3228003) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816485367955) (lf 14362001452) (lf 102816485367955) (lf 102816485367955)) (node (lf 16577650887) (lf 1004406082942500914) (lf 16577650887) (lf 16577650887)) (node (lf 8121147507) (lf 11408850982) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657349) (lf 1597484) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399583387) (lf 123157516910646) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 1564776) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 11946229810) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 9150485859658302554128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 9298167929425630068808) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 990899676335603720) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 111063828348996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 58827026554891) (lf 8264952078723155656732) (lf 58827026554891) (lf 58827026554891)) (node (lf 1071978770998051014) (lf 105013293023252) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 129751768203276) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3375473) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299827) (lf 1117004865827602476) (lf 64325524299827) (lf 64325524299827)) (node (lf 1843353) (lf 516152) (lf 1843353) (lf 1843353)) (node (lf 2039929) (lf 13153894438) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 14362894422) (lf 10268893331) (lf 10268893331)) (node (lf 33538661785629) (lf 8265042167208377647162) (lf 33538661785629) (lf 33538661785629)) (node (lf 794719) (lf 134153237332072) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 990899676335603768) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 7526974227183351070744) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259970569) (lf 9298140911126400680014) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 666609713215078412) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326229) (lf 120959567364166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 9150485866255372320796) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309248211) (lf 122607492284454) (lf 16309248211) (lf 16309248211)) (node (lf 16577880275) (lf 8117369114535909539860) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675319574676) (lf 123156980039726) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510733439179) (lf 14966816828) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 846770192461004842) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 9297843639466133225488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564859) (lf 131955086458956) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 81367618715656) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 129749620686904) (lf 2023615) (lf 2023615))) (node (node (lf 516111) (lf 1080947480969183256) (lf 516111) (lf 516111)) (node (lf 129206509478091) (lf 105013292728328) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 76972793577484) (lf 16846250187) (lf 16846250187)) (node (lf 3162407) (lf 134155183489116) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3277107) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 138548666662936) (lf 2214830097) (lf 2214830097)) (node (lf 59928551661581) (lf 134153237331976) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 9395699724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217707533) (lf 3277149) (lf 42334217707533) (lf 42334217707533)) (node (lf 1974417) (lf 1008905279020367916) (lf 1974417) (lf 1974417)) (node (lf 16443482309) (lf 11409285162) (lf 16443482309) (lf 16443482309)) (node (lf 16443662517) (lf 111060607123476) (lf 16443662517) (lf 16443662517))) (node (node (lf 83417800140907063963435012) (lf 9663963152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 136351522422836) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725987057693) (lf 13288333382) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 1062947375842525234) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 109960827043856) (lf 1286173) (lf 1286173)) (node (lf 15369609413) (lf 136355548954736) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 882808885621522440) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 129754989428796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 1876149) (lf 9298239960631389061144) (lf 1876149) (lf 1876149)) (node (lf 990904631520952460) (lf 945860934504169484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110620845065368920025317422) (lf 882782499758440460) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918820095354028164) (lf 3178857) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133602945163411) (lf 16643981356) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 11946156082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 108856349229094) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876933) (lf 13087703092) (lf 10268876933) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 7896107283534492270646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305037) (lf 15839518828) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527069) (lf 990889781536456754) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 9298077826646756917264) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 9298086866831360507980) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 990900775847247880) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 8707773037675025088580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 108861718642823) (lf 3457353) (lf 108861718642823) (lf 108861718642823)) (node (lf 90068884532267569981440010) (lf 109961632350236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092016033906830) (lf 882810540257738772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 990868890815528972) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 1080987063388209196) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950537) (lf 115461539381304) (lf 16711950537) (lf 16711950537)) (node (lf 13872528070710259515448) (lf 13556596774) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 16107044899) (lf 12282159251) (lf 12282159251)) (node (lf 103916399665309) (lf 112163608428616) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843423) (lf 765688905285599240) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 13556596792) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 9150287705672744402968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1477237857281671176) (lf 8855446081551400173658) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449976939) (lf 7231790286609372577804) (lf 7449976939) (lf 7449976939)) (node (lf 3522841) (lf 990900776652734534) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597722763) (lf 3195219) (lf 9597722763) (lf 9597722763)) (node (lf 1351139264859291660) (lf 9150503880653881835548) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8929206034056095482002) (lf 122609103093798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 9932570644) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258023) (lf 7600959373956556062766) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 105015977771068) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1062942977796014122) (lf 16846315739) (lf 16846315739))) (node (node (lf 87971199107220) (lf 8043483056850111528976) (lf 87971199107220) (lf 87971199107220)) (node (lf 565315) (lf 119860592590926) (lf 565315) (lf 565315)) (node (lf 942183) (lf 81370839941128) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 7453367414664683094076) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 98966247473176) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 105015306240008) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 765688906225369100) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 9003074072938827055186) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 6509830161) (lf 9298059816646293913624) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601103884) (lf 122604942049292) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1135039063399416036) (lf 1062926485121597452) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225610018867) (lf 1008906378532012076) (lf 63225610018867) (lf 63225610018867)) (node (lf 1098999269451923604) (lf 1004423674591936554) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114405) (lf 129752305074196) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931262867980292) (lf 83565836787736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064487979) (lf 9298059832039456702516) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492372788972978204) (lf 1004418179181199434) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 114852675792886373586534460) (lf 8117414167024857743410) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 119856431841296) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 8855355999663247949896) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 945859281344233480) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 990895279094595644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 918820090991181852) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062970472097415308) (lf 122604942589964) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943823) (lf 891789699013197836) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 3309929) (lf 1140973575) (lf 1140973575)) (node (lf 1089971177462849682) (lf 1080973869248479276) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761433) (lf 1062954527366152242) (lf 1761433) (lf 1761433)) (node (lf 16712130775) (lf 882808885621522470) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 13422362691) (lf 12147990677) (lf 12147990677)) (node (lf 9224227823600260169882) (lf 9298276005921082507318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890863261) (lf 1004423677276291154) (lf 123709890863261) (lf 123709890863261)) (node (lf 9445872513900345131228) (lf 12616958008) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 9298140877041540218896) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 8855446073854818779212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 851976) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 129755526299716) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 40133315338245) (lf 40133315338245)) (node (lf 129205167022219) (lf 119857237147676) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026183699) (lf 9932890132) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 1098955282677825548) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3195253) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 1135043453861691436) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867253129368) (lf 129755190755384) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140754200477940) (lf 15838576678) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429905047) (lf 16913031292) (lf 14429905047) (lf 14429905047)) (node (lf 103916332548252) (lf 123158724870216) (lf 103916332548252) (lf 103916332548252)) (node (lf 1843297) (lf 882782497342062600) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 14764703800) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 819738698689380376) (lf 270363) (lf 270363)) (node (lf 50033081294923) (lf 9298239996915272777818) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266859) (lf 765688905285812236) (lf 8255266859) (lf 8255266859)) (node (lf 3473693) (lf 134153975529546) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11476787339) (lf 3342675) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 9150566931048665137180) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728661) (lf 122609640030246) (lf 1728661) (lf 1728661)) (node (lf 68727597867061) (lf 7231970434992514236436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 8265069182209072152622) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 1004413780731969604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 9002857878166480322602) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 9664036880) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 138552290541646) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 846770192460890120) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 882808888037507132) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 7379517368183718068248) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 105015977410568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 9002776796880513089548) (lf 68727060930605) (lf 68727060930605)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 9298077831044803428376) (lf 10805780625) (lf 10805780625)) (node (lf 130306960629963) (lf 860290892316508172) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399366860) (lf 7748479264659274694668) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 1008908577555300396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 1099000916034355242) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461493) (lf 8707854076080038838292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268876947) (lf 10469531676) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 112162400469046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 14093639762) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 882803390479368242) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 138548129792016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 1098981670956531720) (lf 2007269) (lf 2007269)) (node (lf 3482023) (lf 1098981670956892220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 7379481341585722294300) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 122605478920212) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 8707773006888699510796) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3260781) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286643) (lf 963882476215304236) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711868617) (lf 122608163455032) (lf 16711868617) (lf 16711868617)) (node (lf 16577781975) (lf 103361072824358) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 13691805772) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 123157785346106) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 1099000918718709842) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 1062952873400696888) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682637) (lf 9298239956233342550032) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 9298276018015710412876) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 120953259130888) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 1062957271447568452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205143286557491204) (lf 3490125) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128655344099466) (lf 138548935098396) (lf 128655344099466) (lf 128655344099466)) (node (lf 12470512453668770955282) (lf 1004423673115541524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 765693304271880212) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573461) (lf 7379535394676855488558) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398212635) (lf 882810542942093372) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 129749620686886) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 83572547584016) (lf 18143619751945) (lf 18143619751945)) (node (lf 138551150149788) (lf 113263388508236) (lf 138551150149788) (lf 138551150149788)) (node (lf 12987084341976450695200) (lf 990868890009567240) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 115455700910136) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 927825091356885016) (lf 778273) (lf 778273)) (node (lf 99740291179273090748661770) (lf 9298276029010826690656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 882782497342275596) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 129756465823826) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624500363) (lf 3473751) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 9298167905236374257692) (lf 11745452175) (lf 11745452175)) (node (lf 14161584277) (lf 105014769418282) (lf 14161584277) (lf 14161584277)) (node (lf 13724918087124272316468) (lf 8707709960891962720276) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 102266661453876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555817037) (lf 945863686705791044) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019293) (lf 11409358890) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12550643867) (lf 1134986279256424464) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 11945787400) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 108864268189756) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 109961363914776) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 122608834625544) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 97865930522636) (lf 68726792233005) (lf 68726792233005)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p37233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7e2d0818f005202c41198429057a396c7588ed705ca0b6c170858d1db23aac3cf8eb8908705341044823805e3b1a40fc7991045203e40e830e8fef1e4c43947a183ce1e6c3fb87a0901b169c1cf479f8e0e1b2c32d879f0cf51fde01485a104660af402a802b005a371c6ed82e505b637ac6ec858f0cb61b2c3cf867e8fab1e4445847a1805e00ac6ef479f91ae1e4440f83128f37079c76a45d7805e3ed22eac02b1bcd16ae3c9880e849f1e4442141e78172015c02a80bb01ae079c0c7824f0b52000400382390fd21e4442a802f0b5600a400480030162029c1fe807300ea3be42148f010ad23bf22d5c5a90002001c11c87e70f1a207401484130b4208cc15e802b005a374470782db0faa37fa2b4c5d107bd104e00080070b5208e43f3878d115e00bc015802d0052373c705856904660af43fb82e508261e722b4c58b0b3e171c209c6cb1c65093e0148249014e01cc77f4249805600bc0168029000e0014000900f20220af46e982e51c2a395c121c2eb0cb608dc14e87e911de20320f3c0b900ae07a40f381e303b600bc015802d000e000c0008243049e16a411c87e70fd21e343c8888b115e1fd4437824b049215a42b885d30baa175c2ec85c50b8e1ddc32588c7119223343d0879b0f3e221447f87d310ba226c3a7819f0342104c35483450b55238e1ef88e30ff137f6302885305a723b445d424f849e090c0c780b90176035c16947f79b9e0b6c6fe42d3805e00ac0168029201e02c4053807505a61fdc7d485d30bb23a127d4c029014e01d405883fd0012001c001800104961fcc3fa87f90f1a1e443cb88bb0fd2216c11c83df1f52159c302870b1f5a109c7e842d3805200bc169481591de1fa2127c2430172001c0018001049e08e43f387e90f1a1e4440e87f50496174c017831900aa00a47ac8233057a1f5218cc5a10b3a3efa127c007000600042b6824b06321fd2121c0b900ae07a40f381e303b600bc015802d000e000412188150b5208e43f387e90f1a1e4444588af0fea21bc452824f0ad215c42e985d50bae17642e285c70eee192c46388c9119a1e843cd879f110a23fc3e9885d11361d3c0cf81a108261aa41a685ab8b5615842728512849f02e40f381e303b600ac0168009000e000c1278341033e1f443eb87a10f3e20943ff831d04e61b842c68572902b090c05c80070002205411c87e90f221fd4452818f0172035c017802b005a00a4003800320260d04132824f0bb2403c05880a700ea3a12807d00f2021404e05c81e703c6076c015802d005200240038003033e1f443eb87a10f3e20943ff82730ba6093c18e86e10ae6162c3fb8232902b090c0c780b90176035c00380030ada20541a08265049e1fe43cb885b005e00ac016802905a63ea4807ce0505b6374a7d4c0290012000c05880a707fa01d41ef8e859f5a10a47ea4815848600bc014881505a5238e3cb885a902b00b43fbcf271f1a0b5c74a42d3846616847da42978fd223bc3fa4243852e02e402b805503c6076c015802d0012001c00082d304721f9c3f4878d0f22207445788a5102a0c5c121819f0fee1f4c3eb879b0f3e238c3ff87d504e616342b985c50b8e1a9c32d87770d9d205640687f5000e0014001829f0ae2093a3fbc2d3000202e400382390fce1e3440e829700aa3d643eac2eb06150b4e05c85a9031e02ec06b800700020b4c42a83198f221fa411b82eb1eb10b4e2d4856d005600a4004800305a60c641fe80a707be01d47e9479d800e0004175830f05de08da2d6c8ed0fcd0c660158e4485df1f9c476881c85a702c4722429991be1fda14bc0b903c6076c015802d000e000c0008347033e1f5c3cf87ff04e6174c14b82370fd21e443fa824f06320a6400080b9000e08dc3f48791114a1f9c3c688bb115e00ac1a3802d03c6076c0cf87d70f3e1ffc139805705de0b4c2c683118b52171a169c0010172001c11b87e70f1a22ec3f4879110aa21bc45282ef103a00ac1a3802d03c6076c0cf87d70f3e1ffc13987d50f3a205402a80090b5a15cc2c9831105a516b606b80bb031e0af4742802b068e00b40f181db033e1f443d0887903d2079400480050b5a16bc8074e85805e00ac01680290012000c80880b1014e0ff403a83df04660e3c74284771f510bbe0158347005a078c0ed819f0fae1e7c3ff82730fa21e8447f82bd01ae00a4004800705de15cc2c582328b570024002845c85df0af40c781e903ce00bc01580290ace16a42d585ad0e9e1dc43bb90130c010a5e0158347005a078c0ed819f0fae1e7c3ff82730ba61f543ce88150fa61e6c46487d10f4223fc15e80b9000e000c00082ef05d60a5c14a82d3049e164c3f987f50f1a1e4445d88d50fd208e42d485ab202a405c300864d0eee19e280bc1e903ce1c0437e874ea02b063c06b802f005600a4809c3fd0162404611985a11c5d403e24f845ca01b0394805c89b0f6f233c3db461f8436027c0e6415182a20554013461b8c3e15dc30d500982a6053c01350078292051c01350058dd6060427b50038aa20f942255001904a240447849f5a0020c2418289f4a0032cac1818a0c9fff102c6da4ffd8cca0ada7fdc1ef03ee07427fcc17d03020fe27fbcff71ff23c241638f5c9ff30b3415f8f2a9fef3c4c79b82c31f213fd60f881f903a13fce3ac875102fe0cca1c1c36f0705) (ReplayFast.packedGroup 6 0xdbc1c350b38dd614b439d47db90661f6a858c21f02dd42be3768330a063022c81881a08ac3151c2b050ad8c6618c42c450ab86d2052c17d50a99132239647388e493fb273c4fe834113d1429e3a9875b0e6d42961b78035022a41a41c350a3a12a2972850c37b0bd6162284ad095155d0cce1b38332a13f07b40fb816ea13b07d4101816ea137425c10c81f7039d426615d802704a2061c19a429d84560a7284bc21902dd42561a08b42a1271bb419950918b4e011c2e3908f80be22de45b87a991261ea219ac367066942361b386ed0669422e0bf81d0a11317ac03f825ea10f1dc433b8710a10b167c16e8232a0ff41fc12650838b22171a530c63d0c721622126c22900ce09324d0c9a114c2022c559478d84ce1e32840c9b9011629f271dc9cf12ca022c4f44e299c5238ec71684011ca138ee7148e3b07fe38c271fc3c70b220e1a71dc4051c5338fc71d840b1c5141fe3cd87aca0fb27d483e8afb060e2c3a83ec9f513dd41ee01e813aa0f30d9c3308665066d238e1b985d911c641ca7dec40708063ef283bc033071141d61b386610cca0cc2839c22900da09321c4c59507111e3620785950ba60dbc114806700661e3241ec893107941c62cf86a28f8b224c3e2506f807208ca836c5990e621a8a835c36f081a066442d88b120d320fc3e3c8310f8d419e2be857f0df1112e2a780c9089541963148365017209ea831c7730dba17d428287130c9623cc47a88c8a0c318a42fb864a8abf151c3bd855ea0bf164c3838604a0bb202c3de505ba0761df43b6480b91da202a82cd0590bee17e45dd5059958617d45695057843e415606480eaa0a341447db90538b2e3fb2828c5930b2a3ee2827c10508dd0bce1b182f2a09b1e4441b504b805e0e12824c3790096034c1de42af804e402415782fea08f01d41fa5045830205f41fa50438aa60544013817b041120164808804a08307cc10280eaa07f151c2af81a1207b225c3e9c8f50fa53eb67d68860a0771ba43738588a073140c56040b18bc61902056c0ad002a02c281bc07507ed40b681b8fb7205a3e9a81bd0370806100472350379faa103c71c50359b4640ce6dc84011b6140c60f180e0a05f05dc271502d8812100471547418aaa034c3a0502b80ea0fe2814c6ef08ce13da813cda31b72103c6ad5025a04a3edc2068e46a04b102c2088e2aa047390c7f2840f1f65227644f889ca04300dc0f38026a03f1b940bc831ca03b0d9c37a86310ed9406e2a883670dee1db20eac66f020a0ada0e9c1d303da0752808c57320221812458c2c901e2045a3d2c5af00920e823c8c8ef0f490c6641b879111620c6280cc6ed0ed9405e0e480aea02b1dfc39b50138e0a1044302438186de0e02808c8bb11da228a807c7050d013f061b783889f7f029c0d581b704113ea61c28efd8c0a3a1641c88bd91be22f2731c57704b91fce38386808f271e4c46d86808f1b09343f9878d106a0e22439c6c302ae0bfa429c85311da20d242dc597006a0e2242ac66d0dee0ae2411c0f3022d1fd610881eb0aba1f7448088948fd30dd432c80f308bd1f0e46287c28fcf00ec1c947cd82821aa40b487a18da21f3444f88e88f3f1bac27b479d80e6029a3cbc37b0bd601fc1fb45d78b1e1e943d487910f2e235c45b867f063315bc2e34243827600840f380e9014d079e07c80f70411001e06b80bb00aa015c05c800703ce00b401482430b42175c2148e9704663fa47ad82bd05b60b947948fed06323b5a2ebc029016200a42d08377046604dc1c98e5b1f7e0f447454243805e00b401482431d0e3edc2ce8f4504660af417282db1f723c7418c8ec68827202c47688d486331b2c3ce42498f421f9a121c02f063200bc01680291d12090c2eb41e79d0a0922003c1e70172015c02a80bb01ae001c20947418c7e112a39fc5550c7e113a2b4c73f0ea21d02004c04d004d001e0168007104615a43cf83fd083a3a3c0048fa91cb51e7e01480ab00e601d472d8e8f0ba21fd473145698b4200a43cf823307fa107415e82db05c20b942b4858d1db23ae47588ecf1d561c1c36580090cb6216c33d879711b915a62c685a910e61f9c3f4878d0f2222bc42a85c700123f5c3658f4e801300240018568904700bc01688231d0d21be0a5816e8feb163400480030b5221cc3f387e90f1a1e4445787f510aa171443785f907bd208e0178029104608cc1728fb91dfa3b1a411c59f005e3ee401788231dfb16342d488730fce1e3445785c70d963d123f8c5550895175e2eb823305ca3f022ebc59f1f81001e0168e950bae168480783fd083a00a411982db0012001c00180011daa3f4c7ac8efd1e4d1e663cc87f0a01f00a43cf4fbf8012001c00085af04720e7c7a4c7ef108f224c423424384660b6c1218f489dfb0bac2e883df1dfa08da121c02904660af4003800500023c7c1218ec8882702e4742841285a70b4c3f94fad9202231a7d4c8731dfb1fa447788549d0b00ac016848b1ba1377e47688528827015c02a8249805e00ac12484131bbd1e7e2d08233092a1e7a4e1c2e50b3e08ca420c78d108121ce00380010b5208e23cfc1370f3d1e8647688ae8f3f17bc17084910262270c4e385f90bfe27344e8877f0e811756017802b1c55092612485d48f3723b43f941e78f36079c02a80d7005a1e843cf882290df001c00185d30495)) (q (ReplayFast.packedGroup 6 0x45be375916d830244c28b5c21700b245a62b090d102d1459e052813503994596180907ca2c711d439b51618ec619528afc7810a6a44128aec05901ca456e8058560a2b320143d9515783fe05ba271c6e507ae138a8aad0090601454e060843ea22f17dc83049098a1e1c4245dc6f709f51c46108808b21ae445c44d81e30f6e0382315c6b1028a127a0d1c6df02ea0d8428787750422151c44a8897104a1f4c46d831f063a068c0d287130e22242403385d30cb603c4046860311761e6c40588a304960a74357862b115145460a582fea227189c889514f8af20ada158c6f103060ac419b51338bea1dcc28881770dba0f5c389913309c545360c584f891fb1c4c3edc7db11f9452e0bc91498dca0c7a3ebc7d701c1451e3458736a28b05e4271514385560bea8a0c14b060144fe1d28588a27b14cc2b2513b830213e289cc627087944de0fc80eaa26b1b74271513390a223ea898c3e509f1445e1089116a25f086409581cca25b0f943a0512b842e189c880d1010c9543ee36f88f30c5208fc4638805104a43ec13d5129843a14dc2b25127844644962978564a2470f94327c18b0dee13e2324c64f0e8a1922890c5211fc9447e1c58436a23b08fc13d511b913a158287fc55308c2401229cc53921fd4466309869d0e6d445e86b903d034944563c587bd0229444e05d843ca2231edc071510f82ea0692886c075015d442e0d2903d0ab9442637584f8a20f189c1cb843ea20b088c2b251038a621592880d0f70ac143fe10e8564a1fb0e5c1e650fb83c60c7a87cc533039943de44e88d0a097412c07150f590c21eca879c6b1028a0f0c24f47d78f6e1f5a878c7f7107543be36e84e0a1db1574875c71321d3236c44b50e7a1ae439680580e2a1c7236c38950e1907a1f8a86fc8a91129437603b807f0fe1403610b808f201a157286dc0110fc542463ff8272a0ef403486b506b83d622b2830c0e10c96412e3dd88d2a07f225c3fd8272a06318d4226502f8b2e4322812c8c50ae5408e04e8026a02718d432a500f8dba22227dfc0bb01c53ef63ba8fa98a1e157271fc1410fe920be41788a09217041433782b892131c442c98712848700dc1214907841e40c2482c0371f7d0abe1b482ae8feb151c3fa490386de3ea2480c3c5212123d6108903e91e71dcc83048ef8b26403a476c5932025239e812902291c710247de48df881e41da467c02f1c7d22c603688e287130dbc1c4489f86de412a449c03520d522262a4902e901b0dc44064833806a22c213dc36504f5092e114824a87c70dcc1f143a186e20e8217ac36305e908ee113823a8473089c11c4237844e08da1efc37307bd0bde1b182f685e30d8c178427d86ca09f213cc36504f10a7e115829e870b0dbc1c2445d86ea11721cfc371073d11661ba845888b70dd422d44e38a92138a21ec54d08791f7e41987de905f20cc41748039066200a3e7c8330f9d1eee41987ba83d7227c0f547d9913e1f6242fc89f10bd21a644f886890a3227c44447b9913e1ee2418c89f10a11ec641887b08f5720c43d548139062204a008c89300212246449889090eb224c43a48cd919e2332433c8cf10cd213e467884e900f233c40347ff919e1ffa43ec8e710f92136473884c91b723d4479488791ea221a42ec8f510b9209e47a88268ff723d43fd48a9920222a23cac9010f292216480888490f3240443c486192022182412c9011049205e4808816918b231446d488f918a223a410c8c51041223646f888c90af237c42b47af91be1eba317c8ef0c5d228e47688a28f1723b43c5486d91da21b23a7c9070e9d23fe485874e9187240c3a748ad92121d3a455c9050e9d22a647f874e8c5f230c3174573915215ca453c8a70ae5229645285729147228c2b947e5915a15ca3f1c8ab0ae507ae3f181ea8fc31f840f547df8fca07aa3eec7df03d51e563ee81ea80231e54008478f8f1e00423c5c78b0021436621b83f886370d8418d431d86c20c7218fc361063d13962a484e489c31524270449d8a961272250c54b0941126e2a5849a893f152c24f443b8a9a10ea21fc54d087d0f761b983dc87c30dcc1f043db86e60f6a22fc37508bd15762a3855c8ab3151c2ac455b8a8e156a857c367215d1e7e2a8879ea1270d9c84950d7842e157a839c5d920e541161bd9044a08f0dec823504f8cde413a815c37b2055216e1b7885aa03f0d8480f503786f640da3d2c3710f491f9e1bb87e6a053154481450058a5a4012143c36b050d113e2aa844e87270ddc1c944f38aa213ca1fdc37b07f50fd61bd83f487e70dec1f944498aaa1122223c555088d11362aa844c85fb0da417e430186d20c0219bc367066d0cc61b38330865f0d9c197446f86fa11ba1ddc379077512be2a984ae85f70da417d42ff86d20bfa1dec37907790ee61bc83b8876b0de41da43b786f20eda1fbc37b07ed0fe61bd83f8a00718d480144fb8aa213ea27bc55109ed13d62a884f489f3154427c4ff986f63fe22b2c54f0ac921ce1b48872a1ab03c414e905d022d434e0b390d191321f2e47387caa19f376c75a82671d45433601a83869103227c440481991ce2062865c17f0395432633f90c7870e431641e88dca18703c485250c19d823a941338ddca17f09fc85ec07704b942ee3e288dca173181c3068588a16f1bb437382baa16b033c0658026870f) (q (ReplayFast.packedGroup 6 0x11441a85ad0f16228c12382389a0f0f1c8524cc18d96425433f90bb022d313e94482bd0ce608043ac81f30ece1b5c0b78d270d9628346278c5b17ce196401783c72191313e0b08c0097f719cc100875903e61d9c683859d2452313c6608d050dae2fec0b786cb1a8f05845064ca99952163c2cb8d0499530d9c1b48ca90b22351c685c66505ba0ad2654c29319520b7468552f3802e008405552f1803602aa977c017004202ba976c04502c2016a3f9c6590fe54bae24f92e9872a1132122cc71044e0d9c1b48a95153608d412288a2a5cf15e42c1861ca5cb17d483052e38d9619fa953c423254d23b62e988eca5c3136c1f052df8d96175a96ec36b05214b6e02e88b70b894b662d385c4a5af2c741838b5aa5ab41341c352d3805e0e1c826805ca5a303c462352cf88e213e2966c8470fc54b2e41a8386908b1e4c42252c9826205ba963c02f107e20dc3d587d500be0c1c84152c5860e2a52961c57d0c394b063218618a57f15d42be8618a57b196c93e52bb8eb21d9c95cc69b0dad4ade3658b0ea56b160c35152b3808e058402f4ca986ce0da4685928b19514ac60338094a23717ac03f826096674ac4599481b85ea446c40d52b1860e2da2957c0f30cb21172956c7f710894aae2a680c103d54aa6127878ea54f177c81552a5868a2a6a56dcadb060e27b2951c35514654a861b38369253f041433782baa53b10a41c9529b971e4a661838b28a52f1c1c56b529586ce0dac4fd89ed047e2762949c36706d64a0a948c16112014a3e1b3836b22fd4a3608a90bb0cfd4a2e33282b4a50b4a241b381f303f61cd494252898b3a41ba943c067012d4a160e68356a50701cc12c43a1878a169c02383a0a5030f042d39082a4ff197407a845ca4fb231433f527b8cb619fa93cd00b249d49de1b086df11514676336919ca4eb1b7c38952738f0e4412938c68b0d3a2982937c6a90d9949b6060919ea4d71aa40a0849e8e1b1c3447d9269913a1562933d1e30e19499603c806f0861481e10b80bb240e1582931c045005e017c82683828013082407f80088f931aa40a0821502ce1f2443c849f24c30e541e9525f83161bdc27b525d81860314013525b8442471e3c091c6a4b305d436f831ca4af1dd4280855ca4ab13fc1eb8fd0a36f21848db5253842e46fa928c38b092d493e10b8560a30b0d3411f9184a49b0504354849ca497206441450598422067c81e856091fb0d1447e5021a012009c15182fe976f01cc8104acf976e41645675249842205dc281910a85eb0c1c09f86ab05e92ede82c8bdd0bfe2eda923c5010a1e28e2922c157095d490e28089d0a4831b74876523f8d521b3a7d5ce2911c63eac2078fd881ff040c07f8208a47b17e42fa8ad694f3142c28684ff14f145260bb914893cf27ac2fa89e6a47717e45175239826e072a91bc1d1211605f412f52358ef245a610a9168a46705fc1a781caa4630d9c0bf8208a45f05fc19a522d83020fac27c51b380b246ca902c53d22ce481401351e184ba18dc8f0522b8c7e034c226522985b6465a913c1b903cd48960399222a3cf479c1c252238bc209728d7c353235d45be294916ea3e305fc849514da3f2062c8a68334a27f0c7c8f881a4a2330e2c29d86eb07ca44c488c84f3085a07e4233860b227e1122910c0bb041e487e7de921da01603828ddc77b042e46ea90dc11f025e009a90cc21722b6038a905d20b030a0aca90bc5990d454856022823aa42701640b4520b83aa482c15a52118bd2097a907c6dd0e25483615c88550cde13da905c66d09ed48260a782faa40f10f4433c867113548160bd81230399480e2ce8616a40303ec1594af9817602e457c51ff88de125a876c77521d947f61be837b09e947ee0bf81cea04714f40fb8149028e44bc8b39022a3f30fb40c484f8a3ef007409d51f387ca47ca8fac773041e17dc8b9c08b20c121968b98864a3e71d443aa84f903f21fc23edc7db034947c63ec882c91fb05d436f88fd03491f763e587dca3df01142d490daa3db00dc05351eb812a47a63d8883ea3cf171c8f2c7d5106d460610e9180a3c743a42ae51e18bd61fc28efc5b3077544c63759130a3bb0e2c21751db8fa606928eccff501d5475e0c0852103a1475611191038f02440a8a6c25d04b217ac8a651d388063e128e8c28f0c35473e2ce8232893705042b0849b239b21f444c51cb874e013a8e4c89b0ac1471e29a8564a38b402c8c551c3892a10da89ec21d0f0e44f28e0c21d0a6e46028dfc0bb01c146f629d8436a377189c05d9060a31f17d48c751b990f246de44a8560a30705d48c151b582f605f40135183868a460a8d9c13f02d146c64438862a35f05fc84651ad82f6048c0e751ab90a60e1a8ccc77b042e158431480b9112a226c40287b7119a41948cc80e0a3531d4c3ad873ca34f18143d888c0a34b1e04376873ca3471aec3b651a187ae467e316843ca33b19a43b6519b8c5a09ea8ccc2670c95465e01e8232a32b00cc04b51938dea0cd28c8c6eb0a3e1cf28c7c0b90c5241828c6c7b72315068e1a281a2a31702e407051898ec60a1a8c3c7750ab946160ba91838dbe0c7a8c0c7870ac945fe2f0825a9087154c421517d871610b28bdc84f113545e6093811b004d45de80183e501a2033427a8469004d45d643488aca2e721f424f45398f0214e28b8c05901c5) (ReplayFast.packedGroup 6 0x314c62e83c7172a10d462f86cb18a1317e2b685c698bb2fc46258c0c98a7349467e840d006634ac2c88fc1106a21b441b87d50ada0efc2e3934d0ba234ac3658cd918a3312c65144df8b5231aa26ec4df09ba41aa626c0fb057130261e38c08989716749144c498b5231e2622c7ad0ab5310e2f0861694731dec88047ada1ee192a1aec0831a5607d40fe848d18be314c0e6840700d2312c6328c430f5a28e423e8c510b2200cc98e8835107e1ec404b819d06ba313251ccc5f010607d40fe81cd18ba136c2a7855114722b2c0ce9247189a1cc456647ad8f5a21b416e8c45269a11d462e47ad80d2101c3d682e3189a067404b80332695310e2468c5f18a6312c63283731a56312441a8c4305c6317c04181f503fa07346258c651a560dcc621873106bd310e2cc8c4d04c6310c9a98233007e2fa44678c509893166462f8c53080e16b49a88c4d04c6310c9a98233005200fc6248be9187e31441e380450b5208ec2c892c71f814d4e2f085990ebe07f416e86a10666185c145825aa6a3020c0fa81fd039a314c62f82e306b94d3626d8c4e86bb1cc44368ddf06ba11d462e84db255a313c2ec8c450642310a625c4071a56154c2a8858d269a317423e866318a211bc0198fc1002e20e445e8c4b189a4d3e2cf9348a69b17441b992ad1bbe20d446f934b891231429a4c2e304650b7e33280fb05be0ae2625c70b04d2312a9a3c41f26114d1602485af073d4d0e32c8a2710454d061e984d6a67f42a436850d3828208543ba90d30ab94cf610a81670f964cee44c8560800710042e888710fee215c41d83e100060e2299cc5d1080a136c1ed47938f2620ea961c57525854cde2018fc0a66b15fc15b533381e60442476c26711d94cc62c1846e9983330441f532f8aa21554996c07f0bd60fea995c665057102fe00d80a6817b02f405f878aa653167c837532786420d62992c5530aa2413a991c5530aa215541da83b70afa006c1fd532186420d5a98fd3110e6d4c762068fc0a6371a8439d5319822a289e85d868094471a844e5c9cb2632288c2878a26a633140c2848a2aa33703048cd5317a09e125a988c03d13854c168348110a47303cc32c90da986f1dec86b8c31a1ee1932613c8c51169305661b93030b22309c6109239182a00d41c3883f106e1f1c3ea930518624c5c61e84851866066c08b82cb183930c62a9855101da03cc0788c31183219bc237530b81f641ea91cd313186e309c610875f0eae07d40fe8765261600d460a82e505b6307461e86d706661b2c91c90a2a6170af461b8c2718424c0c2c88c1d070e20fc41b87c70faa4c143658c3d05ca0b7460a8c1901e2045c0cd84851865321632d80f1070e20d441f883b10161f1c642504f86fa413a613d3112606164498c83fd26164c2441a883f106e309c40587c70faa30cc982848726354c6698893030b220e1441a883f106e202c3e387d5260a4c6498dcc15183a1b1c3658c3d05c641b432b86630cca30c460c80f305820a741838114a6334c0c9888591070a20dc3ea9305091a30f498bc6cb18394c569318c16a62716748cb5311806a3054987c59d261b0b848cb530b87fa4c246138c33090e0e1c01a8c14a61315442aa93078bbe0fca982c591182e16a42e39303878e2f92613c3ff081a309a980c61b0c2e177c21752ff8eea1c5a97ec6f703160cd297dc34513f54be685486cea4870d4484949cb9392490c4e550198efe406282ec0f10cb60b2408a905d053d4bde8f285c4a26f07b489b47858f0a441297ac5250c394b860248238a55b01a420392e0a54315c422f528590ea2042922d2ad08b14806190825ea1930b440cb8822a12b1bac2794dfd8bc218726a2c5e10c3134ee2ef83f69a7317ac1fc4d31830213ea685c5a9008a08e2683c321057134162d383c5008e0e7a67fc2d10fe6065c46e87c5104509362e98267049933a62d4921499bf169c1e285c6999f20543c7487790ee33063e3811499531a7c39c4c938d8649121efc0690ba210246fe83de990b231414f8833068a1a02631c0a30c35316e1758cd6989f03d432e845e989710042e886049027177c30e47e5853e204c3f24c4188160e2261cc4db08bd1e663cc883e985f15bc14e4c238d420d6a609c78b0f7909161b38369048a235e15982b5002e17c62bc8232848f235433d4245999230e416a82bd048e2fec6278ca9254231c41138245184633fc66f929306ea19643f98c8511aa174c45185a91a09091615e8c71044e0dbc1228c5b1826312c32c92930e0e310434085d311aa228c2d48c60848b0dbc3ac85ef0ec21ce415e85f11a7219646149293193233bc13287070fe6235c12288d491af0dac57645f18eb217bc3b08739057a31c411387670b521b2c36b85f10cb230bc67492930e0e324c1328ad68be30dbc33f88d511ba235c451883d0faa216c2f885c298732fec6984c1f82c2341a123cbfb048e34c25fdc36706d2342a123cc4f19524a841b387590ece19cc5fd824718c630e469d803501e6196466b82cf183e0b5467886d71982351260fc36706d20ad42bc906e848f313c6548247183e306a627c36706d20b6c9004c1f86ce307c16a928506b1307e0f981fb183e072c33983670eb21d9c61a86d70d96428a123d28f0b3a4a849148c8d189e311c66780350cb203cc1b78c71044e33545f985a9119e)))) (q (q (ReplayFast.packedGroup 6 0x3b362d883b89b5b012c104443b817610ea6d0c21b018a08226a4cd491b4235041e28fb49b4334f46d14d499a9234f46d04d499a823e8a6a1cfcd07823faa6a0c3c707863f2269ecdb7078236b269bc3c707863b3268ed19d0571346e2aa80c90411345e281855c9a230ffc26d934d0a2e342644688709a0717ac03f85410a5a0fe267ac6370b1133ce28e83e523e615940f681f109f21d743f84ced8172487486b4ce78bee1dcc3254cd38176189c21f4cbb80fa13b41fc4cb980e6097a659c7550eba1cda64fc6ed05420d4419981f705f5325e27f90d69923086c0519054986f189c61b4c8982ee320610881a498fb1de491f4c7b8b1e1b2c9484c798cb60a7263bc779042a46e49264c3981e630e2637c0f301e232c2636c5530aa2198c23746a38cca1a8a634c57d04b52cde2cc85e1166d319e2cc906d0e62160c30b4c658ef24922624c4db25424ab261ec021002e029a61dc02d256530561688c1498670af41194c2786a61cea5f5c53d03992cde398861694df0d5405644df8b52137c5f5456f803a0ada26fc5a918d230cc63e8b370b5231a46198c7d184e137c1e3802f14de0af42b3856f02c2167c2428475070e312463b8835107e03cc43687c708be0444283819920de4c52613c5a918d2309c619ca6f059e237a613c48918f9305e2458c58982b066c384934285eb00d41c38835101603c414e82f5214930263c887be980b20e445e860094df16a46348a6f264a2fac602802d18ee03cc6044c05966e237c2d48c6918fa1b2c3ab87650dae2fac2a78553021200b40b0909d09ae30241df800d0bae017a537c5a90b4e31a404b8a6f180a31b2604c1610b52159c2b78c1f022a137c3e2848911ba4b8c63e4c058b52159c2d185530aaa0ed46338beb077e0f440788161214a137a04bc109012d2f5e2d687a2978701142e3824904712e96039825c966f123462c49c38b3600ec94e48df812e31623c6c67f184e170a37fc6570701025e24380968a8b085c83b40978ebe1d5c2a28c59263e31642a280970dfe1e346198c3b0e0a4c4461e478d807a270c3c688df1a92350c3858cf491bf237c382870918761e3467948df986635043838ced0f1b0b843c646ff98b200f42a280971a561d5c3b289c30dae1bfc6a18cd30d96334c1018765060231e459b82eb19661e6e07d82db229e48a237fc7570eca00f44e186d71a56080c37f82e1232e162c2d083010f1a30ec61e8c25182e2f9420593030b52011444f8c1d0d964b1c59b478d83860d7a381c2b7066d1bfe3ab8765007a270c36b86ff199a339c6958d350d960b3409b8b0e8dff15445c3854f14be140c5c646a797ae2a022a2c09718b215141729289182a125461245459a4a4c3c695875f0eae1d9439d8ce71a6a333436b87090d962e4a1aec1370159025e1ae932f0a8a4c2420d8c59180a32442a885550bbe0fec032930908360ff49a38d2b1a4a33f49878ba519ce20fc3d88263033a025a2a2cc5918ca0d7424385448caf47948414545891634ac2c6932f0a8a195c64b8c8706de11dc64a88df107620dc46287d50dfe196435346ffa65e34ac381908325020efc9918c888d4f1c1433c4657891634ac23b86a70cae123468646579a56122c23b86a70e06163437f8657091a34fc32e878d19760c5407d82db05711c0e69585a9091a31f237fc36f0ba608a437f46a78ba608a42c686a706de32746248d370cb21bfe87088de8d4f174c13382290b1a340426f86a71a0515162458d2b0b1a4cbc23b848d0a8a321c68084df1a06343411482670ba61a9e1ba84110e0a19648084545a65e0f543538545193e1b2c6404545881e00cc1338cb90a8a3022353c3bf07820f1c9918bfe8a8b174c1338067081e00cc2c6854f0a8a15442aa890318de0e1438186ff0d4e20d441f88390f361ec445e824d04964a1c958860306c2142428780b90c8a2f0c8ba919e9813350c60482e518f532e6133840f006611dc64e8d37181219646374c9d86de23b474288de98f7174c363858d120631bc37d865720e131be2e982290b1a0dbc1c288351072228c45e85b70c0531966958c6518de16442c78d1b1a1131be695835d18ca11dc69e932f193a31bc63d85510aaa34441f985cd0aee122c684803325960dd411488a30cba48a465c4d119a2200ac6064d1187fa34ac1ae8c6518de34441c28d091a3631bc68e88b5118a168423b8d3d007a196411982bd1a2e19fa688cc6518de20dc3ea8d111a3b31ec2e38cd90d96346e24a8d489a2f1b2c66c4d1198ca020c243843698f716a463d4cad804204ea637c3bf264634441e0848b1a1131ae22990da97af2f5c2818bdc98bf03ec09d4c5d81ea0a7a625c3c7113d2e962c88ba4987f0f1c9634c05806600ac5fe435d86ba121c62c4bb98bc2097a5d2c385078e30125cad1e90709115e3c5845711450d761ae8c5894df16a461f495994de140c5dc485394ce140c5d2424f849e34121aec48b1a4a0d740418d2b0ebe1d5c23b8cfd06de1644019840d172a214c68b8d1d0cb23f0441a8c5d114608ac6568c4b0e6e10d468d870512b131762d48c6e90a734ac2c88c5d081a00cc95688531f812e5623b8b951a41317623b8d20972b34541ae8b951a69314e2c883c70b8d314605d9218972b349467e840d006634ac2c88fc1106a21b49a684db0ba220dc3ea80830aa2) (ReplayFast.packedGroup 6 0x2e2410a8a0aa8bb16c41da54538aea514aa2dc01b002640240274d1b831a346aa2cce8f1d2e1004743545794be140c5c34b2f828204fc59742afa5220abaa2aca09041a2962a29c5770c81514628885091761508e34e8cb28b031604a114fcf8bc60fda7ddcfcf07863eeaa27c66520e151363b58769289701c40378208a893012c1dc53bd8d520e5c9de849ea88f179412e544587a613041de544380f60822a16d007285a009aa20c73705c61cf29c7c2d5066d4d7e094909aa53b05143fa510f835602ba81ed03d221d437e009801b015d40965278b57169e4fcc5aa50018a4613ca474c50b0ab91b8e80092748dc318449c7427d8a8e437c68b42358d560d94060929d101223a4456827d26be1b3c37086e3046a163c81247f58a0605dc3fa4f839f061572a1fc5e504b550f63468cb29fab0f5c7ea482f842205d49e1882f0635118e16a8462a87700e43ce54398a1a23d29abc34f05524d5aa1bc2a90ce150d63468670a8671a8439c543186062a52a17c16f023a04b492e542d823a05ba236c46d0ce150ae0f78564a79b1a849e6515d866245741995429830e0972a13c53b0e6d50963ae8763055a5086a1082fea8471614320542183ee0cdaa0fc46707ca13caa0ec0370275506e2ed8616a83305fc1a782a10665505e29e81d2a82b1a849b354138bca2e92a08c75d0eaa1cec39c853b2819503e3ae875506aa1ce2a06c5db0c3133d631d8cf4a8170aa419950d1a1a20592a04c019004602baa03c34b1465118e3ae876308c61a3c3385405854a0bf2a01c7550ec61a2436b52c5a58a2abaa00c37d0cde16229ffc1b3015d45461529150a7eb1dd49fa53fd830207329fdc0d504114fe61088968a7ef14a427c53f58a1615629f9c21127e54f669ec855aa7e7156c44b80910fa632229f8c3530e714fbe27191b1a36246827c1c89701221f4c88748658182051443242499f063e7c7bd8ec325c209249404865872e1ac44324ec99a6e3b229f6cf591e9a0f047a253eb93b20c2454553e988e612ba9f3c52d22754f963bc8560946b023451a53e38042007406a503da07a156a9f0c2a110e54f7e77f83c71df14f7623884faa5ff08343b8850f23c7478c97f53db828a12729ecd03d19014f5e72293d58d963922323c5bf0c8d4f4e4338cd2a7a3356c72293cf878e38aa3d2c7a525c12196432843ea79b14fc39d4d439a863ee2921c2a124854f2e0fb82fea79304fc8ba53c78f221e3a887c2110682443a9e2c3970d52127a9e1c77b0ac14f063bd8558a04b409434047dd8b7e1f729dfc51f09f14ef60f2843ea7770d1c52d53afa75e36e29dcc1e702b14ede35583070da11f763bd93530ac1059e3ee8166a76b032403880751a364e542244f658e161c1c7b253b382ae0c02418c83111a13f2e6dc8fe9078a3f2a9d8c3530e794ebe7db83c31f954b862d792e09df73be477d83c31af10c8e08083228fb72f5c68541d78a7a44ba0d4c1770fb6483a0d3c1a703ae06a2654c75d0eaa32a28f2d1e507014eb629e8434a7571b5c26b53a989ae11c425753a793120c144c253a594160c245c74d0785b2341a9d1cf671b160f1c7a5536380e24d8a9d0c1c908594e7e3bc933ea73b17dc5b54b998bee17e45cc514d83160cda826d04d00c51e8635587a122994e6e022935ca73316a46859397849217129b3c75d0eaa4d9a97cc67725f215829cac04d09520eea191c32305714e4e10a86ab027e1de42b088990f962064472917502ce0b2436753918f4601729c7c75d0eaa14d439b538d8ee219dc367538b849208ea835c6ab027e41aa9c4c779270f08542b040bf802602fa9bed37d155d4d8e0d880a6908f00dc9b147a58fde211c3d2538580e206c405750fd872e43f424f938390f221229c0c7550ec61a6436b517ba2f61582323c7770c8d4dfe193825ea6fb0c1454a537b88a231da9bccaa326ef17d45585375872e127a9b9c16703c2067a9b8c0fb056d4dbe0e480aca6db079c09d536b8a7614fc0565369916e01729b3c5310e6d4d9633b8f6aa1bf1b9486f5363838604ec01080a6a6c303fc2374fd98a0a0f5c7ec533fa67e15829afc6ab0da14d76017805d26b7413444f5359a15215829abc17f06654d5621090368c8f1aac32386d111ca232a9a9c89b26a32334323534b907a312a9a3ca9b067e2ac299bc0730155304e6098116a6470cd49178187015d4c7e01783c7008a342c98ecbd700b94c5610d81caa60709d468552e38cb603c414f52c7a5ee0e12959c7991a154ab60788c78a2bb01ec12e4c1f8b22307a2c3c21322b90abe2c382ae9207165448152418b1e4b8a3f9c2d10fe533fe2c98cfea3671404920514d842646ca87dc6f72299408e0f790229a830d0c87d4d3d9a8234f268bc2111a2d33b610b8cec9913140c64452ab80664cda80cc3672031432601890c8a54300cc98e529d86ca4aaa8d0c0c12341138e0bc84e2a2cf14f48b34909869a2422125c26704954a460a98300a4b30d1492c522d8a5648b28ebc21d23ad3ef61088fbca26314a4898516d8a5645b2467c36f119d40162a89004a48f169c2d48ecaa3d30d648ecc35f02fe0cda625c591189546e601d841d2219092e03385d30495467e10d91d8a2eb1aac179514f8aba219c21f50db830213da841c7630eba19c48565077809a0eda808c1f703de07327e4c5e307f5)) (q (ReplayFast.packedGroup 6 0x1a842b44113a33649b44348808800b04640028112a9871dec3ba8b90a98329645c68509170129ee5e78bdd0a1229ea976c02d25d91fce2c987f299ff00c467f547b8ef251ea951c6ed2545526e109949aa89f0b74a27546b8eee51aa985c2db26154efe37593bea80b1af4a0253c9860e4f228a9c62d22a5454635e9150a6af1bc49ab53e78dd64f9a9d9c6c3276548b6379922ca3e30d4c8f844dd8a92137222bc37508ad00261bc80088fcb08ac3f25177a3fa45da2c0c581278552fe7ad8e0f081e3d12a5ec2671dd552ee7428380a1a308548684bb3881a383a4acc95917654436210910ca96f178c1f954b580f60cac080818ca95f4224217547d8a062d52a37c5131073223441c4e3987fe38e2863c597006a431c34153c180ea108c0574fc59fba3f141e28db28f5b1dec3d693c0988b1dec6225465854242ba9a9c77b26a61572a2fc4730ce151362518106a883354c1e38e0a9ab335641e08d60a867121c39d542f808a4c72a13c59b2819507e80390b0a823109c39b53e98cb21a029ecc21127b132a63ae87550e7232a434690aca7bf3d146c283c71eb14f369ef8d78a34f36547c683c71ee102c622080b0a09b227c017904c846b00d481740c5846a4f3406240958ba6099c03391a7012940ae8158a589d97011c0228ecaa79b1d743aa92c98d42509a812ca4f15420d0459c4d1ba58a2762062d2c9297603122c0c77b186109f6108947c818b0a24147827d0b0203148128d1aa27f219c936502b967e0d045555025a0560a24147827d018a087c11a875d0eaa510426584fd21be51340a692cf28a61f9c6a486a10a4a504419c90251541346e10f80eb296250ba13ec2350eba1d54a2080c5099608d413e8d1b0189415e098909e9f0708b40134d1b843e032468d905684fb1d743aa83512865031613e8289051e0324a2980c5051e1a847c19410818b09f40ff80c50192130c89f53a9860e2c82951c351066944fe11a8ecd205644fa8a4d3e909ad44fe3ae87550ec61a849d4873684fb09f4a0f86a11f070a3c14482350eba1d54310873709fa14947c1503d8ef640f27c1c33906a20d54a2a913f279a3e0c3bb855d112a226c4128885119a45249518aa315362aa43728c6528be192a8a4d03d15c6294459d8b63047e452289fcb81167e29645b28ae7155605dc3728091047e44faa2fc4091111507e11a941ea8ab5194a2a4f839712517ca358f829e03391c7c782631e0109f6261827ca7e70d0459d427da0560a3c13e862127e62d5c5a78aa113fe2d643bc8215207b17e4880427d84fa40ac1478289046a1884075821b283e0d44a1f93f3207a52faa1ac23f2335507e3ae8755286540f6a328779207a50569e185bf1861503e2df864c84fb0a3c14482352056505435094530fce504c041875d0eaa503c39c873721be0ce41a884fd1d9a352413e8a4f16725194a3e54158d4203a411a940f0eaa1d7439b873906a2346a9f9d41f16d22e3c2fc8aaea79b2da45c58aaf170a4fcc52e4d1b8a4a346a815c2352829346e3b586370c7640ac9da8449015e4e5400b8d1aa6371d743b19434a5930d543ae875527991f769e090f70c91191e1e18e36846b52bc144828f28de08d410f92c884fb2aac5c494b5171508d6a57875d0eaa08d41aa8541263508d6a578289051e51bc3b194b7295e184c144828f0bb608d413e822d28de1a841c5941107a60b842d892510c8216242358441074e009c04d842e846b52eca57915f051e17bc310941f297652bc309915f05120a3ca3785ef0c42191ca3287790fba440494d86a10a7608d4a084f8396ce2ab452d94bd1f062d0281ecb67155a296ca5e8b41012240f2a5fcaab171252d65738b57167e16fc11f8efe8c8f282459383070c8d507e5068b8f1716085451c427d8e6a52d211ac779042a151c1a886fb057a1d743108ae9165225444a78aad14b62d041b286ab027e05d411f827d046a2e0ca0f8b728c8f2e24593864716ad52f65b3850d14b51f7650587dd13fd4b2696494b10136028480354bb8eaa1d8ca5cc6950dad507ea0f8cf4a96f0c04a5994b0a96b1cbc3099410a967026c0509008a85342bca149092a96307bc0ff80eaa95f0a3c2ed94ad845e1862a26c16f289a04b405754ab88ca135aa54c4031e9d4be6280948a9f5f1de497c431d8ef24d6463e41e1a2ea078418e4fab8a4a1cda714c5111355238e7148fab11c610442068faea94f0f5c71c54a5809208eaa51c13703a5528609b9416a307140c4db4fa98ee23ea287ec0590b7e1aa40a090fc8dc71b8c8c1549f867a0cfc52f549d8a4244ea57bc0bb01722bdaa4dc20d12d152662808a56a67f1de4354933ea92f06f41125483a90627faa4ac985133a0c244af54939cde0b1478453a7a74e2672a48c129212d523e15093cb066552364ce895f060e2622a45c775229d522610b939ea90f14bc216548583da15929b9c20d021a4dcaa41c3091601317632d8c5ca28f1d743aa9146a903074424381caa8ff3d7473782d11e6d51f60ba93d8a8f71dc45c65479867a2d0a8bdd17b079951be1bc946ea8ef296459f8345171951d62818b62a59f16c41de44fba59e13eaa39c10d149151c62fa90eca8df0dec2c0946d81921122a35c779171151a62818b84a8cf17d45b45465842208544e25463a5224082a30c02105714e969d28b0ca8bf) (q (ReplayFast.packedGroup 6 0x25144a9894d0ef644ac25dc5f9124d0db64a995bf128a244c13a837706f212ecae4836d1a9224e21b6c4c9099625541df894d0ef6085c313837706f20dec1be89192712014402a88951136440490388610f6e23342f785d119a6494c326808300d2169c2c6843506da126464987a5103624c21b6c91912aa2534486836d128e31dc291894908aa31aaae4c4c32b7e25144a9893900b2246425e84d3128e4ef44aa44bb9226254cadf8945017612ec4a680e3842e038c883c7b7113653ba25dd5bf128a189c05d95c901c6130c3d987b9127221844689107281e251c25d8954ab93084cae3c4c7123157161a29274ab7f18fcadf55c392661b74ae0c8bb129156fe1bc837b01a6113aadec1f703de073aaddc37906f618d422755b98c6a111aadbc18123f93e961e28fa4a2b3494c8ac919aa9ab4704a6a473f81a61cfa9c6c597271956d6995890b02021e7aad9c5f5188956c610c9230a7fb08649fe55af8b321862ad6c72b0e3e1db2371c3450dc556ae2518496a21705d428683410122442a8bdc77b0b7e45ea68cc40f08063462ad4c50f042243b2a63c77d298d56963ba95a4ab4f176c2ee876cab4b0304316914ea7f7512c9fd55a3913221f493555a18ea219c295ac5772569567e2008f4eab3b14a43cf559b9652282c1818b0c87e303341f855998d0a1a442c452f78b524bdaaafd55f1c89565e1de95958afa0feaac9c61d0bbe52a2ac8c5970b223da214fc65b053d563e019958d8b2216a496343f187e21fc2ac5c635259d562605d910710ce53baac3c5f90a1a3112abec541086d4f9610b93e4aaa7196c16195528caf0f1c32b8c4aa48b1bd419b43a1a48a0e8251ac40f2afa3c724bcca3512f156162f384eb07f1560e03f85eb04b9560618a835aaaff1f14002557d8822120c79242d384ca18141699072aaf705d41a281a4aaf314240d443af8c6a0ebc226551184b20334a88549f9486527c525406186ce07cc0fd835700c20d62abbc2bd265155d614a8f06a347154c8d155738a1643b2ab8d19d05754b963b992e4863705d418d528d8cb203cc9465349830a11a427a50e1895a0ef232ec65d21c1112e111807508961dac31d93b483b7086c0e740e58b324d2206fc0df03b60392ab7c363027e1f7aab6c1f706654a763bc929ca8171bc4a05556b8c5a522aab4c0452acf16441e392d29def3e841338ef683c30cfc0f055658a825432a21c25900ee510aab1c62918631dec61894eeaac355847245517927e009a07ac0f52a2d55867dc840f1fd9557e7da840f1fd1557672a86cb1cb1556e2ef83f8aab3280458f830316054ee69dc8208a953383ca548f44a47b10bca718436a0a716548294ad5a47a2b542ff8be08c2b16142bd861485470a8c17d5557a36a072a667c03f0b420e4a11ccccf04714456113804502c24452aaac5a90b8921963168864a483174c30250c58702431492055538b520bac2e388af0b5a202c11d800d0539554611480670f15553e08a8c0900bd553615e9514a3d747ac44f538da55643149f451e38eea478a40bc65908bd078618282950d561b7c0f088e12719078640b882503c11a1e34b86870b11552e1b5863d0ed9442e108910aaa93184432a451f8a3e1e7aaa3c52923f140060c49000aa8b0b741995543940e0c1c592554183161bdc199553f8c760eb4226553386f61664a995001830a009a1f5c3eb20011e8618387a0aa7b0e9431d844ca90b028c21748bb831622ea9dfc7810a3e52149df46ef8dde1bcc2c4553b8c6a1fc2950c597254154e6064844caa6f0b5411955358072029aa99c5df0b1121d6328876c8bb321d446e406d8a9a152403685d907c554c6167924087b70f6ca8f9528aa5f1e0c32a552d884654ae03a80aa87bb15342a483dc88b319642a4854b08b134262a4854b0cb254a46848458aa5315242a39528aa4f15242a586592a4e0e22a94c7050a25549e8788458aa4b01bc03a87f087b715342a485d107b50f7603483dcaa47066428a445b8a92152c079845aaa430f74a8fcddf1115547621480acaa371e1c8095519838a4432a8bc65d05390f862e883e0987f16a40228835187e16b490a5515807e16841195513a786473424f50dd8c6a43749115511a87e446c3f8550f86d21ae43b64d3980fe34e2a86c3550ad1542e35b86d6946b023c51a550983324d0a908c37d08ca42d2335c32924210ad68ce82b48ccf19ac333876caa0f198432f876caa0b083c1a6808b0349540e3768336aa03083c8b954ff824204cc85a54fd8e961b42a7dc6b50d661622a7cc395245553de2f08cb8a9eb1e0c85c86b30d0a1b5a325c6270c9553ce14894f181a618fca6c8740a427084c90954ef8ef6493aa76c77d0e6d53ae3bb924f1132226c47288cd0d9a1d2c326406384364c54030c73503990006031800100c153a617193289073216c41c8516a9cf0d3c91754e5826602940e954e38bbe0feaa70c3b528ba537e2d9876ca9bb189c3148aeea9b7049c08d836b216a08240be9178a9b3422414354d780960edaa07c777281d4ef631387770b7e193446588d110fa21a49de54d586f60ddc2c2857b0c2e10b2a69caa116020d245ae54d18aea15f430b54cf876a0eec02587f0a99b083c1a6808b0351532e2f383f2a993177430b54c78d261b5aa62c53f0ad150563ae87510ca920263bb94148233) (ReplayFast.packedGroup 6 0x4d6c02f41dd8b5e52920d4c2e302274c440e940258dae008e3ad8738803f13fc9f7401986fa253414681dd12ae009400f802306ee00641bd81a9128a044ca8b852106f2248410884ba86f30de401183770a82028c91e452183ba255c00f8019004a008c14681a90226545c1bc894906fa25341bb84fd0a0648f40518920897757347ea43798a524efa0d4c37906f651b2089c1dd12ae044c4a48525277d044e1be8945129a07744ab81a9125213fc1eb91a127de218c4308933110e225425d8921235e08f408944bb91121d0c68b437d83ba255c8ea828d83520a440ee8957003e00640128023051a545c3088fd8851b1564146894d1226085c0d4892906f60df4493808f231645643d9823f10c224cc8d095c0851b0a340ee853112ad0a361fe81dd12ae4efc4a4828d0e9e251425d894c86db085c07041dd8a420db44a681dd124213f4280881a8ab30a344a245218a42077449085850a7a15622c2c5210bde0db44a68775035224a4ae580830b0a1f4448945858a42077449080a30ab324fc2ff89268a430db44a6877503ba24843fa85212b6e2524280870d035224a41b287f506da25342c2852103ba2484adb89490a0215648958955096a251c1bb837d0ce6125c084812b026e2464497821521a60b3487645598eea151c93488ac8a4318541b6894d127e14844a981dd12421564adb89490e9f0dec1469255128915661b6894d127e142c2908953035224a43a7855901060a344a291a107ae218c42e84148ab30db44a6850b0eea15641b6894d0a1614844a9877503ba24843fa81a91252225444b886111b646843898945067256ec0fc87d783e252023e8c0b90f5b085c3d2d21d0ab91d3e0ee89210a4e252230ac1dd0f4914861b6894d0a4213f40d489290c521eb2290c64306da25340ee89210df656dc4a485010a420ddc1bd8fe5290a18522bdc629188914860d489290c52244c10b8c4486db077449086fb06da14dca6a436d83ba248429981dd124214844a4893f0a0a1bec8c089530c2a17d47f241dd8fea06a4494836506da15ec4aa912b0ee216143eb894d03ba1d3c4618827230a249a3a7c5490a9a2524679894483bb1f5c4a681dd041a24643a784bd128d1d3e0ee81d90e9e15ec4aa87710b0a06a449483650fea44ac1be837b126622ec4a48549115621f43eb894d278a130c49c41dd8fea0df41bd8933117625240bb857b12aa1dc489581a912520d942c2854911fe1f5c4a681dd0fbe1f444a381412b8d1f461bc837d192612f4498813f12311d3e1be837b126622ec4a4850902ee1fd42bd89550ee244ac0d4892906ca0db42c28549115a214489a874f100e22a43e883fd06f22514146895328da244ca8288b120c91fd61bd837d0dbe570a3ebc5850af625543b8912b035224a41b2837b06fa151c108850f0aba225444e88ad24ee570a2c2c1a912520de41bd86210c5a111c4a2457b83ba13144a687750af6252425a8947035224a41b287f50282133448c41dd835224a41bc837b017203040ee89128af712d44a384c5129a143c3ba836d035224a41b2837906f60df445d8523126613cc8fe81750eba07e422789450182133471f891886db1bec1b686150b0a0a344a2857b0fae244c28d92728faf0df41bd86fb06da185414689450af622ec49981a91252030449f8511041e02343eb45858df60db430a837906f656e44a682110eea24fc28881a912520dec1be89450aba225444b88610fa6236c8d0926d129222ec499957b081257122bdc949127e14440d4892907ae46c4807436d927e063c1bb837b281240b2146c37906f656e20eed46d128906a683188c912ae06a41b6828d12a615ec2c2892706b6185c2fb8f8e83530db483188c912ae0a344a987732b7e2514313854d1242009400f857b004616141bb801906f60df445d894902ee1b7428491332a2e249c30b85f7241e23ec47887d90862020c64081a9129a077410688a9123244ac269895486db2324831895712420d34493428d851a0db2831c36d2b9e418c4a493bf0a524b02831d063119224849d6894d0a060844adf894506da573496095cf851a254a960d0630af6161496055cd8bde18444a9862718894eb68ea836ca0c72324011837700320dec7ec893f015e40b27ecc37706f63f5629d842c91930db4146836d124e57344ab89530bee56fc4a2857b0b0a185c1bd837d119222ec4a48fd90a7a24fc2fb837b1fa92326493895712a61dcc313893306864eb449f8ce720c623244a488db2b6e13f4ae453ad8b0a15ec30b837706f6028c9d655cd86da0dec9f38949124e56fc4a2828d12a6573cae6893f0bf23f52ae7c57b0b0a0ddc1bd86190146150421755cd86ee0dec051854108693f661bd95cb01463f6449f55cb86ee0dec21a88e3127d57262fb9274a94f022c91053bf86f60df484a51398c4e28e23ebc7d7011a55ea895c37906fa1aac35489311926251a1b6c28b06d944860e1849698d7226c3db9252921b04dc24b481bab6e25223d2c53d124112ee49f8913004600641bd8539277e24840548949011a529a1b6c91312a60db43d2881b09761ddc26289548a431484adb481b927e254c2bd858506ee249c30c85f91f6d12ee49f95bf128a254c31380bb06f612ec32588d110d244e41eb83ff0806252483093bf041e185489089208f4b0db449f89132b7e))))) (q (q (q (ReplayFast.packedGroup 6 0xbac07a4b9f86062c9a547d33107f52a365f49333180d214e4298b9e8dff164437f4817806a045c834838287c32a3454785011521003e1f0800f102d32ae010846e81cb48f421b801501c925be4ba896f0a0225c264ac59f0cca322e15b8c83802e08ca616c591006a3f0260bcbf1189632aa5dac85b006a33025b1cd2b06f231d2538c0bb0c4e445a103c54f182e081c5b244dd96d228041848b02840f305c2a88af509ba081c60b876516d21a4c47f44dd94e2081c60b855116c60a2c60b8ae3140208541b28c170ef215541478bb50d5205045af8991018218b426e9206976b154c5b049a9935e14044d44bb18e0a4d0a5a6c04518e929c6538820303ea04ac0b74a7194e2305c2a89474840f305c1038b4d0a9e2d92103c207091a13f4103875f0eae1cdc987873a949b050499e420789fa07d40fe8207039a2934538cc1714a129ae10a8309063929361038c59033230b23b4cac114e214045354207840e13f42a78769149a2ec45678d2e976313f41038769149a2d362a88c1715eb2dac2808b629583140c2878bb4949b1d7c3ab91628ed31da42a88555208e34523b4cd2109b6154460b8b62840f13f43af87570c36081c39d876914830d549444769840e4bbc2a88553146e11bc2aa90470ed128de2c185790c311da662c8d2b1a6a3452103c61b0aa215548238c1709fa1da43af82070aa607d40fe85990e6218640e785830bc24bbc19a846f18b20a1c5208ce11916066c51b4a4195821d7c0fe8335182e2ec426d8503192a28de5268a37047e2902560c75f03fa0cd460b855114d62b045a68af5033608fc6414bb1982e153c2a88bb114da136c0cd8cea982f4c2468a83ff19fa122460b8d2b261234542398d359a6a348426d80f30cb2205c43688d52a623332984d30927b54bc600992f0a7b715442aa90471a5e104461653ad86ce153c3c086ed2789037610980dca2d71dd48b552fba5f627128bbc6b127b5138e2718885112a4fd21c8c18122ee0e449d648758ca621d2a6ac6090c1e1622946c60b0c264d6a34cc2e32a891a2634c86890b112c6616781612519291e5238509163153362ff82172ae5487e045921ea9730eec6a4427d811609f2a59c629147152963e995049b5b01346d654858a1253322afc50b0abd51b68da81cca8cb05fc1a981daa8c7086484f81caa597115c965545b81a2009aa16c53b0ad147ce8f99118a1cf085c87352cd883a40dc82386f300ea00ec8dc80ab208a149c0ed847f21b50e7e966839e88bf03cc22f541f96e22b9c593886516f1502651e8a4914a6219452a510f80e2443a9aad25f26aa22ea8c3c2112b0d22a636e8501115222548c353f78ec61d5436b40dd8176050402c894d01b94f1e04d80eaa097142cad945cb84260164825940e8b93172c2b385c8a78b16c4a6f53bf9e924b829d6c53d030245dc1f280a5085d006600c95988d0f006434346ef80321bba800c01920014e4e00c9556a36b00648da5375803253d29adc01929f54d4e00c94fea60b0064a6d515580324552960c019283d32a600c8ca8a4ef0064a594f8380323e0a939c01928b549c600c9462a4df0064a164cf5803233d2841c019210549b600c9270a4bb006492e5021803240828bcc01922f1486e00c921aa40b00649024bb780322eda530c01914c1408e00c9022a233006488c50b9803242e2856c0192159426600c9098a0b7006482d50438032410a81dc0192075402600c9008a00f0064803415180320542013c019004d162600c8588a4d316fc937521d87ca45623f2c0f10cb61f92907c53d223d46168c28430a31f1dcc8c749578686255a030d28900c13eae3758faaa1c316cc87043af81a20eba8fec6eb27ed0a8e0a782a2a3f710ac9b751cb86a251928e2c0730cd50fc631b83f0a16b006485a506b86c641aa8bbc52322ed0abe35e82ae9f5308347d451b181a2472a8c8c3092725461621b852b07f5456606487f0a28b3fec17d51358f024642444c503111144ce13a8290a2570604293912ea203130c2a150f9871610d2869c6a12a194196313877b042e4402831d50306ad403e3bf95489fb304dc0e64ec98866120c2184ec58a6e3fd271fc0bb0eee54026d7c1ff050d34de36f850507ae4512640c28f0c3130161758e0692af1dccae449558c720a1a38bc21d21f11c5638b87430e29254e1088fa8929b0e5c4308879087e1d2c9ba47ff803244dc04f91b48dcb18fc7e7417982f21b9418f82710ffe20aa4a4c333065e17a45d249478da61b543b6456d8ada30124a2cba714ca14245ce4933806a24ca49fc6b50b6924e601a80f312674c141c349319c3a3e2c0cc8e78925f08441078998925324a46c783c51eed24a61e183c11b35249e2cb83869243086ca4049199d9234dc1e28ec49227200c45048ff8f061b5a478c77d297123263ae873a91631ae4180428d805e0a32456c08f24a522ae3ad873a910f4f1c02f470d8eee1c32431c21727ca023c8e248459b4e36bc1e08dbe903714ec24b47f58a7e125a3efc78122091f462c78845101903763d980dc8e9f0d3c8fd470d8b7e1e8230ac0590176084c0a093c5222221fa2d7c62726a516ae2018f868b0b1ae417e45599bbe20d4955452198d653ba25dc7ed0b5603d21bec72f0c390dee15082fd05f61d6cab64379987e312a1bbc59504ce180c742889e851b) (ReplayFast.packedGroup 6 0x174c1694ce182620b9a66ec6ef09f1291e07981990062291c3de81169873196461c4cd9833233460189342914f242c2b9c64f209d003e2c985d106e6136c32c88a70ae6215c3fb800e999b4974013846f013640041f68080998b061c0134cc387da13d2531c50f0a02298a65fc1871963060c01344ad895a477a653c07d07f1328e117861c992b44fc7de4c87a4ba03aa63ac1f122ad31be1b4814b041131b68ec833098b3086c482412d829a086457e816e823b047409690b498a70c0caba4c49a142178421843eb88c20faa616ca61184b42d4143463783f241147fc86370899307e02383c51839208e018819910450c462c78310983b0584016805e98330cac1044c178b2e4332608c2c9255920ce4199069124d2e6609a9010972f01ec1044ab7972e2adc55985f515752e5e5cc8b970bfe2eaa1fbc3f707ea179c27b4097812e36b2606c097278921d604b8874928f025c4a342b5812e0ad2603c09726d92ffe04b93fa97fb025cad34bf9812e56c25fac0972b592fc604b93b897cb025ca214bb7812e55c25b1c0972a952d3604b8d1c95fb025c9824a8d812e512a333c0970ccd29e604b9506948b025ca704a23812e543a4fcc0971b4127c604b90189393025c8ce4009812e0022499c097244d241604b923091bf025c5db40ff812e03fa40bc09712091db604b905a8ed3025c80e41e7812e079a121c09704851d9604b876c8413025c1044757812e199c9b046ad8e8247822a8c0971b5a0ee226fca790ed1114e3328d068407114c356849c83fb03c400840e58b2e27c204bcccd01ca07f404b8d251a56237c10186cb090611c4499420391be03943b287570dae205c6a38c751a560394608858f09be237c3b287570dae2724117881703fa025c6928203044e0c0468d841317e2154416a83750cb22fe4a98878d11aa237445187c50b9a17cc8648c0d17ca190c21586188827196c17592ad082654c24e4c0e50eae1d9436b881704061d948b249339822343469f80f3183d205e04b8d25090e42723e3d40b0b111d7e5d285538aee41ba2a8c5530aa22fc48278c068aab0af41af454f8042097a0fec1fd1999081e00991f683fb31d446f82cf1a560af407295151a1a3044076cc3f119d039604b84851a49025e04b81fd01da056c2a787650eae039436b855309ae0efc624932518b21d7c0b08d2b0b22272463a41fd81da056c0728c4908e631643af816117f90396076875f01ca0c1c63a82eb060612243b28203060234ac62c8161040e0ff42a9855517fa2fc461682dd0cca0adc41b8b0f003a1f542649281076e2ffa0facb091616140458840e589121d94101830118b203b427e81f503fa03940e7947309fa07d40fe848901ca073c3b28203060203b40ad854f0aa615443e384d70d361a4c5228afc8f8f122407284750eca080c18080ed18b21d7c0b0815b040e0ff41df84c920fa0b746378bfd102e2fe23afc20707fa3164695875f198630b441b87d51076231441f87c7106a16441b780ed02b6137c2a785530aa224cc26b83bf0b8a190c4fc8c4919ba4c94651822b10660b2432d818f11de228c3408cd90b9a1bec522822f0c2d27e662c847519a203cc3af80e50eca080c180820707fa34ac3af8cc3185a20fc3e38035197e066c08b82bd058a325465149338d8e1d7c6618d2b09be314c5fa475f81da056c10387570a9e154c3b2875e81db24cc10382030eae153c2a981f50eca03b404b8bfd02de1d7e1c5848927550446abf88dc81db03b401a88de81db1d7c04b87570a9e154c3b280ed0dae427426b40ed8eca080c18088df1a56164410383fd1f8220fc3e3893301da06640cd811113f203c408a82c117e927e665394e9183104463b2820306020b7464a40ed8222001407680f101e60af46368ffd19611d7e6958591040e0ff47e088370faa20fc3e3837f1266137c1df809718ea27e42e386c708ea2a3446f819b031e153c2a884cb13961a843af49f9877e34ac2c88933040e13f49289325139127c616490c2939334ac5fa8c1117e21b2caa9493391be1d5c3b28109139227c449989f908ea1b5a499c109139227c49928d2b040e0efc1c58a231986328c2c880f1126642940cc819b0592307465f94e919b9288e103838b077e04244e489f1264a00b469583fd14461e9c3d587c3107e305c07882c10229288e0168b4d00bd27e608489f893e307d4101816f040e0ff46248cd116c6122468049c983ea080c084816f09fa153c0fe87650aa2114462489c913f2531c4e581cd29d2073a4e4cc75040e0ff41df838b1392498c66149c9821207d4101816f08a2312463a8045005a0efc02f87a3044e03cc1ba878b040e0e2c4e484db13e24cbc1fe8b63190e019c5118c2493f307d4101816f0a9e154c26b49f1840e0ff46628b63091233da4e4c76504060c040fa810902de13f42a781fd0aa227e451181cd1396272434986a1033228944f883051839288e2cf84fd0a9e07d40fe8551007253a40e78a230465312610384fd0eae153c2a987650dae494426b4a479bbe21b46244a45948e143c2808a4499834fa417588d5101603d2610c85b106a202c078865b255a165c42d8bb510760c1c93e48178336205a072c20709fa15442aa94e901c91d7e10384fd0ebe1d5c2a78551031e06644e5868b19821cf49448c20998353a4836843697d3)) (q (ReplayFast.packedGroup 6 0xd6a6f7cdef04ca38222e0d1e50b8159261fd84ed086d2c660168b189b5740cc6d543f580ea108427683f4ac8f3b1c2008eceac8b17a412d5635ac6a292c1a18a5e9be7591413482651be535de6bb82671aa9591670e964384ce3bcab20cf4b1c16099c774563f9dd6383c1338f5aac7b14fc8534ff9812e3fe41044df1a19a542c5224d4f84d20994b1e8df11a9d58f613482651be93bbeb1e826904c63bbab1ecf3f04ce3b9a77dc6471df6099c9d7563b85aa4532b1cc647275e09a4494549fac6a527ab1bcb3b06862daab1ac34d06822d12b19cb5d06862ce2b18c77f0e7158be96b89feac5b0d1c1a48a5eac57181c306903b1ab158a639085dd0c39138e5a88b5d16ae2d3c59c84e316a90aae1558358ac4f08b4937562594022da49358b60966728042b1c5631665588eb1182c3059e3992b11ce9905823caab10c5df0fe1587e2538446a71f0d6c9c7835eac3b177437c537f80f64dfab0dc1611ba1586635e82feab6329e4ad845ed8bda1622b0bc1f3040205ba368c7770da158563bc877117b9584e050809b258158463ab8496ab570cdc37895aaac1f297452183051491443e01b910ea40b058474b4a7581864812353c6a70a1e140453a560d8d8649c28c8c3670eca1da48c8527f824a009a62ecc5d250a49fab05c6f1066d57f63ad95fcac133d547848f4f1eba3d5c62e9285269952aea558106ac0f3d143658fb8abdf1dfcaf78764ac0b39bc7aa8e0f1e9e291c7ab54998a1e5262b01ce6f1eaa3d747a292af90b643c687892aeac03550c5c255ff97fa185aaf6c5e92bd957f62f686bcabf74a7c24b514d8dee4532ab8c1bd2ae157e616a8337030e060c7c155f78b324ad430b55f5951a02baaf9c6130c161af2aa4c01b2a9157c604b83bcabdf30341dd86bb217157b6194825aabd70cdc1ad55e987d21fc2af3c3552bcb184405655e3961619dc5c555e196ba2c0433b8b5aabbf29e483855dd87160f4a99ac097077515be2b782330026005c99a83b88adf15d42bc856f0771398e009801b1cc608caa65c21b03991c8e39186eb2996238aaedc75b064a0bfaaecc4b30779575e303877f1c4f18343908d598d7a1d92323ce271ab20f1c32355d5a6120822ae7d5cf07a5574e1ad95d18a8611c445d55cf897e4b3aae6c6b911e1572e3be8a22ab934bbca0e4e2f971a2dac5bb9255170d389e7138e2f078a355aae3c107004d2e7e5858b9f1411468e2ee91918de2162258bcba7162e2eb2598d1a30d7e162258bcb17142e46445984d2b9a562e2aae2c99f132e46cc4cc55c38a7a0d6aae0d281172556fe5eb805eab7700e499b54fb964e53ec5c5529d86c602ec94e55b796ae016450455b3842a257a271c50b09c556c63338496ab5b00649fb42b185620cdcad5c6f50b11569e1b58c0d2091555e7f686cb1fd155162c7954488db1bbc2364dcf9ba6352c1e38dce89cf139c996523baaae41ba719ce330d9638ba746c53b086931ee0168c7a8ac70c1c58f41c18382158c1124e8983921e72741c5ff247535ae60683b89ad335a47448d6f07863a326b4cd69078e0f046b54d699ad20f1474155999b0a3d641e28f4c8d7b1b0435e8588ab0f0dac1288327200e0822abfc6ef2af7400427c557599ba11baab9c25f0b060aeaab8d2f301560564546556d8bce1d92868d0d1270d555e2bb8cb8aaa71b143b2554b8bc21622aa4c02102b1551632d90c4aa2f08245f8815901fe125aa87c32706ad51360fc81ff216a513482455078e421cb43b24df1878e37c2718ce311ac60f1c72a5501963a0c145ad507f9c4241fc70d54ff894e1b12a7dc307141153d61a68a0e823b07c40ff811d02dd5386062941a895b013425654dfa766135aa6dca5b06822d02a3ac219039551ce0198fd8a897196c33d53b9a7723872a21c6cb1ef5510667c8bf7078e33ba9ffc1bf043a56ac26b4a27848a2eda08bca27022d4fee0a89076a7b718743738588a78b5284667536d9b2a4db47c653b99f163e1473c8a471f114eae9ad86d692d70244047896a9edb022c5274d9182d605b41044929925236447b6536d878a3dfa9b0d4411c294d56090925ca667262c1a1899ea6631b2c2c79552a65f1cec3ad85b520754c965fe8bf50c394c2625483d2a60b1b145fa52db866a1bd43e347978f2e40b2963d1d90eb623c2958c071014d3df61b883731ef94ab63628bfca53705846ce5281965a0c1c507527d96860d0c5c952318b3a310a6d0cda11c41489e03893fea3ef35dc0b08e60a0db41b47b851df82c2272a8ecc695233b1df439c516385ce54528abc2530f8f08bc3e3513f83f2445e0f881cea19b1d6c3a886d6a033406452750c9837e06cc10450c392d20d344cf50a580e617ac844935507f53e06112820886fb16641be4d919f020f1c6c8509d8432210a83fc3c71aa941b67c583ff1f091db69ad876ca0d3401c5fc505b8e4a29e280ec03b085202aa60ac58f005a305280cc34d16b93fe625483b69fb316449634dad808a16a496d4da18d9638926a3ca8d015534fe07480e7041134d683f92b09a5f07e40ff81069a570c145934d25a6fa2a2a690c1fb03e6073268ec6ef09e515ce2b9929e976306645d84d1581fa05625d8c5931761343694d8a0a8e171c2c3848fec9a0f1d8427c4d01a0520fea67ec9c9056d33de1ac8fd906b533ae2f383fa85a7) (q (ReplayFast.packedGroup 6 0x4ca2510d22114415ce670d8e211bba03b46aa5737a97e567c01c952aae6b2a34a9a5733941e0d0c4fd508fa11e1712b98c68b0d3a16227a1cf47080a3d0ab97cf4b1e8e104470553438e0e4d0ab96cf5b1eae1044707559fab3e3d12b95c1ef27254bee97d8a0e8df317a437c5729acae4ebab93c0fd056d398621580ac9b9b39846e682671cfd5c96ac38356ae4745848a05721a4f2494ab8fc2d726415c764e486f884ab095414354d98c7e1cfc06994d8a0ef4ecc1da90770b660c02b8dcd45281a0a1ab8cc591187d4d2e685931f0fde023c9a5571785fa438417d4c3f987e227ab8ac63f2e2512b617e84ad05f55c4e0698286ae234ecc0ff90490d820c024fec9fd1c763872b7bc2532ded5c3e2ce8d44ae1b1d9460686c4ae171af417e4e758b2216547b34d67805e00d46b34a1d943a17dc50f4e5f9cea397c1338dca9ddf17dc5184def9dde37bc70b539da73a2d9ab84c1f9050d4d4607e82baa5ff01cc057468385aa0bf233ec075085915ae341856b0cf9302660480049f5b192c7d68cd2a4ff17dc3b99484a4af04e493f50ef8a02495c873889503c62214877424381ce090a7d4c5f7042a1de42878fa9069a4bfc876889b0d961d249a854478502511ab81c3e72e0d43de87b9702ae0f33d48ac57058a1226d2b81c5f70c915c060458c88adff03f415c56fd914e560c97e4bb397663d12b7dccf5088d32c6198833304a232c2275c437086213ac67556c58b065b12b6dcb5d16ae14045aa433f967e0cfc5c64fd19fa238e671c96daadf3298414356f7a16a2552b7ac32906b1236644688d8ade7562c32a56f196062dac1a58a50addf14bc21b56ed8e4a1c646ac56eb8c7e4b3ab74cd390e8138e62068e38adcf024413855798ee255e2b72c3a507ce1622b5bc6090df221d2afec1f72d6d0ac680c8aa08307060c15841b1837a06c410441018ec657f207ec0fd02015b8ea6d8aacadc35afc30d56df8c6616d2b6ec7670eb21b5aab6c59917fa1c6430b45e38bc60fca8c2c77d0dad030e06191848bc7178cab64d358ba634d2b6dce2b080e3e9a343c68727ed56167da95851fa55b66a0396d7869a2c42b6ac53329455b4e3be93aaada31df439d4d5986d23562b67cf8b1c86065c749558588063912767cec71bc2100c7674fcf9f9e56143b24c498afa15dc2c18c48ad9b0b5417d426182fe0982b63c7632d8d5b2e22687630eba19c467a44e78862139c21b56c988ce3472b63c75d0ce15b162bc8616ad874a7c17356c1890a1a3ca99842e89df33d422644e989de13a421756bf8b321c945fe8618ad7b1af48aa56bb818a541ab5cc2a106615ade0f781ca8d4f155c3534413859e104a610c2c9184158b63ba8b8686ef103c1bb4afd84322bf2a03d62d280d538614794e0906700d44194ac18a1a2b029e3c0c3278d49a63bb9268ad4f1bc4b5356158eee58521f5c6f307d5330e0c48cc2a287053c8a156b582965242030d30f00c1438602690e0a8c30b5419085790aee518412f5115805a445211cc227047143162cb90c4a3d700bc8f543778ba60dda932c1f903e20734b294eaf8b523aba06ad26501a91e5e1fe8796ab3f567c7ad5649ac9210c2b58c43107f64a162918436989f5ac45c640f5989e4a1407a56b3a8f61dd45c94fd19fa2390c2018fb2ad632c2c1a58a58ad5f578c5c656ad8d7a0c0200fcad915fe2c24585801f16095aae1828b1ead533d6c7a2840b1ead3d462008f508203040410456a785520cc2b52c7071eb95a8e66b8cf9081e306a381c021030e1c0aa3cd479161d5a8685685ecad3f2bac5958b7d10ca2dd2875c50b21d5098603d8260a7bb4f742a150eb8eea43ac9fa52678eea499ab4ecdb51f660f1c7f1569b8e7a1214b1853eba7d62abab4ccdb502c23a4a598cb310ec95a5ea038a8aad2b4d1c5455407a80e2ac2680cd010b115a4e3838dbaad23026404f802698b30d7c62c8358ad1f143c56b52b98d724ae2b46c77f201e1844b45c75d0e794dd64f5850b13b94b1e9ba92c6ad130484099802681d7086c05180eaad0f505439c5685a7ee1952b41c6330d0d52ee43a8bfd0b321c6430e4c6f98de0c8c8555063a0c60d7a301c5952976180ab40c6bd0b6947968da91e4a6eb4dd435a88f08d1318c4319868927ed508ea119147215959fe8088135010159f629f81ccacf706c469f5679981a4cd25d0c65520263f22409c41b102529a62c88dac94c7363c79981611ced25164a28a6314d2140c5d05677844603aa800d00109e9341e0fd8d06810307dc0409008aceb58b452147ff8ffe073ab39c341148559c604c809f2ccd59be150832eacdb54941de5659acb23642b35c60d0c0e194c9ad93ab0e3221d2b34c6f709f5599e1b49009004e082408082feaccb14fc0e94a75a96242c24fcc0a304364104a58913701d627e453a56638146598689b94caacbf0adc8f455f1876a37c435b8bfd0d11415689b904120aa57c2b2ec4b7076d49de93b94b0995732ac24b565ba1ba488c00d83bcacb3443c89b45c18b221702893d12709ad1afe35f85b497672ecc7ab4e2786d2194c32886071c4d53b634994ecacaf469c13293ccacab1d643b58654a72f16a49cb8ce8aca3594475851618ea64582b29c35b06be0a8419b5651805e36b2af5c2d52bd5593e80c817f2c65593624483d2ac970b6435151e5997e) (ReplayFast.packedGroup 6 0x23c2ff8e4686ef52fc61f83768347068c68a88e7205a13f482287d70886346a3ebc3010c0707bca404443a91a023c4e743efa41e03561e991612caa0efc147822501aa0e941d390130efe180c0d187d72abe239c81684850a86121c221956107de4bf44ee86cb27d65254851808f2e711f5e26e8b33045e08b417e82a522aa0fc42c44603a0261dfc8b094152caa190c1fe843708620fa424384850886180c3eb89dd27d658d46ce96432e71277617380fd1f051f5e198833501fa07dc7c191648c07180c1bb40d587a64584a0a83bf051e1f5c3b7877f01aa068c4ee955f11ce12142a184872ac24bf436589fd2146373455749dd851e190c26e8b3305d24ecc94882fd291e0ef49858c3f0b4636747a88a6312c227720d1d4bf1bde2a8a06ac28f044a51541e9839522c25054b2a83bf0c8610dc21884fd07aa325421d8335012e03541049309077a11c42439285090a15d42be85a307f60054032954904660ba415e8ba1205658d40d1443ba8aa05c40fb83011a365234a7d855d112a225c43087d30876294ca828b76992b37bc5558a33154a2ac464a8a848faf0a3c11291612caa195431887d7183231a4473902d19763f3c50cca1900f25752634c4dd166608bc17e82a52159306632a86310862306403e964898330f4cb2a828f1432025c98480d504111f5e32a9455282a0efc32194bf1bde0ddcb4d828f0c862aacb4b940715462abc117843728f642b427e96a7034517c614583d322c213ec1df86432b0640b42188c190be21d543bf8d15144231a461f87f102fe1f5a68acb3309ba4a4417e8301045a0b6cb954c698efe560c218902d07a60efc3218a21187e3fcca278c6905b648a473185752bb131a63218a211dce5a945b545f185165054b2a8655181a18c4a23943f002a006c010807b2de61f1c19993b30be20ada60cc4fb0516560c21883d3282a30641d1863520261fc4a88877f03f2574419984f92616513c98b4c1989f60a2cac18431205a0f4c8b083bf18322ccc26e93b325220dec63483bc98330a2cac18643144230643bf8c3f2ba2193c5b28af51ead306614594152caa19546068631288e50fc00a807b0f8e0ccc84296312de1229e68a8c1889f70a3c01c84fb26c653a4a4b828b2caa50548b083d3012e34c480a8dab0386414c0ff93091f3a599c17e8075092e0b544535053812e2a341048bff0156110c2164f9d83864d8c1e9809703fe4c24ab8954900124942744d283069e1d7a6d5c03926c650ec9c74d31851e525c01c936307a6025c9b781c91d1254d450d802126120564ac5900f2ca52b965078309172528a6a7d89cf0a1657024e7d48d29f6085c2b6900b0ab515b610b918b24a62b9227dc56d0072020c1df828f282a45841e989cf015a4bccadd80ab245e019400d807100ea28a4ac596f32a4a1dbc3bf83bd0aea15fc2d1906f09f604dc2378d31090a0b740e782fd0416346c599948d29f641b488a8c6b0ac134c615e864305ce0aec1748ba1187e34c46d58ed7242a16b445790510b8a3fa2698c643206a4144b2392150fda16b446288af0b8a3fac7ee87f31d2930feb1b8aa2974339dc6ca9053005e0e1c41a88370b5a1f5490a85c51d7d28a601c828f015601d4a0a80ad2b7648bc1e9965501064ecc98483a909460e8c68d907d16665234a7d8a8d145234c410b81bf20da445492992550f6e58b48e449cf87a64584a0a856d00720a2c041828f0966273c04e853d22aa5a342168d1b20fa5234a7d9583045e04dca738f9d24a2436c3478ba12dca1dbc61f9721222b57041a18b3c987f0ff41df8c3f1b393e7623a96c2987f0ff41df8c3e9b3b3e747bc8d9d2e323b0261fcf8d0b1a3d0a4e7c3fd07a60e54a0a965500720efc147864328aa02fc4e7943b2a6a4ac450d958b0ede1dfc19a806500ea5524a92842d05d20ef427e8471090e12142ba85a320de0af461f902b214658d497d855d2b462a9a61fce7720a63d447ce8d9d187e3b0273bcf731cee363c75b83751ea703cc88a4f518b2a0e0441a88370b5a1f542e28d9b242a3afa7a1cf8d1b2a3dc461f8eb88adb0a2c259856c9c7714fc2b48119265134061689342924b38ec7a1840b1ea1205e91792db0eb616d22b6c039077e0a3c321941507a615b405695bb2e6e02ac9178a210036180cb7981370efe58dcb4a456d87a65054b2a8039077e0a3c32183fd144215b43b7877f102e027429e842d2b06180cb9e8923824606ac04b80268c07248c77382650ba6180c7a249239dda3ba46b38ea2902f00e4147864328aa50eca9a92b1280e01d419a842d205658d427e81a38aba28cc558897712462a6c49281a28adb190c1df83fd14420f4ca0a9655051e195480989cf2de630343189413013a14f4026804b245e205cb46842d1742060486d8d0108ea162c11796950ada3b9e7b38f4b1d6a359e6b3958c8adb09947b28eed1dd2359c2b64e3b9e963d8c1ff8f52945308bc81d96a10d1a58c2510cf3d1b063ccc7568a1f805e563250dc2252e69286632a83d3012e562a4e7c28f015a02fcb7995dc8adb0e142b68fd886ef360c7998f3f1c120ddc77349c7a3221d6c91749659c76273c5188965144228a24b0c9c7143e258450d94a7143137366e6929b1b9a05846bb57418bfe1b7c875573f8a122f42b9ec1f103de121c33e8816ae77121439c52218d36)))) (q (q (ReplayFast.packedGroup 6 0x2ccc6fe8dcd2c52177c17d9265010130661ad836728aa0ce432986510bde18247ce9115229a5c2c513d4fb143e13f421795b12dca289a50fca1f2b821b74b004a27ae1a1b6450f84fd195648f250fd0ed2b81019e1d4837d01aa0f4c32986510b3a0a2c11680670c0e184459983692c564ecc35e8d59074a41b418086eb0bc625860ff808080cf0df406a83d30ca60efc0338b3306d2419c347406780ce0ea4a50468f9f1a3dc42c88f4280cf0a2c1be80d507a6194c147806719462ccc2f085dd06d20dec151887520ce0fc43478aa287e30e9c1f88f828d1f2ccc870896105f64c2c7f991f680cf08b414580d50b3a0ea41be83d30ca61944304868f00ce346c1b4837b0d7a0c046ac96bd05fa07fc04083ed2e39019e03383670ceb58d46714067a8aa0f4c1ca83bf051e19d4033963521860dec97e94fb12ca294c52b95c1147a18b405d92f892cb0d34ae0406780ce5ce233ac3a5074e53547a38487024a10bc1f48f8280cf18242ce828f00ce4c44985970b291a022c7c895c114ba19d47a14067857a190c7a38a1f29aa168c2e0947308ea3bc40338e768d1f16749478f8089f75ce450f947314c50ea61be80d50ca6194414783a923f6579c259828b045e08b491294e905c254b49b18c19092e0d6c27d92f325864b9caba44fb851e54b4a4b8339010617bc304809d1dda5af41028d1b291a53ec3f8827310021ee42b643a986fa03541e986530ca20a3c2ce828b244a0ea427d86070c221a8488080ad25e6289c77444fb81aa1944329837d051648941d4803907a60a3c27d92c30156006cb3644fb81aa0a2c912828f007254b41be83d30ca619441df86090d1e13ec4b2836918e233e468d963519de5c645fb496581aa0f4c328865306fa0a2c91283a9051e00e4a96868f017e54d4a9283bd0b66168c2bf842b077e5adc661845108ee11d42e0963521464beca3b8c77154d17061478643143e17045318f7b0d9625922e0cfd90b8200d43658e80943f366c75f8f771cfa28660b0926287530a3c01c952d0b3a0f4c1df864327664c241d484a71666346c8c886110d1e286cb1a8c7119f233bc50f8bf686fb035450c859d06fa08cc00a8d3107fa52a45d985df25ea556a751cea32bbd0df606a859d14320f4c32986511a620ff4a548bb30bbe0df465187350e3e332460690b89a63286469851158ca657b4606965aa17342e481d94331e8d44064f891cb2d4e16cc362506d8c0e194412d965b0b6627c2833cca325ce4b0c61f8bfd06f653fa6b3cd531c1600bc6b38dda9f0318243298651051e560c12d825d217e10bc1bd8f9d00f6552429e8f80a0a701e41044f9d8752468c5984d678b52359a7a3c9c914f20b9a6b3ce151fb2382a50cc0d507a619441478a191ace0ff405692890072579c05592c3003601bca9283bd261233240d84d67851e2864a4b80d507a6194c32883bf0c860a2c912859d251200e417095e718320d6c6b38eed2c5202ac43a952521c22a32776c0390b3a182404e96bd1dd9359e6388cf91ace3352776c09d051e00e49b1928905c20b54a7491fb07a6025c7ce8f8317fe041c1d2866729a9306601c936305aa0d9c1a78337143654d43ad930905fa552250cc0d507a6194c328828f14320ff405692f3051648942ce9289007202ac0388c191d67181c8d78a271dd24c447598ea29dd31cec09b875b2b7a0b9c18090b69d47416c38c8c0d217130661fe828f007202aca92801b07a64b0caec4a1981aa194c32883bf0c8628641458a21244a306430891af15463fcc7518ee91aea287c7764a2781060714397871f05ce35645134c19851e00e4a96859d0d1e30fc96189c68d1f00e4944859d07a6182404e842b2d7a306409b868f03f63ace0f981ce8d1f0f4c75982e70d1e11d425994d52e1a0eac83391b509e93acea2795fa983305fc19789c7054e0eac7c14a1987a60efc1478643015a3984308860914422b9494484fb2c6a428ca3b8a1925f52b967a38f611b12287c7594a19943212cc5534a198f92066c51944fb845a4ac4a9a8021017e0d9c3e3837b14360ea40ac40d589f6306406a88e693bb404417d468395ca2c42276cb0b14120c245c540d5a0a6286460c83fd01aa13ec147965522c2557c0e084ed0efe37344ee8d1b0d064faa4eec1c7077e0a3c32184852ac21b2c2e488b5118a277417e82d5292a2c3c04782cf1ba1414e60c84fb297d3f3eb978fcf081a103c7b14fcf9c2e102c7094a19983213ec50c4c95811e02444b44a19992a40b2276c3fd22c2239c81690130bc63f3c2768a189fe72b8c11f8b3a9cc71bb41ab4dcd86b6440468ad63b06bd306606a84fb282a45841e98d151b9a398c1458c19074e18d4907900f1ea1306621883d5051e10dc0e084fd07a60e548b0941518321dbc3bf853d087710ec9c74f5186b657e41af4d15a2c2035427d8dcd1a2a398e26e86831665373627d8d31877e190c5d04d1588623256145958297433d647a28eb12b1e383a5bbcaa5150a468455449fd83a64c442b445f1946602344bb43ef9c363bc41338f7886ef121c2b441a38eb616d48c841898346150cae8818904b1068eae8964527b9035627d83bf051e190ca0a9161051617c406a922f07de068c809877f06ee3454aaf88e7090a558436585c9116a23143eb89dd1a351f5e18081f70fad27764fa948d0ad6) (q (ReplayFast.packedGroup 6 0x4f7c1d48c6d856238c256ed3291f9e37324f8cca513e113a62e080670f06190c56e8c6d0ca201842ce92892cd608cc145835f06b2005400b817f244633f492284e90c3931b656e85c100ce1e0c1458dff00ce1e0cb4283590f061b4c9a78769002a005c12e8ffd282a31b271cc7830da652ea6ffcca50ca92cb638e894695bb17040338add1bfe2cb4664966a965b32943c18b2d0d2241bc7e786d30e365a8c3b24dff95ba0ff42e08dff0b3a4a24ac94dff95ba0a3c1fe973695bb190c2e08add251201c256ec6430b82019c56e93f7265201c26e6ce3126524c4473b96971a6312140e94ca58c6218ccad64b2da19a58c256ed52f00cd170603387832572019c95d85c08db731c45fb944119de329402285c90b520bac9c545c180ce0a3c15e87830d8e170419c8f631a62542c36b86b30d6a0a2c116822f261a0b549d58dcd0bde59aca6a85df1e862b744bb8aab042e3ba47678e39152a2ac41758eed21d6478c7328f1d0db608d256ec28f0b82019c3c18f631a62542c11686d70d6a1acc6e694d51e8608bc9d585df2cd60b5414583391dd23f4476795d3069e2cb456e89991bfe2c9a56ed74127ea27ec4c58add11360854047918c965b267c5968dff811e0bac6ff4ee989923ba2703ce551c0739646f493311c0d37967018de51c9e4cc47294f638b82019c14787831b9a59ac9ef82e32a161b5c35986b529aa08b46518f430bbe52a42648b4e8d131a2432a4f43815a275e055801b2ae1205e7b6898e8b83019c14786890f064b1c698950b0dae433435986b51b9a53544eb8f43045e328c2f085df099203446f88d491dd22a842e090192c66593c40b40d18fe25bec06883ba9e87019c3c186d70d661ad4a6a92c70c86328c2ef94a900e13bb64ec8a851556084c02c80b921ca4fd2774c28f16ca2dac145877515c626445a78a0101723b9e02c821721ca4e1a759cf651ed61c247b149d7815a4bccadd922f176e00e417380ab036e275a751ca0f165a267c02c8d7105d635fa37cc32d0df13a0699980592e6539de73b8e7da74609a49b04e7786fa09a47734e319e7a3ccc6c183c71441389e13193cc9b9b019c6b3c6892a5d34c634d806688033dc47c284011f1d287e6108d7e943712d4ad891fe93af552454647d78eea570221fc2eb13ad0ebe9df934480cf019c2218a1b0886019c14787d7075e537ca46962f1666023c9e843af8fae019c22183af05160a3ca6f83fd20fa5234b178d4909ae128c21f83ad2d82273c045843b0a7a24324e7cde11c5639141bc8d5a887f523483e843f139e34c23ebc06708860ebc1458651051e020c01c8a1f015654943eb843f1a91287e1d7806708860a2c329865129be10ac14780392a5a4a24041962f1a9210fc26b9525075a1fc4a9a94d5040a04dcad8456d8ca6194499294bb092d0ebe2218067051e15b450f84d72766523468d83af1666023c6a7d027279e557a698c08b087604dc0d48496939f346ca4684fd0a7a273c655c08b087729244e2830714b90ebe221806709ae4ecc68d828f0516287c2b69655282a45846a48437086246f4514839509fa14f41ea95830ede2e847a883af0875306683f8d4f1c612e86b2b8f0094530354218865520264a1400d8fc8944f520c5ad4a1ba9be346a2b6c28b143e00e42218067051e15b4055801b01060a3cb2a8d4901aa10fc3aa95248adb110c03384d7276641f41458a1f09ae00e4041828f2caa352425184a9087e286c31a83af2a4a14f409b8027236a125c16e94aa887f0e5483b948d29f615b43d987b710c2226c92793e50e8a2be421f8b74943f110c03387d7a9be58ba341c64309d30ff403844438c864f7c7ac8f451d6236142c892f7119d0df66b38e14838353a49b79120836b149c69c40d5a82a35248098d6a80e34f7c5d04067851e03541be80670d0601c4033837d01aa0f4c3298651051e0a2c11684e9036a389c50f41b587fa1674b1492c325ce328c2ef8fd109fa574c0e081b508860da49d982a3012e0fc41de44e987fa0a3c04195e70156006ca9284e880e3019c1be80d5051e01c4341d28927d61f5ca4a407180ce0ff41be80d507a6194c328859d00e21a0c3038a1f06d258ac35e8d59074a4c9437585e31fa1287e1478d1b291a1f5e0478e451ab637840768e2a8d0703541e9837d00ce01c42ce83fd0ca619441df828f0c864b0c973861d0bba177c7e884fd0516110c17493b305460fc424283bd0082561476785a9047616b445785c90b8a1644b0344439a365234221808f074630a4b8645c1ae72474c7b840718b3a0ff43298651051e020c05692f32b7600e414580ab003601c4a928eb309d30ff496183bd276628a21d4c3fd0c3a0ff42ee85df27ba3f42033c37d01aa194c328806707521674944930d20fa1374713860906b20d7c6ac95db0a7a40421d4c06706fa03541e986530ca20efc2ce9289232e41f426e93eb06d218443048ea30d7a1f5c17e89c929aa168c1d285c12cea0d34341406786fa035403383a91c4e184459943a981aa0df42ce806705aa0ea4116828b05c20b8c19c83d30ca6194460c834f22fe13a4040c2fd05f61af40ff85df010113a62f7828f16665234a7d821709d207ec0f981cd09fa14ac50f44e9a9f60a3ca46821707a612cc29e8497144e56c4274970c9833167416a822d05160b841718c191946) (ReplayFast.packedGroup 6 0x239a0c4cba12b0606244714919834601841478c1906be0d6c5cb82d5213e31d42a193d112320a3ca0a8d49066e0e54ac1864f2a76137c4c04c19a34e30fc8618b651832022c5284c199832560c0c4864f09be393c71683c71abd0df603084c706fa2b94550437d8c5a0df40d18061051e0a2c572806720322d3cb9c835f06b60b54171854311c63794ac1868f1289150e2a18471032128f6b6c9674923326ac0458a6c8f2b1e5404584b728111e564cf850f12d11a3e1ad86f7144118b60d196ef0d1d064e10b8547280e0ce45458a85156228cc552836501721dd47de8193068a18b444a87951536453c628837b072a24641768a9493032604045867d842e297c51e867d14a526064cf898112d2264c49795a4979b2e341a68a589453085c90f468f83460184147941522c210c48a0868f0516560c51091a71742285c5558d49072a0efcb2a84b714522a9c3b7924f113221f43158a9494432e5c84f938e8d1f01848b09141034610c4a0a83fd06fa2b9455089f10516560c098909f271e0cd434796351b3a35dc1338ef51de25c64752468f866a58d4b9c437d8d06068c030828f0c8652fc9ef837d0996019a341c1a30d0519f605d956a86fb4d841be41a3851e19f4af2867d0ca20a3ca9a952500c202b430780bf0ca62b940d18ae500c2288433e8651051e54d4a9280ad07fa02fc3478bcd05611a3e8d3868e95cb132c0304a218c8619f414780ad07fa28849ef8ae500c2108c26384cb128a0ac4327835b1c612e5e170835e8cfb0a3c0568a210cfa54d20d1d65d0345288614780ad00c228842159655051e00dc95891ed00de3642510c28f14424dbc1478a2123f6505429d8daa94430a3c05680610856108463a953b282a0ff4510909f051e132ca1d8335017e2e5c5e6d65d1a912e5e812868e9443018484f828f0c8602b473093df07fa50542658a21204a50ec19a4b359a562c2a56ec77926b21de43664221844221ba512d03b0e710f8610c83e0942f430c4bb4a138d7a4502503d007212d27c6a808b00938f2da4b558b02934301dc5cb4979823a0a1a45dd5831fa91396052809d200d0f86095902302dd07d60b58a8d23d9069e07d8b4c83234534ac188ba80cf17044d0406180c2131403340dba9ea2712033c06703ea0184147859d07c2036c0d3861d032217742f0913d015a3d441af84e509f7054cb6641a781b60f8403386510b3a01840fa8787051e14e430380ad034e1396599962f09f64f420c8c0db07c2019c328859d00c207d414792c325ce18742ef819101a20ed46a48aa1131e289cb178b4f011e0decb19913d015a5ce20c8c0670b3a036c30e85e125860f84328806103ea1e1c14793b31a3658bc4bc8d49234e271c74084a718022ff206dc3e100ce167414580610bde07d43c3828f2382184430489f120fa523468d962f087625e417182d51a92022c4b2930f06b60e5413983670ffa200443e87d90f7221442589115229a036c27e856503da57acb0584970db2114423780212a6a373c217819107aa1394aa18bcd0c562cd24f8c6bd060207bc89249799a3658bc21d8965234d1a1e365858f1631069e6ac86bd0e3e50ac18041a5860e2c6a06dc20f034e06940f1817701b6550c0b08a248c67129cb864631877e50548099655148a3522033c06700c21e1c32a86310c661a1a36dcdaf116113eea46808f1a350ea6812973880cf0ea4030806703ea1e1c32a901322c231a4473902d0a3652da0fad3df0db60ff427d8061051e07d4a548bb30bbe32ec1f0828b0b3a560c30e85390e6a170484690251c1107d636d83fd03e91da6b198aa08db71b6c32180708db713ec0308787051e190c9ef86db015a14e48c092c323f6288461f859d2b7619444e346db80c21e1c27d864327be0a3c8e080bf0c1e1844a9a86512a4a130c25883b718da068e1478dab03460d6a27dc3a900ce13ea2e0c96b12f113ee14786432e6e01c21f0c4c300c1019e030806707530184b77806123820a3ca9a8075290d0c9616a908283eb0184033c28f227a02b2030c5c107c2018403387830b0a22c435c814f0dae4cac192876915b901861f08339075217040338783051e0a2c6e685ef0ca20184b35859d06b20d7c119817f002a005c9118cfd23d24534b14853d22ce132410584e91d4657140fa84fb06062c9c8d98b2489f7281c8d98a0883eb27bc0fa80591b690f8603386db0d7216143c186d70b8222c40a7932b13e21994339815303fe4ecc1b483a90c8639dc2f7865110ea38e480d86d9065a0ff4a6a848d099212142d1893f2b7a0edca2a87f1084613ec627940716024f344e7826315220f8493344fba34e13ec4a28a1724ce284a73bc0670db61ae43c185850dae19942cf90ad0ca91b6e0338dcd0db637feb3586932db91b6e2e08dcd0516167411980152446005c009931325120ea403387830db6542c36b86b5099252e427446db80ce1b1c3218ffd0db637fc1fe8e389bff019c264848509d2074c8d393cd280e273c1318a8a9b9b019c2e08dcd07511b6e0fd81f306ce1b6c0e5949f2d2937363c18655202659549fb859f0466004cae780d509d32c044ff830316390ea62e080670f0613a42c288b10d72053c36b932b0ed20ea41928addad06288a1d4c6b90b0a1e0c36b88b1029e4cac4f881ef03ee1324242848d039e167c321932915ba))) (q (ReplayFast.packedGroup 6 0x6ee0dd8f7a803f007c58142c7858e39941688f2a858f0b141638e98970f1e646744b4b9b3e3e7cab38f7a95e307e40f881ca95db3ed47638ce91b452b96b0a87750ef62f82066c0cd28b5081e10383bc95533f746d983c71f6128867f58fb9078e36ea464c7551191285e3aa85b491571d4c45545ab875a1afa0ddc5ab1c4906be0dd81af04110e8632c83a0938f3f4c1e38db093030dbc1ba8fb092a740ec39d466d8cda48ba48cc1971c9d12be0a8818d004e12bc025820890872d9c89c8b5e8e9f060427a4631854e30b22f4c42f088248f22f3c62725c907767a481dc8adb1d6c3b187671661156e2ef8ca68a9f30342c445438256425a271c6f52d71110e2f390368753142c0e0c4ff170d062656c8aeb061227b206ac2cf1a8501c62f4832d0a9e2eda030c071099a0182038c18900c204ac038818900c2086484f80d52cf904a63bf968681ab0a3c0308189212e13940a396170432427c63a8843025201c401c906f200e15e403a93e708de07040c4807101aa0182094c061031204a4038819386aa035629f909a80e301840c4812b00e201840c48219051e427c63a9617212e21bc42183e10326110c2a183a901aa07341ac80392b7641bca7490070af201d438196690ea21d74b0840d589fa01840c4821910de064c2218d2500e2585c1f0909702920a3c06a83a906722cd49d3828b042e156c4e388971136023c3fd87b704e6462c2ff8aec875301840c4821910de34941df83e1212e0a3ca3195bb075241ba221c061031208640389097213e0f842a18443039a018427181888a870efc96193951a91110e0308189032601c410c84850a8648cc2b6844321124f34aaf9561204e4f4436583c70c622aba221c18900c201c410c84428adb062403080710432150c91983e115460a2c22195831fe64f3206ac3bf0f0e03522a1c18900c201c4271c219212e052401c926f00ea110eb0b83bf130235221d4c575272a5ca20c9d3df00e30624030812b00c201c40c48219213e2b94b0b8c75108621bc0c9844280e30624030812b00c2062410c886f07522b944f8807115ca01840c490970432427c0e684e5029231d43a7962700ea4604a0a953b2276138a1d4cae500e201840c490970432427c0e684e52d522d3a038c18900c204ac038419393e20f8497392c31946194c956407180e20184b0b81890432427c63a884307c24b9c43792c30d8a0184b0b84710b3a15b2038c07100c2062410c91612caa45040c98129035e465c4f8857507a6025c6c89179019a51120c9c19303120ea4030946322c24504038828b051e086429384cb090a2d3c550898f13e2557c8169561011e48cc16a86cb1a72150c578823f169518c61338fb68c5b04aca3140718752190ca5f8070875301840c481c5039200e484b9007013a01d40399415245e132c5a78aa12c6610020d1d0b51b21064e03083e10313062431681a30e6a1844306962900c2181c5098193077e1dfc6a4865107522cc4b8695ef148a199c00d804b2a76556c92f879f20ae0d5a0d1c63100c20624316860d0c0e284c0c9877f03464f7c6a491a7096e2464692828b20da389c9e8491982621a8417384970e76041485b467da60e3f42318c62d03121c7c030860d03260efc6a486510c62465c1199617002657ba318c62d032619446a481890e3e0184306860714261dfc25b84872c2e3d1cb86462d8312064c3bf8061096e18c21d4c3672c2e0b841ab419395ca064c31681890df6068c030828f00ce0ea448c860d0c0e1cc450989f12a020b8433e491980c25c8c14781890752064c57280670c5a068c4f8822f05c64c34a8086fb0cf90ea60d1862d03262b94147806703121dfc03083a90c1a181c50989f10516246470e90250dda50a416e873a9233540437d872f2e724094a1492290cfb4f5c7158e49218e37421d4c18900c20ea48a0875b2c6212148d443a983460a3c0c98ae500ce18b40c4806113e219f41d447958d963f9a347d3f314a11a0e00d8bb88be332542f8467d8dda58c4988909f0d31064e0c481a3032518b60c481a300c2056c1478643032618b457280668c5b38547058d531bb61644017860f808a16a484741938c2246f20c4c1890c1e064c0d18061051e167430e85dd0bc24f3451091a727a2098c2f88aa28c1f01840d181890326167430e85dd0bc2288414784cb00ce0ac470e41938312194c32885ef00c20a3c3078609142624641df8d49072a064c19c835b06ce0a2c987909f18ea131c341862d0cfa2aac10b8ab1146646ccad48aa90db2400c5988a448cfb022c52c808b051e085c52f91b314ae400c3ca867c8c5b0ce44bb89990c5a09b411e868f271e1b644b4821112a6143c8c14953a1da267a316c801113a26644ce899f12a625a20c9c189123235249ef828f00c2183c30486530ca2068c8d38a170d060a2c5d084c7142628cc558834515360d9c0ce8395139e18b45988193075a468a5d0cd49072a0efc131808b279a560c91190dd085e006c1db84fd097a19f44e7cbcd1555260684f8c752a763fe248cc28f15ca2a8440b86838d060ff40d189ce8c5b2aac5538ab114662a547de91cd0c55150e6f68df71bae4cc46fa437d97ae33a20c4c06106fa062425e87870c6106261be862d03460a3c0c48aa30be2353a0c4c37d0c5a068c145891903120d7c1ad82d50a86) (q (ReplayFast.packedGroup 6 0x3d140728f08867b2a6c19e8a32951f0a1cb8a945c8f27165c3c94103809e479203ec10300f9292e3ad87512ad921965258ee889e32194553407d80fa13c45474e7b82562ba424190109b33087c57481491b3200ec2d082332c4e132c84b4d99843e52c4574c48b02dd2b0e7be8ac3128a3cec73d8ebd1b323d4c7c94ac3a83e3c045748f9694772b2c51d8ac28de7497c844825f0de613ca85cd36d12892ba657485bf2d3d2ba65b98ae9165221945bd50ad8c364afc4a94e2d8c3628dc6a28e2ca12f026c3f34fcf8b363512562cbc11f9d1f6e3ed8000957f18a48c34abd83321462381c0730e052ace55f8ac715662b149de8abc9f9f506ca688fcea11f51a452e45078a0e2e026f2c5571bca2562841c87d24c249aa824d0490426266283fc1ff020e0332836d04f2dfa242a833c27f2b0d414e2d983bca0932d14504501b8eea1582780d49928ad37ce6f98f009c8f391c74b81971f1d39de05681bf1a8d33f630686072d021c8a65dd6d72ce92f0695f8a37281a1b14a834b7f84160734a2a4af596fe2e32566c4ff1599070657a850b03812dfe5c98b7f18ee283a5a2c2172b652bce7498f251f6620cc7f34ac1804e2d140534a7f997633f22a7cbfd0a9d04ee0d6813a8c6717743198bfc8ccf199cb8646c18d822d8a4d7c5470a9615345e049718a1e14344d7496d92e225b42858974803300649ad8b62942f1d4c50b4a73a36a571a536c50b15e514165c0850516c907060e08af4935739dc58544df9582137c5368a7f0a0a29ca4d4c9a9136a41244d549a9a03626a2824c5051375406e28584ff136d400e9ad88fe9a5f0a1c6978c2480f301e42774bbb8f3e556a5a2d1b5020d1c8e1b49002880b0ff4391400f880a003a572d3a916e929c63b98a7095832b045dd463b968a4d1a2d5c63b0b5517962ab8ae484ab032c12a42858bca0a12809c21927fd401e0ff967e9153086cb38478d8b1e1e321cfc54911510dc61b8839e9be35b746f850038efe58aa3ffc21b0ffd1c8e39087229fb3455c96d47e585921f927e7d6c529921e24aa94fc98996222a7e3c6230c4a228a7cec263250d2bb631f8aed194d3d96462856a979b193c37591f9177129de5e68a7d1506140453b4eed92ca10ea445c4c311152f6615286bd060229846d74aed874e353a445caed111625845ec842b0b3a50ec61e8ea5045a3b3a752c8c92835372e453819d0336372a318c2a90c612f664b0838b1d4a10bc752859d1116177c30b88c9045a12cc576822512c20a44aee8eed08ee04945ec8c249ddb0dac1739251020a413c85a84f107da0022752c59d12c20e2c259853b29a23bb2576c88b09662584a508137084614f49288aed27ce413c1734aed826e5344b628aed03da0b9c2ce8cdd209d222e261888a94970d1c19d8a4a9cdb36bc1804cad802a32b2721d4470ec92d1619d8349168938c609a8123004d322e61e941c97b3422403f958324be538c01383a724552f365e6850f0a062f62445d31312c20e2c4454c198b3a322a498c9312d9d2bb60e7817b030211ba445c4b31eca25842ce906f282e222c75248a79cda3cec0cc8e08911716748378961085e177c30b86fb046600a400a83fd077e229ca7184d928fe41f41748e311262145c445888f0b5a20ec1c18aec914f0a44119801307a65bac112836b1c86034ca7996e51832229c1634f8194b20d1c5554f6da7762ab27b2c9610a7653442ce8eeda462506c7764f6381f63d8a301c1f70c053d8e9b8866d05653a0629b81d292c3132c4b0468f8d1e2a8a6d5c741052125866d58e81295a177c2ce8d45045a48a424582bd0c361bec09b80ad08ee121c4558f6312c20bfa7b1cfd116663bc27a4d4431eed28ee2838a3a9e8f1784a14917e9deb4bcc05691af057501c603887649d475ba4b8a4e43ae260a426d5ce810b3a18642ef861b1a8a0af46d5848308e622ac75180ad2772581477a8d1b08762ccc62780911c853bd6116896106013a8e11694a3015601bc7514ef19eaa3d747a78f45271a383a6d5c59d1a8a503495f83d3096636aa776c3d31b5736ac1484e8189963a0247ac8f503c61eb2740c59d0c32177ca8a8e81015a3bc4776907d29522c0a778c59d0466005c51b8eed056e3fda776d2bf0b3a186c30c85df0466005c0098d45281a28dc778908d05720bec0ff8eec9de34afc2ce86190bbe08cc009940d03f23bb6a8a84b30fe20ef41e94ee995fe59cc5454285850a42f22adc55b20a6556a767cc2505213a069448e809d4b2c3c24b845109662c2c4f78c77160d210e4218b649d034c4c7404ea38b3a5c6c1484e81acca186a188c6cb062115b63a9856c9cef085c4c24e3994fa141c5e84e319fce0b347c54e2da5460aea713c005217615aa6fac153236137b610b93f89bcb143427f8a769baf468c19a4dcfac0e3ed26e6d48d011a10ea5ddd451177536ae82482869b3b0f147e34d7d8fe2112431d83ba8cdf19bc0828d7c815344fc0544d7d819a35de67a87f09263313c4984d4f819a113265dc3670565329e01380cd2bd131b6524862b14a90f061e08d7c98d33a1c74a83c71ad92f4e0f88564924706dc4914bbb9776141c5e94c4f833606746e84637889a18dc88b4c198d7a0ab49e5909297c3302402f4bd78e923112163c2c71cf23e441648f12979b5cfc5ef4bb7842215825d0c7790d9d) (ReplayFast.packedGroup 6 0x8b491982e701fa4954305809b2bba49447c183ab28014956944822d0b3a17bc08f828f257e28dc30c8d932646177c9a89291115255fca2a90b11f162564922cf371f1a1b2c7c85233a51216740209181115648a409b82fd215e4f0425990a981ce03a40f390a9023e056469f8a8d031a11dc84a50ad81ce03a446f828f1f9e0f4c8878096a09b4a9c8ac828f257e42b42cd83d309660ef43ab80130036437c4918496a07f1584858903e90cf047ca2a8867154503ee16b80fa9c7341f46644d97823e0a3ca7d8d0d08761dec92496009b270a3c8264041808238e25a5c0f32551010637d85310a7614fc39a811f28aa17bc14780d7077e0f4425984710b3a4afc6a28619281a177c8ac83bd0026010486f8233226e0af496d90b11ee22d2c2cb92d31b2e35549c68d92a4471d5c9284ccd81fe333290fc9311465322e2ef8c8aa43732fc84652199e025302905d1e304a20a843b1875d284147fe2c48a6104a947ee3999184934355244d051f78b3247944a351e996ba2d54abc8a4ea3cb17749ed40fb81f6047c64381b918bd478e010801504a230927b2c85b059e3d9441d51d3832e28ca5dac2cf1769322e2cd841b0c3107d60b681f48487090c64551cd8d72461208dc11f023630f28e5c1c30486211a0fac11f03e90d76214835ca39347ec215873523a146c60cc8004a3471cd4212861aa343072c5195195883a1f9a8c8cb3118dd19563bf8654a31b03841b690488c6f18dc81b40238ea6008a8c1c6ed276137964c88ae316d22d9c8b28a0099272a3c39f4841894e59e20e8ccb903a11daeb7c829083a34dfc0e6417d83a205f471845a7a19a1cda22fc7630ed62324b5f82ae887b41dc64943d981e600b42d3884110da3f1c4518d0508be0f6405e843c92b337944ac51818eb21d8439d517983aa497c90543d787ae444a8b5c77522f245aa888c89b03ca444208bc65b01e2045a8bcc1e524311ad636b86550d661ad4a6a5165817218a42e54fbf8ee617d4325494d81763efc4a687b2a2af177cad7514f84ba418a892c5a9001d390e17e86650b1119ae3358e42972b00cc5ca9194a0170a3c5c44afda7662cca542c6a11f5513c65528aa1150a13c454a4a67844a2fc2157c7552d1505ae80580de824f05ac093811b0432299c00d807715fa0aba533c25f04ba42d45fc49a7934e022c533512185924b8a254c4a902b1445e2a081d2a22b16ac26b46bf89461afa5f0c02d17c141fe0fc907ea20301644ec50ed8f0214d43098952953f4e742ff8a9e886b422421a4f799d824d2c7bc50eb8952135a121c11f048543966cf8f7b078e3e7a66fc5410ad122de02e88b719bd43763a995a0835f122c9a04133977e0f4a090c21b03a2048409981aea1635b8c59e9139205542a624583d2a0db35fc79383c71e3941663a5939ea09b18642ef97069f9b41b424b4f538852109c2b44f1788525042774c07323c13b2e05181ca9d0b53446218dd68397086c0e54e8397260d3452e4e3989060f4a0e5d13703952efe1dc84b907792dde0c68008959753442cd8c432b552b266dd8feb078a3f320acc04d02b12a7e2fc8b90950f0f1471a48318b7e503c41883c890cf2a1c2b0886716ed2a1e5438ac9159628ec9f78a9e977b2b545df85f71779287608f828f1d06047c1478a1c9c5b2a949de8aa69bcb379471c4b3d954a294c1a08b3c99bb47f4a688cdc965f143451d433d90ca0cf477445078a1a141a37cc9c90df21d92508d2a5156127de98e8ce8828b2cbc508814513ed36662d4823a998b1674a064cbba6d2171a64dc26304d2326a0d7d25d035d1ce63aa875d0e7131ee51b92bf260931be60683ba90ef01146c146d1a1521b423f4c8770fd12b1679d8f171d7a3e6c9988f9694eb3dc47c68d951d720de479b42af82d6079c6c88cc517c9087e2ce861882e301ec07e832b2ae5047e53a811f013e04ac04c92c0825f1d4c3ad973b2351047e0b88369043e052c858812f023e497453a8a8d243604c4157848d090e31bc94888ab099601042668d9901ae2b0c8d395e1169518162c986051d0a216a561d40719752ade3818aa09253409484982b082e32b140988a7502e2584c86f92ef213e585c63a82bd099a131c26584b71b32087c1478289045e589c032807300ea35f47fc8d491252121423a86a109ea0ac45614929851e0b9c716892905622ada494c28f254640944944ac5899a132c0b88d9902b6035c5628487091a4c4c8cb85690b1631ec4f882b12d523ccc8268d8298f74f7c8d38a3d1a492b162658a75043e0a3c01c9289265208cc2ba857918ea585c960972700ea4ed4144945318f51c0e1a38a4e82e329d4073870302620d7c1ab86ed06ce131c0848339010636640ad84cd1b225964243848d02e20ff498787370ede2b149ef8eb11b0a498c7a24ac5966a4164b0747038e0629d414784b72c2e131c266859d2c262b12381c70314ea087c858909f029200e49a782d524de01cc03a90dd18f7584c265909f2c2e31d410f8d9902b6035c3f88ff91a9241447a98b4f206a3b2c9698fb51d0e3ee463d8fa2a1bb1d74062938e8e070d7c1ab86ed14ea00e411992c10af21c0a85ec02f25a942eeaca83b4997732ec5455097abf60b9a494cf8f12522d3c55085f916b12ade55b8f8e9efb0b3c95b4a75843e29d4097811f190d3d4e7ae8e6f27da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53dc039809f0dda519448281512da242b426b4a8f8a7e2a1e14492250c36310c29e95830b3610ba353cb370b3217846a290bf251e310c39787190e4a29ecaa58c0d09de0a2412e91f909121a9a53dd28f20b619941408f4694cf1df400c96d28c83176c32048138b36204a520cb5b0ef22d5a51dc21722b6463250dd27906d9275e89f842b15e1263629e913e9247086473d479987864b843cc889e90a710a4283861a8d770bac79545c99ab62a1c72245c58c22171466780608b8b01841aec6bb0d42132c1df835d09920f442398483057a18343bf86110df60a3c321865119fa4cbc1aa82d510a617142e446819ce600c470a45c58b1e171445a88c50d0215ac9f4865b0d963c2a429cf5d1666373472445c99eb22ccc6e68e448b8b163c2e485c525b21b2c75746bb871a1834119435d8c220a3c056853f0d7607ec0f9835d1482073a35dc651051e1844056853f0c1a1dfc35d84cb096601841e8848900764cbc1478611015a575c4eb46bb851e18440568a410d760a3c30880ad0a7e00dc97881cf007246d235dc9c3051e00dc30880ad0a7e4bcc3bf81bd0d761a4c8598a1a8d770a3c30880ad043206f4303860d0efe14fc4e180370a72135c598871920264cba236c6bb08d914be29784d68d4f4cb4039842e87f728cc51d8b2f20710fb60fc81f103990e0668d8cc883cf383c0cc8e6e836f074c51941afae2a535c54741a396a22d6c4c786271c7d05563538a7a8237143cb82403792b200dc08d82db02aa4ac48f680bf00de07d40d184c5096a161453341a382aa47b403a80bf006e11dc243900109164ac408d82db05c20af498881a3017e12c4261806f00ea35f41db8d49098602b41fe807528760cbc8128f8d16aa06dc0d78f731e723c54aa28f94835f136c0d741b79e6a3c447b795451f0d06be7ba8f9b1e76196486241a382aa47b403a803712b207d423b8487091602b408d82db05c24c440d781a3036d071675d83791e7106de03a80bf200201bc958943b065e0af426b8499015a0ff4a1d842d0b3a3a941438a75036e07140f383171dfe3a9c78193cd2661079e0f38a2118ba2aa20e2cd7f1e4e3c741e381c483cf2b7c5a38a9d169246644c641c59e563c9c79286cb10a506de7759609062e3c220d7c48b00c1068e445842c82ab04dc08d412782a60bea08dd1970aee046ca1d81b712b2049c85f81e6824f046ca1d81c500e6465c2bb8127006e4c4494481c30ad22e940db81ab2b760ff465c85790b1654544ac90b5004e0824491927302aa4dc419990cd20fa4fb40d183811e66534c26181ae8347046ca1d81ab00e606dc4ac9515006e465c2bb812712462e9485a802724e64c4465c81c30af24dc419990cd20fa4fb494481c50c7608240aa85692b7620ec44781af031e0ff42ab84c30a32534c562412792b2049a08dcaff035654544ac803700c20a441f6811b03450fb698895152512465c2bc8aff00c20a4458b9715038a070c2b481b70356063c2bb8959006e11dc5d7801d012e033c61292730eba4fdc9b883ed21b641f423483fb0c762dda5d7d3112a2a4a248cb857915fe01841488b171c612dde79d8f391e663c1c6888f34962f07140e18569036e06ac4ac8037003600840378a8d184a36443b1875d27ee48bc62682fd17e241f425484b3096218ec9f68b1695ff256461e81f520f525662458cf906ba4b7406b8c0118e20114ab38d2686bb5954147931306ba018231dceb31e823cec3828f3e88d7595496e44698c762c4437d969506862bfa224cbaf178e13fc5e543ed82fe3d8c1974285888e0a1422443aba74210c209dc0f90275081e1f6828f0082141c95f88c9075611a48cf913722b212cc884904f2a2a047c24b820707a50eae020850729460a3c1f692bf0bde047c261913728aa11ac2ce970f075640ec6eb84f921622562235c28f146e16746c9446989660fb41478c8b0082141c08f919f226e2f0423b8cad17750fb61c5942d0c2614ec235842f07570a3c0208c8b09662ddc283828f0bbe186464583d3296244dc02090290dd613dc23483ed0b120eac01396ad045a0ada5e0c2891f99256628380b109660104147859d12b2413c9148b771916545415e93b892b3010405885071242130c26488ab023e035c1df8ac505fa25645e0848b22c525664ac83fd071629d25e0cac524aa2f0479e8d8310ee559a5e0d4fb0876140caa1487790ee3ab25bbd229262d02c62598507051252c482084c90e5a1c84020828f0b3a4c3c5bb8c8b0bbe0f4c24b96ad181a02c43334b77a61e16748848b7705f647745e04b7785aa413c433d515092d141e944904d261e4134235838b06aa0104261811f28aa0d441478a370b36364c1c693851916442404185ef05aa13241448b7712b251ac433903f14b2141c5b24b779fc63f9c7ab8e931e4a104c769446ba09a11ac1a8928888d74134147846b257e28dc25983d30b3a4a246c9835521be0ef2235c3d30966028c21180a10136184c30584c9209a1cb426187210672020c02096bd08d6035c6388cf91a0e365c66a956917e511ae60680e901ce028c050809b0b125af4b6490a924a211ac5bb504d808222ac46480e701d24604919873b17fa1bb437592a7209a184c04d80a1014612ccb5e90a9244549567a48f32a4671d44144922501d201048c084c301ce1324455859d2512) (ReplayFast.packedGroup 6 0xda603180ac86cf0efca5c4285a456560c1424241883a54aa102cab7160102f605e8f0504c63962100c3c71fd107ee3658e9883e7090401f85a1046633241c08241257607cc1008ae9199e1d841b382050eb20da468d81fb13864b2423580eb06b619d20fdc3810482333c1b381f303f61d5c3b395c319ed1d9e1c08241199e1d843ac92c90b8a410496e4757870209040f9820115d20da495d8d1b199e0d9ca508ce32c6a1a8429d91808ba301a42e891ee8dfb05848d84381840207cc1c0895902de4a4c37e8cc88e032b9450146fd870225646008c55191a058494a4381870230a235dc5c510250e06820846b251e323412081f303f60da466484c90996523468d808f04c6022c5998ce30876109498781cc8347068ca4d89c486d71aac5d042418482349a122c59123cd0906122824106d201845f992dd023e0dac5f386bb20fa0e04a7496dc8d7731c417182d5181e104c5f7438186ce0da43b3835720fa0d648fd8d20848b018412292dd010641021b5c36905c24c44b6e907c848b090403092dd19f20914693811f01ae31c4022802f06d20f1c2e3805d0d8e1e8c3d585ad107e33a471c8c7105c60b841b586bb19b50dae60b86cb188d0c5e83e811f274d09066008cf906d6018496e80d7023e0e04947836f18e2089c0178045062e335463f8cbd078e4c7c131824100ba091460d87a319422564968878a862f33e41b5928f00c24b7406b811f18e201141c0956719de32641318245186a256418b45c7808a00bc2c885a9078e32ea18bcc7106ce0da4677831719310e069478c7106ce0da41c085c719de326466a8d1b2dba4c445fd831798c232d40b082eb062e27ca2e3d56918e10e06638836706d22fdc5f98bed1a365b745fd8bef05d60c5c549436b9a4e018496e80d706d6300408f80d718e216a467c859106d200bc02283c700ba1eac45c85c70d8e0e021b5ccf918e21c04122836b18161bf40178045078e27da1b5c59118e20d9c1b58b4717c62fdc941826517d91c062c88c710e0209a45a38bf68e030d9c1b58cf10e02326c88d8d188e0331c4605837919ad1bf66388c5b196d043e078810e8c8b51542c0462f83f206043ab45a5858649ea18fcbcb1cfe37540ce8e9e85eb0dd40798c1284ef165c64241eb878e01aa05ec26504d237da021c5930cb600b43c98c17046a1c0437e8835008620da035c0350f25010e41980e5041a202c89081751822196c078822b006a0dbc05e831f0ba6228c0218bb90b4a41aa021c04300d61e2a05ec6ab06c604fc078822b006a0dbc414882d104e206447281eb11860bd49db80bd0b4a19142e782770c5d1b8e0ba927511fa1b8c47d9551008607aa5e5cbcb0336065c7284bcb9c4606647cc4bc78cb638025d5cbab1f35246648c819b0332388248cc9191f2d1fa607987e89783196c86a4bbb806200b401a8d56977355bc47593b6975f1dec3d64bad9c56065c7b84bab8336065c7294ba3809e3e0a3c9c793124d22de1e28047116d2e6e3848e9e96ef489c69f8e76969334e4aa0908885a70c5c1694b47808a00bc1e38dad0bf24d7259bc039015d2cbe2cd8c8b08e634720d5c0990356402469f4b1785aa545257fc073202d2b7e078865b26312b16170907a943b5434a8a49e787fa287408f828f13cd2aa608f912694f71cc453d40418e5e01020fac95903e92a760698c9291bf256446f4a8f968a412250ac063266d095631c825480c70a3c031424392b2090a4d2c55728aa047c6f640d199ea03421cfc775073d126e2948bcc88db15fc23640db81b627620eec1dd26890e460c0852722de45b41f28cf307222eac3ae87610e9e4d245d18775243a11442308a87134a2e6c2278217072a2a3c10c849b14292a3e8b38009013a11dc5f54a8783e2459c06643f3a22248d203cc3f900f20fca3e3c7770ee62eb20a2c0630bc2184c0a287190f8e1e0400c82908f8f130c29a87810c2614e494780630bc20a441408145166e1c64350848d2dda5cc42448c0d20fa4fb499484ab914e293a12dcc3d2479051692d814483470834107895e828b13143c085350986096c8e381f10c2614e42f084ab0d4a1d8c2b686bd0e764a3c031814529ee422403d83570fe2122c2398a4503461a9e15e9604834758bca468d1b0876022c2e441458e76184c9478351239e54548cb8013092e31bc226833900c608f42f7845108e635240a28aa1149e09b43fe887d093a068c5cd44ab80c61e04261825b05224a3c140876484b7184c2f0875b0eba1bb481d825b21122ee43a0801b09620edc2da40c78dda0d4434c873a80c70a24031407ba9ee52ba031d231018e018c8bf86a70dda5b442f0825d002a2a3a031c0c700c65c3cac1922523b9018e35380c722fe489408f8a8709ae12ac2f0825d00f60054ac18063151e23247a391cf057a0b6c3e386bf2c0a24c421d48a79b96229c70981971ce12a3e1a891ce950f031c3ef49a18162135a255d17f0bc2097403d9243002a473a130c53109ad055e2b6935b09ad031e29d970e80c7178410d8a87018e4894130917f00c60d4c243908a818f2a1c29f84ab018e047c543928f0a72086c35385e1153a1c849bf820902ae02c426b82812b9512ae54380c7023e4a3c10d85e1151e2a749bf835304122ee44d084ab0502541a54ec0c7023e2a1c947853904361a9c2f092370146)) (q (ReplayFast.packedGroup 6 0x347c22c887110da215c46a849118ae1fcc6728aff0392323c03691b91a250f6e1d0800308f233ea001c3a1070230ac0ef8d2d1a66152401c84711a3e11641ed800318ae546468943db806a00e42a484592a4e21b400183fd11aa344c3f98075202e33921d0cd3303be34b42c98d23074233ec2059529111e20ec7e0802f18050e8669181df1a5a34cc1c08c2b07b616841d043db87fa10741ed43a19a521f9c2a4854b180611cc1e88d1f0742343a1edc3db1a250e0669981df1a5a0ffc68f840d1a461c143568cfb08fe1c143568cfb2a9a0f7468987050822151c55e888f117e23b4647807f0bd6224446e81990062164c47781170ae232bc1c0920119c9103669981df1a5a14541ffc3ff19f615642088d0887ff00cc207952687bb01a42a68549080e548437b41df87ba10340ef83ff1a651bde2a48547080e548a1ffcc2b1a2633ec2cb83fe87bb10340ef8d331856344c1ee85598906348a1eec5490a8e101c2ac83dc881b077c6998c2b081a33ec35dc6bb19151036694840d0df61ab469186f71076233c601440d8bbe1034691841f0b3a187237bc7f708b214562388d1e881b15242a392a1081a1ab441d8709111e339428a8199261e315a356c5490a8e4a84206946e8ab321643fb888f08b2145468f819908ff11fc62b43ff880615641ee43198b2e249c18c902e83d330ac691840d19f5077e37b81df0846177c10f41df9a661ab437b81e903be11ec68983ff19f511ee28389c287ff1ab4647806d10b2223c3fb88c51a661bdc0f486fb08b2347c1ff8d23239211ec6728c5705a215ac69486cb19950ffe2a4854707fe144a0f4c5490a8e186c1fe8423085610a46478d1319f6348c03688591bbe223c41a851310b61c2462b930f19c9077e37b86ad010617bc69985490a8e26cc0f487470df6077c0568e6107fa323c6918d1300da547c28947478c360ff46478d1300da377c41a885b006e315a0f4c0830bde07a40ef861b085233ea0f4d51d19f5077e3a6854903be07a43a385470a724f9c5e7906113691bde147865100c2270c80e84c32a4a12cc4d746ada44a0a2c2f7808300c61bdc4d880730bc242fc35689b3807254b24d8c74d0a9a077c0f487470a8e26cc8308bc88def489403180830bde1d342a6854903be07a43a38c991926108c3a086f7136241845e24c9985164892649c3690a72186a37bd4f70dee018c327949d1cc1323630d8bef230932162648cce98ff1af443a4c7ba82a4052638d22b052131be04b83b68a6729442998b6482d30164109889911361f2c3db816903ca0e5a0cfc213011605d41a080df02c2067a630c23d04d51db6ad6876c98bb17dc62243d9842a050435487772786544c8b48899112a011c472886102821aa410a951318ee1ddc91f933f149a45a432c85bb005a0f649c84c47a11210ca063c489018d30d6350951494ff30d42b446e99ab229fa063c4c7018d1b9e6a68d651a9635846a884131aa51b8668d838f99565232063c5352a2a031c1c790a711e10e3e063951501bb4a3447840c7a2be1e0429a8539071e1b8401f856503e2031c78b879d0dce1daa063d5150a6a1e042b281ed018e07c4370838f22be03742b487370dd21b9c62e876a81bb457c29a95150dc2122c623841b098612c42398dab0bde1a9c68d80dd2c5d317612f91c500fe10ca5e9cbd309dd316e614829098ab22343e04c478a6a1e042b281ef188d1b86370900e988f311c8538300988f471c0f7838f0c165ab261ace630e6d30a631e8286983739b41484c13955e2764556870d152918be519820f12ed04360868e7883e707cc31741ab83e606aa5bbc1f316ed303e0f98ccc981b07cc8e54c0b83e64642420c1f31081301e0f991f68cd707cc335412183e60482600c1f318dd2ffe0f98c7a82e307cc0b846f983e61be22a7c1f30a9d18ce0f986328ccf07cc3334bfd83e63d0a2adc1f30ab501c60f98070895f07cc2574b2d83e62cb25fdc1f321912fde0f98d4697eb07ccb864bf383e65bfa07ec1f301f92fc60f995fe949707cc52541b183e606c22f1c1f30bc52fbe0f996e097db07cca834beb83e65aea5f3c1f32be12cc60f98b3097cb07cc7fc4be383e659ea5e6c1f326692f2e0f995b0977307cca8b4ba183e657d25a6c1f31b212d1e0f98d6a95d307cc84e476d83e61db255bc1f31a7d15460f98550812f07cc04b4a9383e6303243ac1f310e9251e0f98946856b07cc15a4a8d83e6301a53cc1f317fd29160f98bfc942307cc5fa4a0583e62f924fbc1f3169927ce0f98a8c939307cc53c495983e62912499c1f3139100260f9800891fb07cc49940ff83e603fa465c1f320851d960f98764841307cc1044837817628ea3e6c3d108591856149867302120b9a1cdccb908690e5e109917081bb18541cd83970eee1dcc4ce8a0d16ea2e4c06e8539011629721cdcb7d132a28145b680bb0c4e172a1cbc397140625044a1899316ea084c02c81410b7e1f343248309119623443e5884d10fa1ee40b283cd079e493406f839b006603cc042808b18250e5e1cb93bd1f5a267230aca0b13362e3c5bd861516e51e8608f82908f2758d45088a328ecf20242df90588ec32da44c887a1163d1d661078a01023e264234fc68d0d3e16223abd0e90e1d19d6b728d7688d70ba40ea438184d2417a0d3c1f30ea61d6c3b18335034d) (q (ReplayFast.packedGroup 6 0x744547801f0d2610d41388b9f2b3644e4a798b0514060c0c590427186aa0d4c148877d0d720c041388ea30b0a07bc2f182bb0a7e401a21ad36f25e2145495f872113864fdcae58bed09d21adc1b341d183a2184c305801f0d265b4a0e8c541003e027e3498514803f116404f8541003e029404e900902fa07448d490a70737025417d41d1814a02748aa417dabe6455200fc459013e05f4af9809f0a82116400f835302fa1d8c853809503a20bec0ff9011092a10d414341d1813e05f42a090a703a20a4410d80eb2386010a0e8c61122c10626a8a806082fb027c2a0817d0c2221620bec459013e05f40e88539151e06242a0801f004200541a984ed0522095417e809505720e6c2f78bed0c4228e49d2439b8af232cc7369089073643e43f941d18312116404f830103de4f1a0c4c459013e15041808b9922a9007e2a0801f1ff60c020bec54106aa539400f929120420274a51409f8a7205f404f835306aa13b426e949527d607441458189011e2a3c8c587b3100a02e43a388630e8a44745a141d1813e0d540be835308b20a440e88271a00a4f9c485908905fa0bec3b18dae83a3027c19c853902fa0d54276845909ba4faca4a808f04e24ecc0e88a370e6a0d541a9845f108e4bcc237886688bf5454a79867c83a3027c19c853902fa0d54276845906a613749f59495011e09c4148963d06020bf40f781ff17e6160c29f91471cda42240e88cb90916238a138c291276614e4547867309021d3417e82fb0ec607fc143823d0bda17e49e1891304e1044e3288ca8813f05f422c853f02260a4422f809f003f46a400f88aa813f4a4404f41138b8a53148d4811305f9027e1808e6d03de07fc7fd88df2b7902660d9809f0132402455b417d8a7e1904869861f0c8214fc22c84dd02fa1afc22c812704360bf417d9209214e07dcb48848d039905f629f817d23524a4235fc53f012a429c94891b50d7e2f8c0a796908d7f086c0e6848b11cd187e29f861e8c8314fc320861f813e04d489b861e8c83116424086bf06aa1cb403191af051e28dc95f86410ec6223c00e815313ee0bea447c459051e4afc51b84810d7e19043618539236a2682320c28909021afc1aa8063235e086c1478bed0c8203245f982fc8d7f14fc455929102fb086c8d6969102fa074a22cd07d06aa22fc29f81190d42528c09b82e70b3a08b435f8a1508b246bc23d90968d7f14fc464853913f2182c214888f092e135c35f9400917f41f445ec3550a7e171408c48b395b62baa447c481111521c60a0821300b2253242dc5c510b3508c2e2865490af171463d476d86f61a3a33dd35b14211806309860b0ed915c62c987050b8622d445988c5117a18042b88c330cf505ae0b593e487ef41141fb472987fe2d5a371cbfb22191b0689e84d71246150c27287e68c6f12242418ff0823725bc08d89b70a0626ea2a5c9a921b625b44b88e29137510f68da8a7885bf2bf426b42bb8dc627dc01082bb01f90a0e37691370669025633287330e521cc438e86370506047c88280950d3a0b7c361854b19ea11d421e42dfa9da135a04ad4e905061ccc33282d90646025416f94cb06ad025639987310e3a53b416c87330506047c2468321077e035c39886fb2c9a0f4421b88e709ba2a8c3608bbb2c8239d404a939b219d02566a98d8b012a35d2360c4dd1cbd17b65bd8b8f141629ac58642838e621224a7486370e661ca438e843705b2167c119801708a60054332832300c24ecc148876b08ea569c360922b05060fdc2f6463785b2199431b82b68fef129c5fa47f388660e4a0f3c1e71ead1f8636091fe8e9b1994089835506a60ae431bc017269d0aee13f825882271a74089877f0a7e460c15d811925150aee29f81130efe460c16f95bd23520c02089c53f0226122415d842d0522029404e82af0d2614e4332874d235e09fc85090690c6e48aca9f83a509ad1d3616f9089227e0a1a31bc47521490aee15d95bb235d0aee8d4866505be56f431b9337002e0c0415d4637855e46a431b4747817228ea31bc66518363bd2240c7310e5e044c38c8725003e1d9443a8599281a028c9368290803f007c398872f0225007e246874709021d8c2cc85c50c6e35148d78539003e0af4944401f85124a9c8ac86a1003d1d1e2e286370b323514398872f227e197c3b546378b8a1cbc398913f0c16028c2cc865f0b1202941488c2929ee42148f844818cbe1d8c398872f27ce4014a9985df0b6612040e984230c6d1bdea9c8c708dc70a04a1f404383f22bc439981cc8007000c02146ad80061b8a0b3c00302cd169e001956e8ab3000c3f0454d8006230a2a5c7290e3a1d922a4c219213e07322a3c6ed184d14563be85a688ff1bb49f8445b9fe62a8a22cca15146e3bd2208d0cd2da110360e0850487ff24bc40b8b5d131e3ef4514889703c6476a1eecb57149e143c5ae437d84ce3c620efc0610992270a036cabb12fe01644f5400383be000c0368039180600bc98890851a52332c62b8c73195e0f1c0b0804505d60df402f43db8bbe54b42118c8083d31664392860b15261622036c1e900da315a0f4c00303d211d468f41e9800612140ef845b10e222341bf8c2b0a92151c0f495231a450e860478a3287030b8ca8a41df8006122467d406d891a000e1d083811856077c6968d33000633ec01d842707b6) (ReplayFast.packedGroup 6 0x1ad624591d1015244dc2cd8c8b281a456408f85ef01a21f7c5bf88428d5b00840398c248d231a8409b835505cd0f6e06887de860b2ca45868305171d00663488018851b26145868b09162243bc58542578efa4a343b242358f061ad20f5c5df10ce18720b9c59d07b5059e1dc84bf0779050e35c915482170114017859106de089c0348403172a47ac625828d041a036441a85ad0f1633a40a1810b02e6059a0cac59d1496095c398941b128d05761e3802f0b2a1fbc2d6883d115e0e142fc955480070b2400140e58cb600cc1b782c9112603c40f58c17106608d40728835032a1dc40ae880b0d5a44821b4c37306d105a60b4924e8ca31a4c29d85148c8f4f14a8a41cf843a14dc0e741b7821213f40cc81b68567191c054841d1f160acc75c46479cf23e4470e89311f1e3cdc7c48f8b0e0a164c1678cd08ba305544a285bf14ed0ace11382b2801b202c2d682eb18f200346cc43a1826254521b4c02b0b1a174218cc6cb06310aee5c388ce84f71564403827a84c3004c00e90df190d069e24381a683a302341d041a78b8a01ac00f80d11cc2069c29d872b0e5e4afc51b829103a2542cb1786e1199e5c3c15d864704935c54a2441d181a201ac00f8e61034e14ec39a872f03a21b1c241829104ea28dc00f86fb2e1e0aec0d781f91a92423403384e9204a0af473c8249218e386a0e8c53b198a2ffa0d3c71f034e18343038c7e834f14ec06881a70b3a5c3c116940d05220a8c61241a7834e01ac06887350e5e07444458a270a761374a4a801f1cc2098414893eb2766023cb8781af0c8d09864458cce83a31cbc8e641a7881a07442ce853b01a235140d38a130bb625e414841a78a76167439a80d10e56351430c8291148a255485581f9034e31d20e8c6510e45034629d872b0082120c147806b0e5e0a242ce826106d214c40e880d11be235220e8c11f051e0744a2a85ef16ae2d64068857ba27252cc5774369823e0a3c0e8853106d109862bd8a110082047c14789130d8609822bdc28f19890da6144811f28aa0a3c27e85ef1a1a53ec2bd88b285a3343446f86270e0101ae29d853f0b8a1cd4397806b099201044b0406b8906253449387350e3e1cbc37d848708e239bc035836900724c8c8128f3680d738647048e0b1c220b4432c806a929b120c39a872f0b8a020c37d848708e2167430c85df28fe3bc2497c9a5125e2962068ca37257e503430c8a110bbe587c068492789064f7a489c61b0d722fbc8e6490b99ce2a2a476cec306f2367a42bc2cd05963a623ffd4f92a251d3e349841087b700e41ed41ad835a06e41044745a0fa39ba336c985161a2b64ab18b0a8c831df47d5447b9bca2d3a22dca2d175201644de41cdad120732224d51505aa0202223cc8b284e111a221c4c3199d0ade6da8d9d1fc50ace7c48f911f1a3e147c79247001d0a96264856910ae3f220e0c2b30cda0ada054c74f0076223c2458ccf0b42120ca8a84730886132c24484c3096602a445f835505aa07fcb65951505aa0af42d0803b10a60a9423d864103822b3a152d0470672020c147828b266e2ff436085ef054a2a8c3a28aaa854b26a4547827310021ee48c6918b01762bdc53684488153333c3a784c30912132ca8a84c9088611cc241848b0076223c05495bd009e1ffc8da933717ee082c152828b10ae23b4485845b075253ec42984ff2c01242e4718e6e91db48bc8c98ca32829238e4298f551b0a3d747ac8c151e6d0a96241848b111e56f402787ff091254541738ccf0986132c2d08fc90ed60a4450e82a5050e188446f863b1dd63d6c79b82651561237e59994fb1a3640f468648539d263d5c7ed8db51fc61a1c7f3474f80764bfc66785a10906545422180ad015e46e42658489098612cc14780e910a627ccaa486c105aa0a8408c84df0f263e2a054c0e700de02a2221c483111e238c23990db0e9e1d7446f844291c700ec86f91b908e6400246fd5390481230e1e28e94917f2f8c0de8bf6911f0f4466748678b8a1862431c2c91781216603f86f31a71211e2f285608feb292c39289c903d11fce4598d1b0876343455f94fa8f2b3a0c5574757806200b46aa47458a162b320d2c1a516851b0608082fc848300ec12046bf813601cc0378c5a8cff164c2b5867f0e0a19647ed46b79cf21c1c5cd467d9f1e1c147c546419d2e3d6c6dc8ed71e52187e01685ed85d6058407885ec8c0730f43ce8c248bdb04542f1c4950f7911ee214861b08f629ba24ac5ad101630bc90a436186c60d8458d445f886240b4528440d8aea15f4509425785c6319a11ac65b059208d20c3c7931586061ca05858904ae464a1d4c18908be0b6c1d481d3090601821d4c0610106117c16e82db051e007c1bf85a105164ecc941913d090656f489f88b106025ab4360875b22c2177c30483d1206244ec22d85ef075238bc20687951fc50ea6547899d15f203843da885d082e0ea45c5445b987e116c779445f851e117c01b80612a2a11be24482e688bf180c17d41a5834a27ea22cd01b0eea1d5a21acfe50e0e3f9a00fc01f0d2607446ff827085771674b87876a83a3007c26481d103e70aec1aa821b003e1a4c3be950b219a4fdc29f94ed2a2a4c3c94487f503e6532a15dc2bb003d074600f81d105771a4c8c2853f1155074600f869303a217bc138c53f0a2907461aa83530a72)))) (q (q (ReplayFast.packedGroup 6 0x12ec67441b780d208bc116806f0c8606dc66783fd091608ac1208d4d0b5212242418d651abe1b2c2b84241891201bc03481b7091608ac6b3858d0c8e11cc1208da11c4a39e458c8e1e84834f543ca422b8c8e37546b18e2302c2036c26684892aba1e520dbc2bd045a01bc32183bf1ace06dc6b18d4d1aaa1634aaa88af101608ac14e8d648457421423e8d5117d235720dbc3bf045e08b411582b30b1a06dc185939705ca05841838e99048239e2172c58d0c1e00b474c8e790d961c1c172430b9bd637746e386cb0e0e0584172c79528c628c20dbc3bf045a421417281b71bba371c0b086b70996036a172cdd91b920584016860e856737546f48161005a011402f860f0f46163c2d68e591b324214602422b85ca48a4701858d04560a746ee93311bf50a7636582418e0e2e4a115cdeb1e5606de175939680d301bc7224049822603fc0c48061036e3fa4244806f048200ac15e848b053a0b541598e9505aa0af41858f27077e058401582bd045603c402480691daa3f8c022819917c101262c982bd0092132c56f85ff13b101a61df802b08323b547e9804506e601a4443430b82c200ac667830b0f7a1f1440588dd1e4e196c82e8c1111de0c54175835b0a7a3b6a185c161005604540788f2685673b8479585ed1d310a76037829d1f3e0c9474c429d80de3e3474a870704d211e40b0946313d50906117822d1b8635cc1598dc504824c3491484911b3636046df870704d206741758a99228a28ca120c2bd1ade090416a8d810cb60bac078829d1022120c23987c5071a36fa120cd6f1b3633fc23c82411b790ace9a793111b3635bc23c848f035106de08980ff031208b403781b706164d3c842931122c250546b38db91b2a09a4159430b9b7635c42d486430d96163c2e188af001a359c6dc8d7f05aa18dc6ca41b78226062403081b706161a241718ed88d1308bc03786890e8e122c2448e988e8f04241738eb902121adc23c8ed68d6f123c0e9468980de48a416e8e991dc63b0c192c16104d211e4a3189d8861706dc0898061064a0c2a31bc269252d0c9634384731da10c7e46e87c50df90c2e0db80610916396a0dbc11303120af4117822d00c2190c2d481b70d96163c2e188af116a0034462830b063e0c9491484830d6e15aa192c67309160b9a18fc2e105aa39ac51a84830ae2399a185c5a90b1e1b2c2e188b9103e058418941b78226062415e81b705c60b5442d8f2b05d60c2a0dbc0610312044c015848b008a089c15e806f064a11cc24484830c6e3fbc74c8fa1063e06dc17a8085025119567f690851e510c9603081130916122474c864300c2062415e858d0b5201bc19287bf0faa170caaa83bf00c201bc323924508f309a48e9432582c200ac37e8115000a03cc0cb8bab08f23e52185c16119d21fb4410830a85670b9c17e8d1b213e518c34c8792848311e40e9412982c2065c60492ec82270624030811309123d7415e8483025200ac1208f611ece164c2458e6f03be11cc7af4241857a04a424582bd08e63d547ad8e6f0b1e00ac42981df8e0a5422094cd8b1b1236342c98705091611cc7378cd91b0d044e0378e0e81ff0624030822f0d4231ec23c8655064a04a2037c06f01520182037c189022603fc03741138f06077c34440ff81fe044c0c4406f851603fc037809d2382062401c828f006e020c0308429084e281c8b09271056639bc244847311c503fe037828f00c209042149415013a00e40c4916129d20a2c74485a105aa06f49b180ff004e025cb6f945f2d410ace45994fb291a1f5c3a340ff831253a4030842922c223fc037828b1d120a3c01c8037013a281c12085a105aa06f40e491c1003a03fc23987cd21d62b0207fd41522c20a3cadc96df27c65a8407f867080df00e414792b10f3a01bc159938f00c25474a0a42b380de53a414780ad0c22233c030406f851e02b40c4806f02271844089865480df00e414780a700de30f405680bf11864ac43ce80612a3a109ca0a91f9066a1e4c1c5828f2a3a00dc24482b3098e12dc1db88de856711cca0a828f11d21e1c5a382b291d308945f288dfa1723e2a467c42718f500663be8018801b0b0c00641b7810606da021c1f10085230e31a8ca6912705240b748338eb620ca356c0150d591906349864090cf0254b25474d89021d323acc20d0eb105c60fc817088db15e4236485b85c20b8c74c40b18e6202c2421c339125118ce2c1863290830a8417e48338ea62102090c1212629208e1338d3482e307b40b8478b85420bea391c9c92a6502460e8897d012225ca38fcbbd158d18765148fbd03c6529444b454b8116444c28dd0f524a5112629d91f28887142ca3843a98eea23a21c6c8231b790d361a682110a1e17dc62e87492b510d7628d8e5081130d1c3884049871a110c447828f190a0a94a8a82bd0152122c241847309124584a0a885310b62a8c2a5835d05660b5417e8b331c1e3d3475881e71cde3d540448085044e012417a435d8672313c1ae438d8996333a1aec1d314a10a961528ccf0312132c64282bd0ca6166c1ae861d148a177496192e71bfa1aec1c680a9091611cc24184890966130c27988532c0a1b1426f844928320ea235ac8c31d150a9630d8483190a333c35a859b257e28dca0680a91f9e0a945f78bed1f910a962cd8489054a0e3425984490d89) (ReplayFast.packedGroup 6 0x444486844bb8a16403224ac7750a161e92248c1a70e7511f69c08a60842b08542c0446f8e861d243264453885202a2227cfb51d8e342c6d144198f264db2122c5a904890f0625881ae874b074c90f438dadc640ac812876721450d2e19e86ed15850ad6565835a84e3120c2b4410d8696043200cc719003107060e0853f0d264334b68829104ea09c41aa838d0efa151c36393f72b960ad426686fb003e3d647ae8f091e9a163c32d867911aa16b49708eb084e31a4c13840258efa00920e0c1c1194a54bc30686070cf501de03b807f089d0c6620d82a4820f051c08340bd863202f471243619a2a0d6a19fd27f17a10c6605e8ef685df0bbc1e08d8085df0f0c1e38f2085730b742cf8c8308a50a0e1758495101d08ee16082eb04760bbc18742398a1e1872103c6b30ce106362638a0081cb189c3bd92068163167c43340418506010405180e501620d7c1ad818d24ee1e2a0c6c0e5098613241478789096608e2058c4c309920a3c0728789096608e414180e524ee010405182fb01621e4c1508ac2816301040c682830142028c1c583fd077e047c06b80b1239e4c2c15e8e79063200b401a8d8e831b0a0c26184c9051e03943c496c50082026c051842308560e2c1e980630b32292c23a92170c2e506cb838bf109e618cc87084e305460632072c04105060e2c1e984c9051e141c5258725067e1a2c3b195f30fed0106141838b07a6132426183bf00c6047c14780d70bde52c489b80410b6653441d285b113f22fb419f830128aa423415c90b101633ccc6c188772b224b4a020c283226e52c41c583d3096613241df8063023e17bc82a821b08320104309860b0162375cb98903b0b12081c45586712c3211dc1b09097067a0cbc3a28e091e7a3ccc6c18f4101ca3c1a20cc28307160f4c2599055043644dc20c8063051e111e2ce94c9271d106614184c309920a3c3c496c507160f4c2599055043607c489b94b107fa0efc031811f01ae167411c830b05d20bec1db83bd289e4c2c0098e79239e1d5c15e83191e7a3ab479982bb1b050c6618c8ebf1b3628647bb4319863223b47bd43198d960c642eb8eb725da363a1dbc7932cde2b0a1c9d38f25b50ae608f828f0e0253ec89c8d0c85070e4c14783b707a616640318a4b0c364afc51b8bef22ae1864a0689470e4a1204398970721c2129c31982fb077a1a8400e90df05060ae21dbc48907270a3c30d8507099201043ef8a3700c6047c2f78393226e52c419d919f211a081ca2a82ff0b3a364c16890b11e6d06360c68ab68727141c89b80b0871b1df43908a93096a0d0c1dd437d876e0d0e00991ce867f1c9434e868b0e32153a19dc8ab01a2008a197c11f20f9045608f828f0fe62cca023c5a1007e08cc023848b1ba5011e6b0832f1c0a0cec1718e570cb603c470a82bd005a058408a83bf07a20cfc0238e36822b168401f8393090611cc7278e4b022a1fa43e284db11ba38f4477841b1ca90cfe01680f12a9d0cee197810908dd0cbe24185a105aa0b7472b8d611bce01141138e1502c200b471082bd007e393c48c8709000a2f843e087bf0f8a0efc446879111ba0e4c23992ed0ad60ff472586c90a320bd405a8a1a864b0d3c1bd430b8cea13ba172c3fd015a3f4216cc38b088d0ace2ce8bf084e728b477789e884832b5438f4239a9a25b140ecc59d0d8a2fc20e0c6931bfe14520ddc6af047105e619b8c2320c501be09581bb00de01cc01c8a0680df04ac63a84c7099a2e2c10c812b10de2c9c35581bb0106047c4cc84cb16ae09cc5b281c1292204f40a68aab01522de40378b3f02f20ce40e48355171a51ec36f85ff03b219cc38788f711f621f447287b9093e1b341e280de83b3125c22881d883c30b64afd4179ab7a14fc2428b8d05ce0d0c149817880df4d5c037822f0ed5070608f84c7133209cc5b28219025621bc2668b8b161607848d7817f17f22e340a38aab069209040e0832e83c3131c2668219025621bc59a8b0b04e62c9c5c581bb167e078414a8b8d05ca0acc03a89f327ce2aac09e8b81067645d4925901e85cb00e40dd42b3823e02aa139c12b037602740528a06837704ac2a484c704e613f429f85270a7a2e345c08b650dba131c5c68b0b03760ce408f89991556023c2ff84cd1716421c84888f884e75ad4139429d825615220bcc5270a7a2e045b2901f011e17fc416817910a208f411f8d3715ce5c545b84273898e2c9c0dd8aab06aa2e3409584b716f20ce408f8999099615245ab84fd0a7a2d9404785ff04e61ff4400887d0f72217c06f90f3082d06ee09584c72bfa06eca488b0a83770a7415e812b28ea0604afe82192196074c263818f0a7e505c299833f099a121424196af03763dec2ad840f1f410a7615e84c7053a13345c5429d898e086409590cb03a62c2c363853f2d5e0cfc2428e248483090404785ff0ee20ff437d835f098e086409595e3053a1c5447b88e510de2cd459386ab0d9d0a7637d84c706b213f428284b724be2de422886a903b30764400827283b322043dc849d03ca07640704241898e2aaa11ac67d1f2106de9fb8234822708f4b8a40ff859a0b0c772837d1bf501a610b899c809301bc030818901fe044c0248069036e0b8417182d504570af432186e708e608ac6f58dc70d0e378a115c5a904561b2c3c68659178d08ae7958e4d05d6)) (q (ReplayFast.packedGroup 6 0x10942148157053a131c1588a4f07ba1ca45504157831217545508061031217541bf80b1085218440ab8339282e40620abc1890baa18441478b5d131e0a3c0c485d500c227fc109837f016210a42128157149e205c0f3961b1ab5055e2ea837f016210a421286090b3603342f791c12022055c5ab887522921b640db867308b106261258060819b178c2e280cd031201842cd824b08361094214860904560a3c24490030516122c15e847320ee0e5442996050c6a427c49184f5243118d65478701116653ec8a996b3236d08ae030828f0912400c116848b08e641dc15e84c7227a581421d86e11262011ca9b822a819b18d42e285e300c2166c241848b0496204c239803f0ca65454304953b03f2012c066907f09ea302c15389332c39193616a93268c8f08b493845e387a20182155c2a3055648222eac38b00c115e6063824a8a9308ec2a4801e848b00d412245738b3a4d6c8e788f10c2d14ce1bf80b089c712dc5a944df878e0032248c5950b223fa2235c2011b71113e01e8a8c887f2f5c933434b86720d2c8ce4435958605fc23442c584a219aa13bc2c504ed0dce9d991cd09ad0d163be8490863f15a424382e68627519c5c9430fa986158444a8b9114b62d044129258861b0a3c54f42b99556402c2fb8b8c85332a842fb8b5c852f047c68d424d8b1a00b445b424b891207aa123c05909c508ee095801e83ab1c2c21a410f9b6e1b2c6c2410589be0e2c4a240b189160032032cdb92d26365202dc0411f9100360308f4500ca0414006811f01623c7402d8e8726224c34170930f1f6a52c47dc8dcf0b163edc17d8ec70586091cacd82eb0bee2a2202dc0b11e3a04147158f4500c204247da8da30a663b1c2d4805b05d61fbc90a40b180ca0b547da8105001a03ec74380b11b461754a5880d71c563d14763804525da1e8c45881d511ae26047d8832101e6554477c40fb807a03ea006c1051c5601947a2810f1d0e4c4498682e1261e3ed46d18fb91b9e15e47db8ec7001a3c743cd9461189a0ba477c831519d20a5c126400d85260bac161800d26622c3c40e8585061e01644c1410f80c244cc6d18ec71e8a04242998fb5020a38ac0328061089e1fbc3f687eb10420a6402d8f1d05aa043c11d8fb9059e1a1c187846b1f6108ee0828e2b00ca018415c81951df2092c7db40b180ca0b547a28f7d01623ee2087c0650d8e02c46e7405b808a00c43d4805b00be1f1416080f10506043c2df808b155904160328f4529d23ee46e78313006e3a1c167810505aa3c7474380f11b4614cc1864105862600dc743806529d2373c7dc8fb500723d14030906f1efa368c29993f71d8e1a1c2d480451f6208ec78e9461020a3b3a189c06529d23ee47a2811f05a63a1c29982cf13de368c7a2806529d23ee408f82d31d0e373c29982cf05aa3c74078830d85063b1a169c2e1181901967a28f710c8e0c347158fb500ca3a1c9888fb91b9e163c76381fd1e3a091c38484871f6507f601b811f00721e6c0d5930a80cb368c1868e2b00723d147b88647005a058418f8fb700ca3b1c21f8f4502c23ee46e787071c4d01961868e2b031e00e47b8819b1f6644347d38373063e3edc7a28161005a3b1c11380450ae61e74a9a8ef900ca09941698707068a3ee483990850ff207f478e42d39ee20c347158039031e1e7477c8265015a0ff47da858d1e8a191c16992411e3a2304842881f1b9e0c4a2b9cec7008a063c7a2830d1c563ed401c8f7101ae047c07380e900b6036c3d185ad1b320ba41758f1d210a03f485b8dcf233a283218fc30d1c563dc418f818f03363ecc730842b01a2474218fc30d1c563b1c2ce817325123d140b0802d00723dc4323831f087f421478e80f105d6178c087431f808a3d140b08fb5005a04247dc8dcf05ce163c34389011f623e8c33784a308e22f842b983bf20ed0c3621f8fb70b3a3d147b886471f6a19347dc8dcf063e3a1c9148f1d1d8e0034175881d06190c7e7da864d1b9e3ee421f8fb70b3a020c7a28f710c8e01840848bad063e3be413191a114662bc4a31801f2d8a1daa18fcda30b3a3d140308c432e1e1bec29d8fb3063e15aa326c083087e3edc6d1859d1e8a3dc4323806126223a1c2998bad000a292c04185d50f821efc3d78791183e3e8c32684810e4a28cc54982631df229ecaa5464d9886186c77c83fd1f3910fe0418f451ee2191c1348ec70c9a3a1c29984792bfa18b400f89d513d608b43838fb9210a3c7417d843e8c9b3ed42c68f450c8e4c447dc8dcf0e0e091c78e879b05b62c3c8e68a90848f196c00682468c8f0b341658fb926223a1a31bcaaf15421d9c555461d823e279c50044078a7a0a72152c28f18c507ae241861d01520a946da8d5b080e36c42cd81ea8c3b122c152888f0152166c667803f08e6120c1df823310a60af435d96050c6e1e9c3e1861d25be011c2038fd28c6f18dc2038dd1187638d231bce8f18763f0a30ece991c921bf47ae46198d42222ca16460f9b2a35b46dc84791ab518363388a608c0f17ac4aa45ff948627141848a5c820707dc0fc81028bdb160c330866522b915c635192b50ae1175e37595468b6301d4a9a4571ae1641f2283c6270a0d156e7ff8db88a8f48146dc45339b46058474345078eee1932282c01b1d99124634a86ed06a212448ec44ef8a1a1eb2271c217270e) (q (ReplayFast.packedGroup 6 0x1e2c1808f83034209646fa92cd0201054e147811f03be4e9468682a300fa00fc92e835d02a501f608f828f03be34349d2808105120d7411693b305464974187807d02a752c4643967704160bea03ec28f054608b403e815324ee4024b4892ff00ea1b04a9b82a12dc608362008a7480fb03a41e982a327660a2455b89f305f65ab4180822b05ba08341f8810107ea01f2187c28f023e4e941168d0d05da352483b84d7044659dc2258ee90c8e40243a981010dc615920efc17306fe077c1df80811b0a3d6c06b8eb11eb216346d6802d016239ba0efc0811b0a3d6c0b9837f016239bc0169515199e3ac47ac82bd13f2089c2d4858d0912120c2398f5d1eae3d540ef800f01da46e47a7417387223ac2040c04106ba0a3c08f83af274a343417694e101020a640b98d4922b241da040c28f023e0ebc9d2822d1a1a0a8c92e835d29620204643967704171e2c18082932a6e0b74105821b20160cec18743af851e0104758839106fe0a64a8a8c8b199e02c415e842508e658121c8cf591b0a035c00693df005e29a21b2d4bd1eb50d762c5828f023e035c2d0800d045e4e949ef8d852ca23d6218dc12b21350bde0608a26853705845da42998082270a03ec07d092d09eea309536846b0ce43c98ac301b6523c77692c4841b0cac50241dd83aa08d20c9cf651b7505760ae8d0a81c3013c070819281db383c722819f1ab603b46f0419f9c56122c7158dd1091238ac7248e451ab611cc72086871c1d0646030861a82eb01842ce9300824f02348df40c1809e01243d0804f019a2b8455082ed0c522d6c0c88b5d003e067c14c82e913fe293c1068b39047e05d40608293063620a4415887d100e09e48cd81dd276649ac5a940c1847e21cc0938b53028203045a8827b0172263c0629539077616cc17e427b86ca09ea060c365018250d44038558833f06445ae8c9f01990646176804f15422d6c3bb8ae10c520d940cf80cd0df635042fb89ff16724f84150941916a6293c15886a902823ea45ab819116aa1b7428490e30a9906465508b5b0d5206440c5914d08a208f4ac1849d09f221ec28e87fb2dce2d3a0cfc04f019a1d6c0cf884105350bb60248b5885372b841b28aa10db20124066829916b62d643148777167208fc6a08b5d0dd62d548a588270a9a1aa49d98b528533409400f9632833f013c02487a0809f0334a02804f045e08b4530819f2d7908ae7c182db024d013e06682550c7215f415193b3045a3e0c80490b5009e181ca674205845e0b6cb8541a189f63e0a0cfc0cd241600541518c2521120954065801b280a4ecc0cf822f23fe16d46be9076833f08bc35e41938bc6289a070c049019a155c5208ae101c2289c08f90ab05262a840c98205033e5c5411e898f16b2293c40b8711105e492427e850d16722d548918b4e833f263c5ac88170a422d420c9c0e1019a289c0a5c14b0a8503860668049051203845a28193003e0c94a798b59053244e45a84193819a0a24024819306f60d445ae8a4f03422d620c9caa10aae29045a28561149e225c44d898f13fe2ce43e987b7033d038606682a32766052c20691410f161d8c08e897921120384a678ba281c303348a0875b0ea6501411787e08093018402440cd87222b84070962f023e263c0668b5d032608ac52781a116ae190c5ad8aa10562205c2fb8a7123d22d446798b4f0c3602b4288835c83430d345504193819a0e445708b5b163a1aacb17811f131e01bc095821907ba085c44981e5017604b45a887ff16a50336b1789f1019a05ae095819281c30a2c5ac40cdac5e047c0668b4f0b82293c2f18b1d16b624d449b962f023e263c96b87790a1a4f940b587ad1132078c05a80b7000e21f4a1c888701e645dc27140cdac5e047c4c7822b07222b845ad8b1d0d564b5c22c828b16b203340d08b51098e2d5c07083af05da544c27141a196b258bc08f898f0a42178a070ca4f04561aac49a893727ca05ac44c8897113620643e987b701c2078c0f280b5016e001c17b8887053603c459c81a1224651f2066d62f023e263c0668b57087a2d3c294840716a2148422cc817154110f6b17811f131e13f40668b5721ae226c3db822b0b8246fc5a88525080f58bc08f898f13e20e445708aa109fa2d5452780d30c7e435c44b889b0fa61edcb808907204a042484f853b0fe234e495143ddac5e047c4c78b5d07ba2d3c2e2840687bb085c21e4391ac5e047c4c7827501720f742ea806f08b2172410b8b5d07222d3c21ec495011e2a821c8d62f043204ac449811f0a564ff405284e5072210f22eac3dd16b20184b17811f131e02e44f88a4f0baa1dfc5508817019a29045ab87ad0a062a145aa45d5ac5e17542f1c4c716ad17565278b5d2c5e047c4c78239154117265aa962f023e263c05c806f08b22d7436e85c5053a18b419c8aa1299a14f45a745c5ac5e08640958893023e263c10b89f1010612545a780a5013a49ba22cc3dd16b222f44f843dd84ea58bc32187a084b7008412d422b841e293a040c0810bc25c2a066c4c72c5d01860668060836f21147dd83c71f4903360668d49090603340ab83bf1a92270c2e485c51026566415b848915920b3c0c481611b62291c2398fc48313055c16781991a92001423987c51f8a237432c8a472a623f4a0abcd3d01621ad46b6406180c20a3c0c486110baa) (ReplayFast.packedGroup 6 0x3340f980c506a2120c3ef815506e60bf402090a682ab047ca2a807d29f60a5c4598115087606943bd85610c5208fc44a882f100a209413c919b22960bac380921d16490336a8a82d507020af4299800f019a0554080819d9b723a5c76b8f292aae151c078828282ab0a3c14c91a32cc10336299800f013203342a38101801e01f414781010482026c14b810f8bee2e4a080c00f00fa047c14781010bee2a7c04d92808203003c03e811f1562346c2fa82fb24ee2a8a066c00f023e03344f48d1b2aae0bec93b861c819b003c03e811f141e28342fb9556813749dc17d4099851e0a6489b82b4801f026c1bf80b1001e3d646c28eb101da026404d83811eba545416a8f090cb603347ad82891cde03c40808f4f2b06120c1b281e72cc228ca080c22706d102660668f5b001e03b489b8f37013239bc98a84788133361475880451eb2035c08095150131040600780ed019a040479b913729620484519819d090e3d5a066c00f1eb244dca588d85008203340589313261e0b6c1e3812110863cda066c00f051e026ca8a8c8b090611cc353409b9b0a3ac40228f5901ae0266ab3800c801f003c04c8f5b0b1a3d6204cc00f053200342c88f58801f3d646c280d71d62011404c8eb10b52089c14c8f5b0152109c20e8f571e9e12242398f5d001e3d5204cc00d27be4b4a032c065077e352435c929120ee03249d988b11afa52c403a88a9166d01961df811f29be0efc6a490770192088cb3b80650ea61d6c3618833220a30040d9826080cb0efc6a49077019259dc225803922a9018e14783db0c35017602e80631b0a0a241478c8b0082166c2f7807d023e545466780c129c213144fc915928aa15ec5ab40639b0a01746db80631b76043c2998d6d059e54546b89331062235fc45a82d5118a0192031c48900bb017408f80631b0a2a842648d1a80c7017403e811f00c63614274832f008236e42fc809880c70a2402e807d023e0a3c6c2809b07fa17e46dc804100c6186cb178d7903e603441a28db50fbe2ce45ab823f0a1a28fa04dc05d1b0a0a24006811f015e36541168099019a2ccc02081731b7210ec1328965117635e204ccd711b6e16a400686c70dfd017602e800d02aa02640208aa0813301740068099015e0ff481a855b204e01d40e492ef03410266006805d0132365404d81ab06f630fa0d5c22d02e60dec3c941739d964d54075409b9b2a36140aa811f03e61db493b86fb045e5ab42e6860b1b72240c019803501da35b404d93110676191a04cc00d00ba36140aa811f045a02640f98aa1008240d42ad910d204d02661fe800d051e186c81a855b204e026488641559b0a05546ca81731b7209a413280ed1af20dec144928282e701040ef80c082ab01f414780af07fa17e46dc80410c3636145f586b9018102be17182e105aa36146dd8a1f1ad90176006807d023e01740aa80411b7205cc2fc82891b0a06ac05784dc835736e493b830105f619a41918ab701da10c413395831af105ce006805d02aa010403e811f1b0a4fac35c80af1b72156c8fd937682ab2a8408f81551b0a077c513415580fa047c6dc85f91b0a289c057c6c7041636dc6b882451ad901760aa80af00ba361408f9311265205cc6b6405d82aa02bc00682e901ae00bc0d58ed5008a01743d185ad242a08dc2d1856704ea4e6c988859f265244dc0e595852abe560c6eb833c835700bc17480d702a63ac408f93112652396c0b9c0ed2962072c0cb88b10bfd055600682e901ae469c6ca8f8d005e3ae40a9d42f19d102be057815320de00e4944857705122e940aa81730132076c2b4843482e72b0c19e833b2522486a0aac11f0356090a0a9d4b106020cec2348ac32286086c0e5803d190d02be174800d1f1a365415d8eb880fb047c147807d0512054c0b981552a2a566c35c88b12522053ca5892772d2200e4994875f015e020486691cd1ea201d41064155851e01f41168155061e080435c88b10b0a4a440a795cd028607dca5882d52d2201cc1db91a716b108061878259051e054c0aa800d092205cc100807d0d8e2d6463481611ae236dc2d485c3116a2314198906d05d62ca2198c2bd05ba0b54510806580ca15aa187c4c900f90966147811f1415055603e84c900fa0a3c642822f0402054c26286510d36120c23989f9219a214c0aa84f709e6465489b417382a601f43638f5b1eb23ac40b9858d0b5254542e182bd116a12242398483118a19fc7ae4201851e01f408f820b04025454acd8172840301f42648200841722c42c281fd29610806147807d2622122c058815305c200945ac8a21234e2e4403287070401054e1478aad00fa0104031859d02a643340ef820b0f364c3401e931309160cc42b9857d0b06177c5ac9707279a35248d38be704c65b8c3be82a501d9082e10581730532092c241847308361a9ca8a420b80fa0a3c0ef815327ee433408f959b045a15cc2be820b0496120c239966304ae1e14597815510a5082e147807d023e077cacd822d0ae6177c2be804116b2054c9fb800d096a533c69e41df851e244c93b88b082a70a3c03e86d50da61a4c15941019eb609a479b408186962b0a03ec35d051e047c0ef93a51a1a01f404081530fce00ec04d92712c1a1d4c5544081851e047c0ef93a51a1a01f4040828906ba054c074810124ee02a2080c2a313e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c00e80010042047c017805d099213a202ec001262200bc866879b003a44dca58800b05c204840948333012500be000879b003a002c04c800f023e41f4599829705c240b45a48df2804344dca58811f05f64c2c07d892080030264006801d01da00cc000800f01ae008402e81611d2a396c0a983070b8d00860078001003a0a240058099001a01f408f828f00ca31a40b08db70b7e00842ce861b281a018c95f821f0df607cc0688115180e177c7e881928043003c00081610132003408f8547204e0084aac8b330df61a540c9401d8016000404c800f023e0a2400e802f166e4bbc03a809b0146028402e806509523522050c00d02c2516405040a3801e000403a800b005e437c01c809900fa047c14780410b3a186ca068063257e0344a92945523ca4e54abd96991a920fec5ab8b4f29ba40f204dc00b003a00bc0fb8289001e047c147931105a607f4ae489490136010430d806302520cec16f82fd0fe5026e005831f01271e4c0108f8e805f002c0008099001a003c08f80d7003e0a9401085471b723b5c7f493112aae171a010c07d061a4de200ec0e90072002c0008099001a003c08f8ab716ee2e840bf9385221e5a6400f82a50a8e102c61f8a748017030c00e83fd00020264006800f01ae01740b0802f01424c44828935d113e002c41f87b10042063c051809301d9008604c80210186003c00683fd003a01740008161014203249889051113e20ec46280d72736047c9858ff7013241441fe800f023e29d404d8eab1dae3b643839281289503260648437038e2e5a064c2e1023e028c12140c38b3a030c986801d07fa000404c800d001e01740b080a081870a3c01080412d8a167430b85df2e0e17bc00e83fd00020264007807d05120174a6e8a7502c628e41588b5701463b1407540218132003c08f81f3003a0ff4000800d00ba058406180a1261a2b1498582e10aee008407c8289229d030e007801d023e030c02080d10e9e0bda061c00f0002007402e816101320ff400680a1262250b2050ce9506f2396a00ec01d0132003c00683bf07fa02848d380c901861a8417082d5033903268af811f24ee0e6c1b940c38132469c007811f03e60d5c3768d49065e1df454986010ca102861df800f01320074144811f03e60ce405093110d424ca463480ed0596065c52140a1823e003c0f9915f28aa01f4094837329f622cca1685ef296500760078099001a028400e83fd077e352406193950192039c0d591a7051208bc066818723c1039e5618c59234d03361df8d490186039c1fe822f03565a9cb818588803b0efc04c800f001a352405080c307fa0ed41dc84a70946004c00d801d019a03f40d280e7234e2b0c11782890b121bc42f6943681fb02646a480e90946129c006800f023e15dc11980fd0356469c25a823481cf0d6c07340fd8aee1bbc37a84ae819b0efc04c8d4901420ee400d8013018644dc0668577189208cc07e85dd09d503f69c7839301cf1e4c8d340cd81320efc6a480a1051e0ee4901809900365ac2061c21b0146324489b855081430264147857d29a203f405080a3018603aa050c00f000202641df810118d205846a480fd20ee0a2414794d10afe15f41fe80cd002a005c050822d04ba13acb2f860e819b02646348575001a003c11980e705aa0332073c00f000202646348161077e352483b800d051e5344235857d234e183c3c980e701d22e945f29657197e0ecc278410185120264006828f29a211ac2be8575261a4c4401e91972452469c0b981010f2643348ae40fd85120a3ca6880991a92168c2bf857501923244b8385ab0762560c1f480fd24ae465a07ec099001a11ac9e685d3045212441fe800106de003c6348161006a072c07480a10842009c607969901fa36cc620865d20d9072e06b80ed0c1e560441141a5972e0d7c16a81a4819b0b8c066906c83570b545cb81a585c606768368c69019b30845104001819a000404c800d00fa047c147828913da283c4ec8d4911e617dc1ca88d110d2454c501846b0b3a5b1430d97030c2d0336000800f023e07cc0ce81a500fa047c14489ed0c520334500918723aa2822066c11f051227b437d807d22be0334a2a8a090b7e52cc50685ef0ca10696007811f03e627120cec11f13b1000604c800d023e0004248804113fd04a619d91848003026400680d700ba42f400040cd851201f408f89ed141e18a48af86451411031620e80a8813300fca8a8533013203140b980a9039503160628129013203340ce8792818b04a41df805d07a2010404c803f0a66003c06b8f8d1cf23ae4062802d02a6491417590851e25033609483bf00ba0f4402080cd01325454299800f00fa047c1bd8297087606944b28f8f018a17dc94041a5813204a40cec04102ab12241384129819a0264a8a8533001e047c17b8483199e11cc244966310a60554094837b052e10ec4b28f53189d04a6a8a82bd00fa035c85187930b7e3d4c76a8db71d2a04a407640cd81320a24299800f190a3b2c241847309121e143a78853019a1e4c0aacd951f1a39e47c486871f21033687d9218818b035c7c68e791f1e09347bf4099818a32144fc80cd2a2a0b540628381057a14cc007835b0132067424184730f0a214c92f8f01057103360628c8507024fdc86682570ca10316a8a82d507020ce4144800f023e) (ReplayFast.packedGroup 6 0x119c37584f726365c2200cc1970032013c03092310b3a0d849168616809f0064030822304ea065c39886eb0bae182c309872d2da6061420d842307ca003c4ac80ed001a3524019804e8033065c11082bf00c2088c30580190bae1bac37d827509b20ff40c2841b08460f94007822d01da00340be803305de42240c595410d321e6c498810b01825a74510883918d10bbe030800f032e088c30580190bae09d40d78d49009f013c08541858bae47f424d8a9d03ee07e40c281af1746003a15fc0612d8a48c42ce830d0c2e07e42ef8cdc8443148c0cb419397be2f6c19f819283d7003c0f580d30b3a0f6a0f4c0610e4a1cb43be805a82a7199438c81e8826705b40dc821a8137132402d400f8b3a026c03091cf002a005c00785df1a76538c30b841f10aa45e450996ad03ee07bc0ff920d09ee471c156847506e6088c196830c801f026c98991cf002654549448061070a003c1108191257e04cc0a94221a39e004c2ce93132a2a4a24030842f0a76506ca6894c907da2efc9d9822114460f4c297400f813616748e78385251203b4009951500c2065c217853b2836532415983ed090a0be400793b314460f4c6a484d70a860afc1774385aa2a4a2403087530eaa065c217872b24620cbc1f64383a7d621bc692437da0ee15ba196c59d00c217849188281065a299c19086e90e4a016a165ce0b1c1a38546a98ddb03bf16443cc410b81da00346638d851eb24f7c75885911a164d2c3f7810b107a3d3c1c283fd1a75051603081452461026ea8a83f1013612c40ef837d1a91077e98983f12512077c1fe81530321077e94480ed001a00cc1c188350b5a026c26283f1098e01840ef82231eb236149818eb0857f2b0c1af924483bf41f451390771a91026e1f9819707fa01841f89289091206540068a75239e4c4c00982bf03be34f41dc809b29a10afea4982cb057e39921f9c19707fa0fc4a8a9313001a06740ef96231eba3c241648e6e833b06749ef41df80c217bc5ac81df162a419458943f187e2065c1fe848900c24a24988819507a629d404d84c92bed026e0308a4b09021cbc0f4809b074a41d443243f1aa2a01841e9859d2512473c0098015001e0fc415994d102ce2efc3c443f1801e01848c2805b0e6a1c843968bed0a9e5034967846d0bd10fb603096c518310f7603096c4856b0184125c0d3044507ae0308222832f07ac24481970322092c03082b483d701840cb81eb0322092c15ac2b504460184b87859d146e0c3406780d3001e0f4a15ac061191a2fbc5f682b484970184662419780c2065c1228283044616749448f83281a1ab20cbc24b00c206442ce970f02a64c3c91490af090e018410f85df146e5c3c2ce8fd114ea1a3c7fa830c82a7018410f85df146e5c3c2ce80ed001a0f740a9819707d30fb4186419780ce294463481992d39054e39a806b02a6019c5288c69032e469a1eec4031fa252a44e3873500ce054ea31801e812302445288ac70116054a1edc0610c2e506cb1043bb80c21a1438c81e906950bbe1778ab8876f086ca5a8208824307cc08083030241006630980192da50dae9c4889911ca20643bc8307027e4f241b58615267907ee0fd8e6e876b189ca07400180024daa02ec00100b90ec60008c5a84b7000412d43af800220da1cdc0010c310e4e00085b08723000476741c180020702034c00100d10b9600082e4851b00041464091800202421c7c001125d0dbe000866c86d3000423d435d8002180a1a5c00118e10d16000845a8237000408d406d800201b219ec00107fd0cee000862e866700041c7433180021b82197c00118350c8e0008760834700040d1430f800228ea01bc001006d0c36000876a85df00044d342df80022a3a16ec00115810b6e0008bfc85a700044d542b98002222a15ac00112c10a96000896a853300042e040678002019a14bc00118790a460008816851f00042f8428980023252141c00125e109e60009080817f000405f4271800254d2130c0012875097600095ba84b30004861425780024cca126c001266d091600092f284870004a79423f8002526a11bc001292908d6000948c845300049b1422580021e72055c0010155029e00080a6815b0004056422380020a4210dc0010449083600089628417000448842018002243a0fec001122907ce000898483bf00044c341db800225ea0e5c00112ed071e000898a835700044c941a58002259a0c9c0011371061e000898e82e700044d141638002266a0a9c001135904a600089c0824300044c4411f800225a208ac001137d0406000895e81fb00044ca40fb8002266207cc001133903ae000897481d300044c840e7800226ea06bc001133d03460008996819b2b0c6ca40c987623e0a061d68f15a1028e0d883570dda0d7a050c2dd002e3ff204dca4b14f607a204cc2ef1e3e3c6c1e28d7a812735841348dc280fb0fcc9c44065816607949754063803e08ec84d405da3e20d4c3a685688083035c04680ad01d900be0bf8716804310dc1e8922a803b0a8c7c1400f894e414a005c4a3103500060058099001e047c147828900020084032801d0c36018c01781f30229007600580990042019400e80ed001a003c08f846b00ba103caac402fa6220a3c30d930f005d008600093110016003c08f828f0042010430d930f05ee00be06884108043)) (q (ReplayFast.packedGroup 6 0xafe3ba84ba8573067cabe42b5917e02b2159c19f143909de01a8276853743b4005421f80c2087a146c579001509f60cf9564832b01840ca425f833e11fa0fac12b03e9096e0cf94c48497067c66f424980c25c3a110c061188508460cf950c83d30184a0d405d833e01720f0c0612a35076e030923083b30184a6841cd899e002a0cfc53900150626169828c830b0b7c16841838aae0c3a0becc130395045e164811682ef2f64b8541758b2634020b9c1971fbd055602c916a82731af472141258bb618ca085c12b140d04160fc8a8681870b4c3b34071aabe00341e39026802705548d3400b82ea002c0308013032e01c41f5920280e3030c0cb810500e2042c212848b08e612244294071802612d4038800b00c22d643e3812505620cf4527412580e2002c2f78ba7173a2994a4281728217004c0cb83fd27be3524251810b09be0034b4e8fdd090e121474a8a2101e60a6a085c0131a92128c9ef8499021604946d38da5090e12146348a2101e6196422e85d92a6104960098d490946042c24c81970b2236d46d9841f0856121c24289c701da35b451090f12555042e0098499032e0ff46df8da91b7a121c2428d6f255e3712082c013096e12d4038800b00c2272c2e88945023601646db40c3802612cc00984b5002612dc0928aa10bde0184556800b00e228cc08588471136233432481050b7e030a092c061155a004c55a89e515a2076c38693b3152d042e108820f03b5041655685e5278631143ee88970e9216fc46d8ad70f2a1c4a04dc22304920c32038c00b01360184038834f02fe1674742407180c2088c0cb853d00e101ee030930f07d101c60cb800b00e20184621859b00f501c6005806100e21d8c3aa82b280e3004c9d9809b032e0a1c0fc81f1019e032c9a981cd13ae10a405293530196033c0ff921103c229ca005c09b0026065c030860b0c2615b49d9800b0ea21d7481d8721020a04dc348898d00e20ec2082c06100161d7400981970dda182c309809b276615b411181050e4240ec2d5822d219a1bac3a8853b057a0d74092841b09160b9c038929f12f2042cb02412580f6096c612400b801611dc005817702fa01840cb82230136002c0928139216a0ec40bb872d00264ecc29d8a1707661e6c2458cb100f505f604d81970c16004c309856d00c2088c082858924524372005c1770efa0184396809b032e182c00986130ada088c082822d05ce4ecc29d82bd02fa15fc50b83b300164264214841b1262119425b9117087658120bec72d0efa184c305853b280212dc40d837f0852106c0cf9117066258120bbc09b032e182c00986130ada018411181050a762cc439d846314c105d625980128217004c9d9806102ee3432082c7250e322d8c34f409b832e004c0f5860b0c2615b400780610032128c1d6903b0b12088c31f874127661fd420d86710f36206a00cc00f00c20d2a009c019002607aa02dc1891591013e883836c80270184111801900c2012c2ce92312d8a0c3406781f103f2026c0d7822d009e016c00981970d360494085848308e610a4a36885319ee1064082410b80b6026c030801924625b1402781250d361674025830d03f206bc009819707fa35243b48a7505aa111c0c7853d2db62bca04dc4c900b7006403087892d8a5344918805b0546076202dc0612d8a013e030859d045a42d4186404b80c25344918859d045a18c430b81832ded0066025930f0032012c027809b0e5a065c309853b00c2016c18582230c7e2f2a04dc06107a20b6202dc019032e013c02587210e5a1cc4309860b0a76004c0ff96d307164944827961900b6199c1e9405b80c211141a5404f80320184125801900c2013c31f8222809f013c02587210e5a00640cb86130c1611341a18c0a809f012c390872d0032065c309860b00c20d44111863f245606bc3418c0a8097006402581970c26182c1dd96d2809700640cb801300c2012c26b8223245618fc3fa80610446184c12187410836013c82792291035013e8498ce1232e427a025c19700320ad4305806100b654f4b984019801e1a8402581970a7623240858175071e0184111800f0c26182c00c809b0bde04c4116835d12620e94027913914a505de2f7823529f60cc48dd870082eb065c3058613001e012c04d80610736135a085c1970a76182c309800f0096026c030935f09020ae426b401980c22e2403081970c16184c007809b021600640b1410b80c2296a04dc6952da500660308aad0116004c04d8061155a003c00994db193e006204dc09b17aa03760bb850327b1026e63293e518d62f12025c00f0026018419c835106aa0e3c0258aad1706058c5c48b4114b6140c13e404b832e0ce4007835501ba012c009804f013606ac5298b6f0a061c4204dc5ef2271013e2f78b8b14b22dc407d87770c4e02ec8b9404b867617bc5559139154900665c18b8f02c62dcc5c48b7b16524a7452d40138032004c02580610135012e11080190026065c025806129a25b142cc953308ea3472025c04b001e07a488c404b8d421bac03096d100b5004e00c8221032e0184027838b0216004c896822280270184a6883bd0026006c026804b02ea06c4053410b832e577400c404f8032065caee8019032e0184396860b0c26042c11185d706a2097c37582211526162416a804e8217065c88c800e809f) (q (ReplayFast.packedGroup 6 0x31da046cb6516ce1dec07482170ac202344504189954603a4528812d815a049e04580ec81c7132c05cc0e9169e02e40718059099a2802071c049017207340058aa3153e36e205cc0b901d22d945a78b6927ca226c466821700922d9c04388090b7e0ed457186210c922d7c55186f7153e0e5407180ed067a02b4141812d16c1038e041808b14a2030e29f829c817303a45b28b4f16d24f9444d87b7113221f43bc82171402016403e839718a2158c05980b916be2b8c9d9863f25d25892046c4b516c203a45b2821716ce4f0c44d88cd113221f43dd8a01010e2b8c046863f09922d3c1cb81cd00ca2dac551874b19cd023636380e916ca085c5b393c3112a21843bd8b5f0c4e3144669839d0b02195c642800c810f09d4111408186aa29440458aa28023021c0468b110022290c0618b0b0092020421c800f01c60e2c0f98b0d1516152c1ea8fd481c72c2c0f980111486083c0248b0d0102189c05d8b0105162c44287948b186e0f1487340c381020124586862703e602ec0468b11098e130c4f78b01039a172c587408d8022290c0f98049161a020405d862723ea2a2a043c1f30022290c1078081087201245868b03024e0234061833f010e2c42061c011148607cc581808d0102012458680bb16161dec27740118186131458580e3162207cc00889ef042602040248b0d0c4e06249e140c3802227bc0408049161a189c0f980bb161e091c26180c2848f012458680810c4e038c588801113de2c2c9c481899136233448540e383e600444f78213010210e40078049161a14e429f8b0b05161dec0729139075e0f54204808321f22c0a061c5cb1601020604084c900922c340e680c30022134c18540c3898a07cc58089ef00b2012458681cd16221dcc4958b0b249e091c2c380e3113204241778083006202dc05a887d031e0bd40c484b50a4e2c1c808917711622bea040cb0500922c340f98b0f0186020458085bf051e0ab44f7907d00b24ecc58394f9057f49ac9c183cc855b2c041478b010022012491584c7061d0a3e5878049161a07cc56c862922ca27bc0088a43041e20242638b0a8103030c0248b05010241f411182039bea18fc06982870e8254f4121860700fe450c01382310b120ab4b8540818022290c0b784c300920204586416f8092088a061c0c3077e2c3c0248b0d125607cc0b789ef0426080c585938900fa053444c889b00a216ec2db887d119a2a2c2598b0718ee0c7493586590fa20dc43118ce68407130c061416f8996030a0a6cc3127861d2c3684081810248aa061cb0f00922c340f98b01027a030c4f7413d8b7e1ddc09e88d311d653f4a07413d8f761f3c1cb81e52425030e5878b01098e012458680c3161500462638010824f2c0c0f98b0d16122c141eb8861118e049c7df8b10824f07cc5848b0d16062c141eb8861112a325c585886b0f7614e40938a42810f02ec2f340118022132c5804011825608641698b0b05f21584147889910fa05bc43783e1027a053457d8b070d62127c1e1801101520032008d12b02560864585828f02de053414e853f162218b419c886f15f62c1c35882f905a6158444c887d027a127c1e283c3073245dc1b183e1160607cc0298057125624b458484cd040611541cf91b31246121458785cf0bf652243f18e33010e0042147c3e1009207cc15f80bb160a02e456c863f01662c0c1698b0b161a11341ca917b161e073414742bf961607cc02480e316190a3e58882bf15150a2e5808b0b03e6073458782d3161a16fc3b3836f051e27bc00f805905150a3e1a5828f06590d2e58081f31616073458793e51136233458683b5160a16fc1b7853f061e48aa147c28f16122c0458581f3039a2c3c58685bf29d64f9444d88cd0c92164c16988090c421d2c3b383b5160a11bc44a8885113221f437d834b01061524521808b07be22221a5cb0d161607cc032804e851f2c0458581f3039a2c3c58682d3101218843a593e5113623341da8b05113221f417c828f0b0e013c4f784b700ca2c1a19fc33f039a2c3a19fcb0d0a720a3c19f8b0519e6130c58085bf015a391219fc4c713de12c458381f321fa130c580428f83e60cfc29c828f14850cfe041800b16161904587833f148644ac87f900513de4dec583433f8016190458782d31616020c2928b0d03e6023419f8b0306962c1422483e516021cfc2df836e869707cc3138809160243e41a1c3d501c90cfe586818f061e2c04040c18f161607cc545808112122c42040c39514860b4c585800b03e62a2c045833f160a0e8c583833d161e1a4c3be808114fe13f4388433f8a36334a19ec6a92a260794027430f94860e545858b0d03e60b4c18781cd161e45ec40480590e9627bc545808b009e0794a89832d896e2c1a187c30f14850c2e5218b0b03e60c2c588430f96222c3458581f30617242454542f98ef21dd458781cd16210a2e14582ef948627bc58682ef0aae002c3bd93891f7a345c5878b110c822c22177c89b0f6e07cc06f828f81162a2a144c0ad01d909de05681d101d90736262800081bb022c06e400189920734349800b0a2a070429d800115460a3c07641cd8d26002c28a81c10a760004076828914a2069e04580e8804b1a4c3be8025219a002c0e6873b09a6069a001c27700050b660cf89fc85a356dc07d4127841e049a164c59727d1) (ReplayFast.packedGroup 6 0x3d647a68d8500d63ac417281de8097064402583fd0ed229d200cc09b003102c6915816e8153003c0b780a92e29026e005803b02de026c3c080b10e8211042ef80b90e460a6c10f40b9a75a090a058c00b0f0200940079077024a02be00587810b3a087c05491c70a6a1a840f8833f12a5026e1ee81d90152167404d403b8016130c01d407b817e5bac1ae403b832a02a40b7800b078205bc054807b051a067c0588aa100760ff41528288807705bc915800f015201ec146800d04ea00ec057407b83d606441fe80a902de09d403d800d016202bc05c803b807656447a687991d6102e600581af0932128c25e84b505ee4c3cb0140b180764f7a03dc1d9032202a40b7837f08a6166c21288130172016c05881e90e822a8403d80d9056e28cc0cc81568153002c124814524b6076a01dc00b098a12c426381af1a920bda002c489091600ec76c8e990152109c7f3841d1fae0ff422995151eba0af46dd81610c3e3cac16a847303ba3e447f0819b09b6001462a8516807702a420e84270076114c01b95150b420af4073953708e6214c0d285930e0a04449f488d510da0d1408d8c39022a3f4a08dce8f269a399208acc390d0e3d3a088ce911fba3d5479184131da1039ea8a82bd006e02a420e83fd084e114c041856903ba0b9c239885307162d7411281a5022206942c98b5d2a2a0af41bf83750cb24fa446a88dd11220454569895b037608ec07385130a323f1c1ca84cd09b220c402441158b26545415e93e911aa377c08a909f26be133427a82d7061a046cb9093391fa5069674b8fdf1fd236e43438f5a822b0454088ce911b663f747aa8f890d9605840cd81110cfd04562c98b5d06ea19649f488d510da0d1403681e1034a07f408a85f31f8e228c2dc821483c3016448d81e10be63f1c61885b911450d166b68c391b61039e4ad8a2b01ce01646dc8db71b6236cc8928d70844b02a41c5841d07fa00ec2298557096205bc3a0823b20ee06bc0b881cf044908ee9b68fcb1f8a055c0cd859327d2236428c401b80e6006c356875d1ea103be2c980ee841b069404589d10bee08ea0d2c1a50bee08320c9cb5d0bee0bb20c4c2ad29f610ec388823480f3022c13540338a76149403c853f091e124c2e68d390e661cbc37d80ad032628cc076800d1c8e00cc207818883271ccc3978df280f31a7438d87270d165cc45498078809301240c9409b8092026a101c04904050cfe02483b0865f01241cd432d80920e42191c04907190906024824084e70124139431980922ab2187c04927490c160248304861b01242e8430b80922ef20c2c04903090bee02486be85f301241a2417d809205f217ac049065d0bce024830c85e3012455942ef80923db216bc0490bc90b4e0248a9e857f0124b7142ad80923432121c04904850a56024946a851f012494c428b80922b3a131c0490f110836024820c84bf01245b941638092058a12cc04914b5091e0248b8e847701244e6411580920452111c049129d0886024895084270124505420f80922dea0f9c049150107860248a2e839b01245c841bb80922f720dad07920e106360249379155906262ca8efd0711059680482fa827f035c558808b14bd04b62448a7e822f123469840a78216029a077c1990e0a045a074ca0900de2962066c35f01990186b8f832105ae08ec1ac405b8322114c212859b091601ec074806100b503a6262800a80f708840c883dd001601ec7404061898e002a02dc1d903220ff418c842500c2088c3a0859b044207a406c848b0172114c02d80e90562096413180591af103a6074959903ce293a074c1eb01824db4025835a80b707640c883fd0632109403082230e82166c11081e901b202e44ff959900b60ada06cd449050d02e622980ec811b36547c68f3b1f3639e43438f92805f0d7c0178358810f021c5b0808101d202345b480b90df614e45288759025a05040778b67027e21fc44188790f6e213c46687cf11c203645a780590b7e503c93480df079e059432486230116181209fc081098602e4040808716c204b40468b69249a114409f851f02b658941ca80ef01d22d3c1b4887116be034c31f873f1a720a1a09fc081017207b488140ef825a021c5b0808101d207840778b5e825b063404040b9810202e40f08b5f010e2d84074818d01df21c42618b4e817302345b48b6b0ee2021c5b080810aae03a45b380b914a201bc0c680d9169e0da49de85bf00b204f45af8323057e13741ca832529b103662618080817303a40c7812d154502362628080810f12c4040c04901c602040468b68810302040748b65140207cc5b08c7708a22d9c3bd82170ac2226443e926b072a021c571913916be1cfcb8a8189036a2162040caa3140203a45b2821703122a7c00f808100f9023626480b8810303a4500805500a22d945b3877b010e085c49e801f011a021406c81cd0efa0094349825f010247342b08b3b00222c7c44c88a1052a04fc2d3881905e20bcc99e80ef03750736074808d010a007c500805500a22d945b3877b042e24ec49e8b692712053444c85b70b7623940f98b6118ee31f45269239039a17cc89c41f3896602e2046c01f01d2280402a805116ca2d9c3bd80b9042e02345b4804f075e05340f280b5267a12cc0e6ca0116ca02e45b49389113221f41df893b127a58945b0880d1696)))) (q (q (ReplayFast.packedGroup 6 0x44c0a981690302007c6c24181801e135c0a280ed27660cccacc416982a6012c6dc810f821e091a0a9c125025305a407c4113824a012c089812927be0d9400280ec825305bc08981531b0a0be413a8125009605e40c081291ece4e8c7878eb50b7a342ca8a83810fda0af495e8f6a825317dc139805902510606089812527be54541aa835101570984055417985aa0c8446b4153a76612b40d784d7001e1932089c16f02264ecc0d784ad05aa193400f932082270e5419c812520fa044c199801f069e054a089c2350226037c0b4c0591419055e01c93b3035e01cc13d8164822708d4156816f0f661ed443087fb19a609ac0898700815703b4048804b06b64224007843304f213f40558a5c82a7090c05bc39520ee0ab4ae08235016e1c020a2c0051a9104b61a38a5c824b2d6c09281c1008904965ad804500961944033828882370ff414c8288822b05bc13a85a91785028616a82e31e55017e16a8010808b064c0258db91fd23b5c7ad8045022a33a417482eb1e521e6c74b8161005a017c3d588b906223fb40508654822b012c6dc8ed7008a1fbc2d687a9115e0c447f69311183a3a5a088c04b1b7200347f48ed706f23d6a085c2350e020ab453895c0820b029404e802681cf132c10940d585ce0042003c0071401033e06a8d68818f0b6c25282b4816f1dcc2fb8fac815f3d9c75a82bb1e95016e0d28fec800f084c003805b001e282202dc0071412276402d83fd032217e426189ff0b7e3fa2054c5f91eb5016e5068007098a2822003c101000e023c4ec400782de001c02d85f9020246ec501405b87fa18fc076952500b5001e080821707fa245c05789eb26ea17d41d4918f1132225c4e9887d10ba105c20a83d5018e0efc06784390e7e0e541d189e1092a10fc82581e5016a02dc2cb874b0c4a188c2508545000e02a2067c101042e02bc4f583a9113623342fa877b0c96277a063c3fd015e4dd44f585f50202085c1d4889710ba10541ea8417112a21848c789d30aae002c4ed874113be40cc66983c50b5d02be0638101042e007c05781c113b61d9c4f440af818e1dec08080af002a278c27f8ced0f5a274c05d874113bd031e08083fd04ed03166dc922b0e820f44210800d01da4d2c76b40af802a4f9a054d2cb23560f8a04dc4e108ae235416440958a8200548be40819a160114adf406987fa026a021c71d012a5c240bc400f8f02010c04080c70a6a471c0f781f1001e01a421b80a9010212c426180c70a6a01a421b842d00ea003c8e381ed0f0211d438e959d015e2a4c85d83e72e6102be3c0800f0102031c29a8069085a471c0f684752b3a1a2c34e80950a72010c5e9932d20c502a60518736801f02048e381ed0a6a010c3c080a9001e02bc376908d21261cec0a98284815f090c00740a9810214d40638781085a10dc89a873d234a01d41218cea810301a429c80870a62020404dc0ad11cd0206298806900861e0429c812c80d302a4021c04b0a6212c43c0856503e2010c3509367050e05ba021c4c300d2010c69c84c50a7202b43c0856503e21a8408c93670e6e1fc40768ccf080a117c0d382f080d3031c29a842d086e14e41c940438f02012c542404181362e4c07c80411716010c52e8239155d010e04d8b9300822e2c034824700860204189850b0abe225c42e88db0a4e02bc041841507aa193c5a18957155d02be29382470082010c04080f901362e4c5c5850b0626002c728808f155d010e295804316ea0f948b693490eba04143f840438a56060404d8b9300822e2c034800b01f2091c02184f508c22df4ac48b5b21f22abc0418a708087091c313809b1726010c07c409b80822e2c07c8247013602bc52e916f27ce0d0c5ba40af813601045c580f9048e02bc062809b048e01045c5877b01f2415c5068aaf0116161c5ad8449075e2dd2062c18f013614a4020800b018a07dc0c58b4328f20d5ca1691a92b6a039c25b8b7d019e11d484a40e78022283462982ff1655033e04d8041171603e412383e516ea56242658b5a818b026c1238041171603e4057d1fd22620f545ba854b155d026e0208b8b01f2091c040809b002202bc52e850d01122aba057d3e70a5a0604057912f00ea00e408540b9848e1dec506801f149902be9f3824700822e2c3bd80f9141a007c0b4801516b5026e020809b010102ae07c824706721c44557409b80822e2c00580f9048e149435082110232297419c8aaf0a1a1c42020c0f901362da402084c7141a03e4123809b0a720c4c0c884c316b601646dc404387aa010a04dc4c7141a33cc5ba809b01f2130c4388b5a813712c45be404180822972035c07500b700e40554043a22621844638ce7155d00ce18782a30559005600a80330085005629f805d00d6016c00a82110aa640da02dc05d235e067c2a0824b04fa005465990a703860314052816f07a641bc73682870aea235ca264043802a0174035819f0086167c02d404380ea11d41fb4015813605bc02e931105b206a4a8a8043269e0ae414380150dc9026e02e819f0422545415c88e70a9258fc551405d9a060174844406bae2a05ba02dc68b000a0f4c216816f14c201d42598475214a0a1c0fc80cf0f3e565a025c00b098600ee01d804b08a60a34241848b074a122402d404b8076026c0b78275003200346a4804b033e009405780c10bbe) (q (ReplayFast.packedGroup 6 0x56c13a8d85008a0044a8a804d0c5a00d438180b6809b00e40754045802609fc116804d169a027c02280c3015603ae03980a681573cdc004862d01560e3c4e784830ece229c12c40c3809605ac13080350183120c08c4045809a08b46c2801302b609d4025804502d6098408d8b4f016e210c842942c816f3e347568e09149e022c3ed409f898e004a026d057002500d605591a680270024363801309ae4ecc01a809f016e361416f8009009a1d9c16840b7852a1b1ca7d82ad046a007c92785bf21ee570204fc013006a002436384d727660a54025809f016e53ec83e8235066601e42c381190a76001a05bc0090d8e004c26b93b3006a098404f82df04fe0c8c0558251007e122c244847309061bcc0a883b70091027e00486c71f1a16fc1568f36806b0024363804b008a0bdc01a805902362d3ca16853b262212aa02cc11704b500d60258e3b04c1004e00486c70096003c01a80590182064c79f80130562593c01b81cf04b9016600480591f1a36542df804d809a084a02cc00f006a0024363805900f25b5412e814502d202da03cc79306f63bb202cc00f006a012c6c293df0916001424484832daa39bc45380c301b500d60048011006a01647c6834901ae283c0e683090279016636385bf061e084c6c2804d80b2058a01ac0090d8e012c17b94d303263cfa009c00f2daa0ac2004c125009a0ce40048013070213140258ccf0ca2545426682d50b0a12d4170803f27ee05bc2398d2f047a00d42d0835b04a64eac3b790cd040e162449f839501d60b7c03c88a10ac20b4203cc125009a0ce40048013070213140258ccf0ca2545426682d50b0a12d4170803f27ee05bc2398d2f047a00d42d0835b04a64eac3b790cd040e162449f839501d6120c92f82df100609b4168921900f2027a075c37f0796212442588790ff609ac136809f011631b201ac04d0012545416a82e1007e004c1c093f702de11cc6978483000a012c667834f188d0026026816f0026049401a803929d208a49fb86ad06ba06f40e48039006e125c06a80d3001248aa06ac4b518de352201ac1251a9200d4075409f82c617dc06b40798aba226444b887d0ff601e4636403582de027c1408035009a004c092804b048631a49ef831506420ca406a906d128e03c48288a21053e202c46a85a481d7027c01a804d024a012c3cb907702f2035400882e301b30674006409f819e049201ac04d02de004c092804b261a4c442ba93f7013e00d477d409fa61a15dc17080112622012ca30937f217e16145a68487013e0d7c47e81ad095202669f68d430586026206acc6920da0b049ef40cf80964f34038811104ce03b2064c0cf27d9030e0b080590c7603aa055c04b1cf9023687282cf1cf1018e0258df2809b0494031804d234e012c04680a51fd1024e0258092811b469c26f808d014b09a4076408d809636e2026c06300260094025848b090611cca8a803f091216840e984c5099a4fdc86680490436009c3c9808d009a42246f9404d9cf236540e984f323be3cda013c16f0c620cac15391e31fb209fc1048027009a24fa031c03702de004c092804b000a31a48d393df1a9202940d7826104ba0ff4006853d2442018a052c4b50025018e51081d51ec9012616380d4806b5c5406c4013824a029402480350096004a01ac063024a01240648c75213e056c0b7804b01ee02ac18a835306a2094c190825104c2545401a809101d900d6746803507ca139cace4035a1b21ccc01a40ab824a018c02480c9213e31d407b80c306aa02aa061d23b01860d5a07bc16f00965c544aa8287067e1d8c3ae914101ee0424a8a83571a922ba40d741098eba1d8c17182d5045e32cc2c484710ce103de1a883372a2a15bc6a440c982de012c095803702da14cc98882e1007a00441ab90672e2a3bec9ef8a2106fa0b0c8364049814a012408480050192018c025848308e60e846678489098e023453b8cc30de637ca024c10901920294031835b090611cc92f84c714ee03dc0244109814a04948d380c900c6056c092835f06b62e5c16a82e3062a00d60068c69144241b401a905c81ef091c07c871114b901260248a7c8193018c092804b0a8604ac811830b02a63d6c74b80c9053a001426f8fe881931214241847120a23fb458c8172814b018c0928339048e01045c280a50f2a2e4c087854300de0c6c31684e50a02120c0a984df0fb9029619c8063014a14fc18d40a5848e003c5c5877b01f2010419c806302de428c0968a5d211e004404588f5023a327c3d68109014a02ec84f8b7521264a8c15382511fb203245d140a58dda07dc0a381492126502c116909880c704940948113024a3654052800f00c6361400f812d0022327c1998235055a53ec3bd85871419018e1218062814b044c6ca927d022605bc0318d950f2a02940bf8b930692004488a8fd8814b044c6ca879502de018cb8a80d3043a04dc120922b0e8214dc121807f211605fc48280a5039e054407b900902b104de6c281131b2a1e540b78063009605a40bd93111fda0b3409b801082f7475c7408ea282d305bcb8a825d006e073c0bf824282a7012c1858db8828b027429b8037039e44fcade843502f62e8a031c11300c63654092804b1b7209a40768d85016e0512031cd95009636e413282691af203b412e82611b0a15040314113824a) (ReplayFast.packedGroup 6 0x29840148177280601ea014ca6100d2018c00983bf04ea004411980cd06be28f48cb80291f1a39e40358161058219940408ea8807f01a4031803f09fa0a043aa87630036004c1df82750096167c118822f0dae00441af806b017a03fc044914118bd01a6031803f09fa18e431e87630096003cad680690b3e08bc39c8339012602248a082370bfe1c441874093802213b48a08d2a80d318f431c95ad001e018c01f84fd0502298403480890eaa012ca12813906ae2892044c011166a0c5c18280892c1d01a6007863d0c7256b4031803f09fa0a043aa8013009605dc34f8a250672132c0c440638502006c029c04b2c7d00fe140875d0036004c02580530b4200fca8a8a61287a018c6f7938f07a2040a031c0530b422984a8a9403050218e40bb863f00f6004a029c2810c7e1d743aa87630036004c02580530dae32cc031807501260cd43c9806907de3e346ca83792181024e0fb830100f7132c0374075850218fc3ae8763271e2e5c7a8909f252201be0d183310215018e13a806280a70a0431c863d0036004c1df804b2622167c09c8a610cca014c34282af0d1a418c84f907d2c7d014e33193110096015c83a879311ce014c6f7405785c60d7a029c04b07de3e346ca8e7906f216440e281611d7a37740cc8938803700e400d8013000a0f4c259807a8037006c3a080050072004c03a8057037e06cc04b806f0982511405382fb00a501be009807500ae00e403780730106007c16f809b0a7a014a03ac01b00e600e403a8092813712fc9d9810a81270014009804b07a610b4122824d0506014c85a8c29288a059c9d9818480eb006c00280390026012c25c83d3085a014a035c8571f1a365473c802d02c20b3c0408ec2803701cc00280370072004c0258075072601ac00a80a707a60ff4210809d01261b1c088809b00364eccb889717201242140d8925103ba114457a409d87fa133c894875322aa006c0884093800a01ac1fe80390222004c03a8393002a024c0a1810e8127001403583fd0072044403a80a70726004c04980728137001403583fd0072044400983d300ea029c1c9807308820e9cb8a8ca72112450c049c4c9003501ce13a800500c7018c6c2406f802612e403d853700a5018e025800d1eb63ac40ae8f5880af00141e94053848a093414196eb1849011e0098d85077e09d40258f4b1d6a3d9c2c892b3070d00d6028815f005a2dd45b88b6d128205340278c77067a341405a8b4a80630b5402e401b855a007c2fb95c08027004c0188037000a00d400d81bd008e224c63a804d096e30a41b340478062006c0e481bd008e0d5416a822f00ba00e411482e3006e001400486c7006a014c02b809700c609fc4658bb880c700c4b8a81af27f6128c16e405780964ebc0db8d4327da1c14ae040538072032c04e80730d5a0bcc06396c6803700c401c8047009609c4056835d04aa0bec084801a808f00c400280090d8e00d40088013006e53a40648157008e27d49ef4047a9d2001401b8011019241bc2ba9395007208a463a804d0a86028c07b938e8063015c0298031006a137c00880350012014c2df803100261b1c0259027008e4f7c2ab800f061e01bc1af4057806a0024029803100260b8c51086cb27bd014e018801300a6004417082e3006a0b54025955f01b1014e01880530502004c01a804b057a3524aaf8047001e0d7c1ac821d064e478c04b8e31005d011e01880351a920af402982810026002436380472dea0d7c1ac8263064e1d9441984a70432135a023c031009646f4043403180a6004c01a80092a2a2c5c245848908e6120c66782bd00ae011c0188f691b8a028442d861f1dc100c6025806300623a8472e8e9b1d3a39a43828593198100c6025803101263cc47968bb11e5d024e0498edb0c3e36fa049c03100960664077886305d63b7a031ce6f0d023d8478680ef1ecd015ea8a8b17009616fc0fd80570d96079c12c834f21123b2202ec2a303420954b854057aa2a0af43638f5d0142015c02e82ad13ba096202ec29d04b1015e02b861f1dba06646f540579b8206646b240538026014ca8a803f0b42122c244847305aa34bc3b1875d0c19014e06780348027004c03180350026014cb2b80350026014c00480570b7e5c5401a80090d8e012c9d193af007241dc156830512f21414053405780a6004c01a965700963fa2029c013000a018a01ac03505da014c0c985f9169e003c176804b030e2d445ab80e501760f5402780830522150421940358e825c54009833905da061c01a8053032617e402e8b4f149e44b406e8b54806b0024363803500962d5c00781931eb5014e00486c7006a012c7ad4045a25a021a01ac27501c1004e13a80090d8e00d407080090026469c24492448027004c026862d001201142df8052808b004c026862d008a014e12c812702c50116009804d0c5a0114263838f139e4f0c44d88cd014a1922022c013006a013404980090c5a0114008815b0096003c060838f2c720e540298057024e03ea02bc00f009620249e1874b11362b7446686730c9217e4a1680e280a7003c1c786fb0096247408f80e900ae014c40493c329d61d2431186251132225444d8673109a2214466856920a20f2432484fd04d217e45d78a5103c602d4294809b14ad01161668347280e0bbc08f800f0b7e53ac7c040358026))) (q (ReplayFast.packedGroup 6 0x132c02b80550049001e0b7801b000d00ce01e848702de006c019403da622132c985803d004a00fc02ac0db0992130c01089ce807f00fc025831e807f012c1bb8a3c807b4c2c01e816f172e0b8409d800f06ae00fca814051871e05bca788b3d205644e415f402580d205bc00d80251c1100b60258d851c3238546ed802d0b26385a016c16f04ea0454040802d03f5011e1c78a5914ba0c7452a4007800e14f40194045808a0402020d40308f900ce003816f0026012c88f400782de004c261804700820a74003816f0066012c02280210516021c0478e171ac653ec276816100ea3752023c16f0992004a020c16f002613240b780130066012c26584c3090a121c238800700420a2c02d4033806600d6009816e806700540258033010e00d48168c3509060aca01ac01b02dd00ce02580948043011401a8021010e02b404780ec804300d40288041008a00cc0ad82df02de004c13a804b00aa020c045804714a629741348021018a053202ac04102de01cc076403580a2010402280330ef6056c16f816f0026012c02a80150e822dd44a1807d00de150421980830306079401a933c80df012c054808680ab011401994ef112e1fec3bd815b05be05bc02a8183016601bc04382d3207a1884143823d04dd01be020805502de004c025853d00de01cc010406f80661dec022804102b6060c0f2933d29de226c3db80df00a205bc0098943006b12cc01a4055808a05bc009804b0106023c907808680a3011401994ef11361edc3bd815b05be05bc009804b00a90106019877b008a056c16f816f002612cc028804116fa01bc5ba83af18a244e40458161021e02e452e406f82de004c02597150e8201fc2f583f900360e2c90791bd00610146022803329de226c3db877b02b60b7c0b780130096014402ac3af22720394456808304d20f5404380690a7a43e2028c16f002612cc18480110066056c16f805116da2b940a086a92a265014151839500aa08bc1168c2c80ab09fc9398281280a08bc00e82552d0247fa028c16f002612cc1848011060e00cc0ad82df2e2a1d0403f85eb045e08b4b5e8b2302821aa43ff4033808a056c0b78013048e1de4028828f061e00cc9d993e5041e226444d81410d5231dc43e87b7093e11441ca805504be5c5431f8df500ee3e0a02ac16f00260ebc45680830116021c12c838b0a7a5284171890c80a305bc00984b3048e1de41118221008a056c16f820f028201bc043808f27ca01f499e8c77267e0ebc0c1889900aa014407980b510fa1e3c127926a80df05bc009838b0ef2056c16f816f0026420c99d404582c603ec037815b05be05bc009811f099201e411a8237003e0c9406b8257038e17dc8d986df227203442218045035501e60b78013099203e403c80fd0402082c1df83d880f305bc259801280df056c16f816f00260efc1058201099212cc07c80fd02821aa4a898c7707b20e5418383090ef62edc44d88cd112e1f4c0b78013099208d41a680d701f2063c0088c9f29b2071c0d583412216141c0348c89010e1b2c07a80a1065d01ae0b7801301ce01ac03c806f099601ee3bd8101075e280a03cc16f18c25c52035c801113a01aca77806f89962822035c4cb020101a6023816f0026132c031404782de004c023808b00d2130c07d4069808e01a40b78013099212cc045816f00260efc0b180f901fa082c10083d8808f05bc00980691b0a00ac11f806b099212cc08f8085011e0144528838b04b2247448f8a5d14aa011c0a6831d0b7631dc3e485f30b6e48e2035c16f0026130c52c406982b605bc0148031004a01ac008835700d20c0c376808b1492572c2ff406b82de00c4007822f00020b5402e833080d308dc0908b2d2399018e080808b138900fe13f803d05c204ccb928a8c804b006c00983bf04ea012c7c68d9501da00ac01f8ec100c602040129514807f365400d8f8d01da00ac00983bf04ea163401f8069269604540408f492622298a034c03f003603b475b840f14e900fe7c6801b1b2a03b40158013077e09d4a8a802501023ae2012c01b1b2a03b4018802502b6058403483308063006c13a804b00625454066835f147a3e3401f8e231bba057470d403f807e00c41af8a3d1f1a0334a8a827500c617dc09f406380963de201fc03106be28f47c680cd003607340b1803f0116096201fc013077e09d40258e231bba17f49cc40318026132c03180310026132403c403180c600c40098f8d09961324037803f00d301d473c4063845e0b5402e80310026132c264803f887608d415695c1121253ea018c03f00d201ac018806900d601d400984cf00c601e47c6806f1cf101d6151820504aa08aa037cd950036004c1df827500961d5c0b0808100de3b02035c013099e00fc03183bf04ea00441af91970ae201aa034c063002601a4267907c80d3018c00d8013077e012c03482e305aa133c19882ad2b8217dc703406980c6006c00984cf00d101be1068ddc80d3012c19882ad2b8201e42fb8e2280c71344009403f80260efc13a859f046208bc267801106be01ac01f84d120f900fe268930b195a0592014c01b00260efc13a804b0502018c034803f099e01d4014859f046208bc05e801101fe01ac2688c5e8053004c01f84cf00d2018c14086390c7e00a40bb84c700dd00fe0348063050218e431f8013007e) (q (ReplayFast.packedGroup 6 0x140a5937d27bd00260028555280e469a002c00109960004263801f0006004c18c800100ce00241bf83a1000a11cc013909f096e248c02f833b020e2aac9e1889911362abc42688cd0b7e503c71683c90c420e546a7400980060004004804d001a019c009800b004a12dc84f800f03ae01c4551400f80ce004c18c833b15564f0c44c887d155e015c716839501610036000802d00920024011803f081a004485087f120ed002603384b7000f01446a44003899a00060008007001a130c0058003002a55dc0048059002d00260098009156212140e9800e802b130c00580130096002400a8ab10c76003c29e818d26ca2aba007ca33021a2762006c0070002004c015800f0032003401b944f0cbe0bf200cc17d15410036009800100963614007806d0032553418c800905d24ecc05785f5010e14bc31d802f0aaa0aac01c8061020a011493940078992131400980010012003401086b906020bf400394c703fe053c23a866500761b5434b848524be0bcc02a86f8801b36140e591011541001e9fb954d0d72473417e80410062193455088570119000600084c30002001c00e80010036003400580030065005600580170ad200541258aa30906567a019c9d9155e2a5402e8aaa801b3614174801107a23ac47ac82bb0019006e00e8001000e346c0088007072a006a00ec4c90003000400e8067006a05f200ec01120ee12b401982428023007c0218045005a00f402a9273003a013cb4080528003131401a8aab039612d40008067002200d418c82df2786226443e877b152a27645538ee710e21ac40328aa480af2a543158aa68003000401a8011003e0c6435c858500c622c402d803325220bd4149805f03de015c11e93930f2628cc555882f1535019e01a8aa080831b6c0b7401182de0104008406382de01d40084019857a006200dc01b02dd002615e800880570af4015406182ae05ba017c2bd005d01761b58010803b0074008405b8c8e004202bc6ad02dd0156530816e80a747fc0b74051835e05ba027c25502dd012e15e93ea809305bc08e8010808f0af49904045a16a05ba021c2a3002100fe8a88010807b5014008403b857a4caa01bc2bd20e100ce1508010805b08bc0084023850205ba00fc22d0021000e0018007005a008ca8a8033006e007c00b403782de135463a83831a4a0864855914126424622019c0070996005c00a853f124a0eac551402d80060d54265801680071324003816f0986000c15e835906be05fc13184cb05be4fac01682c50d4a2abc5588faf155500b615e93eb155e2ac433b81b51eb9000e264801105c605bc01682d5045e017400382e1077e132c68d8d851cde3d6c7ae8f0900060032016c00705aa08bc02e80050996346c1c584832e5a2a8a014c0350051004e0b78007002500a631b8318804700a400481f50916121c2638022805300b400481f502da04ac245819701da00340338487091a133425b80910052465c9ef8d492d3a28842ba85772aae32745e6937f279900b626580098012001c2458487006e1324261800b27d62ecc21b8aa28013122c01686c7001200cc0fc81f102de034c06a8aa0806700cc01684c50436113a019c02d098a002c243848d219a53b43638009006607745584033a32e15d409a8487005a12348668123098a002ca7686c700124fdc25a848b002206e409d8bcd00622a841968061013100c60e589d915422ac40aa8aaa805b122c01a802b001e07ac9f58037090e2ecc21b808680570c6416f93eb0c6d00a601391a727be04c42468011059a2882013c489077e00ec0148533000a11cc241831b004e36dc49880ed1d2a3fa47ee8feb005605d2013c56903aa009a014c3bf0a6600147c6803b26da223c2448483285a505c0ee802792622a0c2df81f2804b04c40084023801610da010d43113b1005e007800b002e0084011800702de086c55191bd07a602fc14b827100720d7457689f326124b3a011c3fd015a52fa010c01707a60e54007800702de132400dc3191a362aac0e5820329de4f4c5524017800e00141e880ed03960744aee8aa2800f130c019816f000e008c0188e6f1b0a005c00d84cb04ea012c1df821b004e00a401089cf00d2009401e8e151bb6385c70c835b05aa163c9cc85a90be617dc18a8df912ba1f92014c0630059009e0b780310052006c363803f00d20ce451e8793009208b41178026807f38546ed8e190b1e0452011c4c9001e005c0038033099605bc011833900d200f41a894f1007e008403d8212807f05bc2658033000e005c011800f067200f411782d500ba01a400d827500960efca7d8d851c2a376c70b8df91c32163c1138d0b273216a42f9865b102a252c452403d800e01a42658045002e05bc014803300360efc008803d047a09ac3fe88010f9622743ec803f09da00b49b98a58807f011401094ef042500f60b782870166014c187804f09d9008e007821b02de00a402580250092008c01e803f00220d1c7c08021138900fe376822d045e327c15482a70c624264b7b8171012e16d42c4403d808a05bc81582bf00a21dec13494f1075e2cf200bc007099600f4007821b0d26167c339816f0052006c13a84b30d4212142448233002e00fc034802500d60d5c4338043004209fca87825309da0824b858bb309520b2a01fc011068e17fc023403d800e) (ReplayFast.packedGroup 1 0x426380010996000c009800500160004033954d001a0e3c004802926fa450485593b3025e011c003400d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37233 : (runProg 6 (evenMask 217) (s37233,get4 s37233 0) p37233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h40 h82 h84 h86 h88 h96 h104 h106 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R (R Z5003 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1930,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1930,Z1930⟩,⟨Z2774,Z6965,Z2774,Z2774⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨(R u88 Z1159 88),Z5191,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2172 106),(R Z6304 u92 92),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2990 u42 42),Z7127,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5532 u32 32) u96 96),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2351,Z6548,Z2351,Z2351⟩,⟨Z3188,(R (R Z7472 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4802 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1733 u42 42),(R (R Z5743 u32 32) u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2532 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R Z7702 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z5034,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1959,Z6060,Z1959,Z1959⟩,⟨Z2806,(R Z6989 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨Z1262,(R (R (R Z5363 u32 32) u86 86) u96 96),Z1262,Z1262⟩,⟨Z2215,(R Z6402 u92 92),Z2215,Z2215⟩,⟨(R u106 Z3010 106),(R Z7170 u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z491,(R (R Z4148 u32 32) u96 96),Z491,Z491⟩,⟨Z1478,(R (R Z5600 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2378,(R (R Z6632 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3212,(R Z7602 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z693,Z4859,Z693,Z693⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6839 u68 68),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3341,Z7732,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z1026,Z5093,Z1026,Z1026⟩,⟨Z2015,Z6110,Z2015,Z2015⟩,⟨Z2855,(R (R Z7016 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R Z5385 u86 86),Z1291,Z1291⟩,⟨(R u108 Z2277 108),(R Z6454 u92 92),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3062 127),(R Z7351 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4521 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1508,(R (R Z5660 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2394,Z6696,Z2394,Z2394⟩,⟨Z3229,(R Z7642 u92 92),Z3229,Z3229⟩⟩,⟨⟨Z713,Z4903,Z713,Z713⟩,⟨Z1821,Z5824,Z1821,Z1821⟩,⟨Z2668,(R Z6880 u68 68),Z2668,Z2668⟩,⟨Z3415,(R Z7767 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3680,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1075 u81 81),Z5148,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2110 106),(R Z6158 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2943 113),Z7071,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u82 Z1331 82),(R (R Z5454 u32 32) u96 96),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2318,Z6504,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R (R Z7396 u83 83) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,Z4742,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5719 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6728 u68 68) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z7682 u92 92) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4946 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,Z5872,Z1896,Z1896⟩,⟨(R u113 Z2733 113),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R (R Z7822 u40 40) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3542,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),(R (R Z5008 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,(R Z6016 u68 68),Z1934,Z1934⟩,⟨Z2782,(R Z6971 u92 92),Z2782,Z2782⟩⟩,⟨⟨Z259,Z3739,Z259,Z259⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5327 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6316,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2995,(R Z7134 u116 116),Z2995,Z2995⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1410,(R (R Z5537 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2358,Z6564,Z2358,Z2358⟩,⟨Z3196,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4827 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u42 42),(R (R Z5747 u32 32) u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6825 u68 68) u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R Z3316 u96 96),(R (R Z7712 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z5052,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1969,(R (R Z6074 u40 40) u104 104),Z1969,Z1969⟩,⟨(R u63 Z2815 63),Z6993,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z295,Z3771,Z295,Z295⟩,⟨Z1268,(R (R (R Z5368 u32 32) u86 86) u96 96),Z1268,Z1268⟩,⟨(R u108 Z2224 108),Z6410,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3024 63),(R Z7321 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z497,(R (R Z4328 u32 32) u96 96),Z497,Z497⟩,⟨Z1482,(R (R Z5605 u32 32) u96 96),Z1482,Z1482⟩,⟨Z2382,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2382,Z2382⟩,⟨Z3216,(R (R Z7616 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z697,Z4871,Z697,Z697⟩,⟨Z1799,Z5786,Z1799,Z1799⟩,⟨(R u49 Z2598 49),(R (R Z6845 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z7742,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1044,(R (R Z5116 u32 32) u96 96),Z1044,Z1044⟩,⟨(R Z2025 u104 104),(R Z6124 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7021 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3827,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R Z5393 u86 86),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3084,(R (R Z7359 u83 83) u116 116),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4536 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1518,Z5669,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6712,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7649 u92 92) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z717,Z4916,Z717,Z717⟩,⟨(R (R Z1839 u40 40) u44 44),Z5832,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2672 u20 20),Z6888,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3432,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3686,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,Z5156,Z1096,Z1096⟩,⟨(R u106 Z2116 106),(R (R Z6248 u83 83) u92 92),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2953 113),(R Z7104 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3863,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R (R Z5461 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2327,Z6510,Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z7424 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4757 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5723 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6738 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4950 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1901,(R Z5960 u68 68),Z1901,Z1901⟩,⟨(R u113 Z2744 113),(R Z6930 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z5015,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1944,(R Z6028 u68 68),Z1944,Z1944⟩,⟨Z2793,(R Z6976 u92 92),Z2793,Z2793⟩⟩,⟨⟨Z267,Z3747,Z267,Z267⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5339 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2180 106),(R (R Z6324 u40 40) u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3002,(R (R Z7152 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4007 u32 32) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1419 u20 20) u32 32),(R (R Z5541 u32 32) u96 96),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2368,Z6596,Z2368,Z2368⟩,⟨Z3200,Z7580,Z3200,Z3200⟩⟩,⟨⟨Z678,(R (R Z4850 u32 32) u96 96),Z678,Z678⟩,⟨(R u106 Z1756 106),(R (R Z5751 u32 32) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2544 49),(R Z6830 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R (R Z7717 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5056,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1973 u104 104),Z6080,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2834 127),Z6999,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3794,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1280,(R (R (R Z5372 u32 32) u86 86) u96 96),Z1280,Z1280⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6428,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3037 63),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4428 u32 32) u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1495,Z5616,Z1495,Z1495⟩,⟨(R u106 Z2386 106),(R (R Z6650 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3221,(R Z7630 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z705,Z4878,Z705,Z705⟩,⟨Z1810,Z5807,Z1810,Z1810⟩,⟨(R u113 Z2632 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R (R Z7748 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3658,Z146,Z146⟩,⟨Z1063,(R (R Z5139 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R u88 Z2889 88),Z7032,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3831,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,(R Z5413 u86 86),Z1307,Z1307⟩,⟨(R u108 Z2286 108),(R Z6472 u92 92),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3096 u44 44),(R (R (R Z7377 u40 40) u83 83) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4543 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1533,(R (R Z5709 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6718 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7663 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z4920,Z721,Z721⟩,⟨(R u108 Z1846 108),Z5864,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2706 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,(R (R Z7799 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1100 u24 24),Z5164,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2961,(R Z7114 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,Z5471,Z1362,Z1362⟩,⟨Z2339,Z6526,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z7434,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4764,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5728 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R (R Z7690 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4974,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,(R Z5980 u68 68),Z1913,Z1913⟩,⟨Z2756,Z6936,Z2756,Z2756⟩,⟨Z3506,Z7851,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z5021,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1955,Z6052,Z1955,Z1955⟩,⟨(R Z2802 u86 86),(R Z6981 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z275,Z3760,Z275,Z275⟩,⟨Z1242,(R Z5351 u86 86),Z1242,Z1242⟩,⟨Z2189,(R Z6338 u116 116),Z2189,Z2189⟩,⟨Z3006,(R (R Z7157 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4080 u32 32) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1465,Z5577,Z1465,Z1465⟩,⟨(R Z2374 u42 42),Z6622,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3208,Z7586,Z3208,Z3208⟩⟩,⟨⟨Z689,(R (R Z4855 u32 32) u96 96),Z689,Z689⟩,⟨Z1773,Z5760,Z1773,Z1773⟩,⟨(R u113 Z2572 113),(R Z6835 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,Z7728,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3635,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z940 u20 20),(R Z5083 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z7009 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u81 81),(R Z5380 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u108 Z2273 108),Z6444,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4516 u32 32) u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1500,(R (R Z5653 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2390,(R Z6662 u116 116),Z2390,Z2390⟩,⟨Z3225,(R Z7637 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z709,Z4899,Z709,Z709⟩,⟨Z1814,Z5812,Z1814,Z1814⟩,⟨Z2653,(R (R (R Z6867 u40 40) u68 68) u104 104),Z2653,Z2653⟩,⟨Z3397,(R (R Z7753 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3666,Z159,Z159⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5144 u32 32) u96 96),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2104 u42 42),(R (R Z6144 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2920 49),Z7036,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,Z3845,Z354,Z354⟩,⟨Z1321,(R (R Z5420 u32 32) u96 96),Z1321,Z1321⟩,⟨Z2295,(R Z6488 u92 92),Z2295,Z2295⟩,⟨Z3124,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z562,Z4617,Z562,Z562⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5714 u32 32) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6722 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z5868,Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6919 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,Z7813,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),Z5186,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2167 106),(R Z6280 u83 83),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2986 u42 42),(R (R Z7121 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,Z5486,Z1383,Z1383⟩,⟨Z2345,(R (R Z6542 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3175,(R (R Z7446 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4789 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5739 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z7695,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4986,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,(R Z5988 u68 68),Z1922,Z1922⟩,⟨Z2769,(R Z6959 u92 92),Z2769,Z2769⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R Z5004 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1931,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1931,Z1931⟩,⟨Z2776,Z6967,Z2776,Z2776⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨(R u88 Z1165 88),Z5192,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6308,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z2991 u42 42),Z7128,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,(R (R Z5533 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2352,Z6556,Z2352,Z2352⟩,⟨Z3191,(R (R Z7473 u40 40) u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),Z4813,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1734 u42 42),(R (R Z5744 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2534 113),(R (R Z6818 u68 68) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z7704,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3587,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z5047,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1960,Z6062,Z1960,Z1960⟩,⟨(R u63 Z2808 63),Z6990,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z288,Z3765,Z288,Z288⟩,⟨Z1264,(R (R (R Z5364 u32 32) u86 86) u96 96),Z1264,Z1264⟩,⟨(R u108 Z2217 108),(R Z6404 u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3013,(R (R Z7295 u83 83) u92 92),Z3013,Z3013⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4269 u32 32) u86 86) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1479,(R (R Z5602 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u106 Z2379 106),(R (R Z6639 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3213,(R (R Z7612 u40 40) u104 104),Z3213,Z3213⟩⟩,⟨⟨Z694,Z4864,Z694,Z694⟩,⟨Z1796,Z5783,Z1796,Z1796⟩,⟨Z2594,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2594,Z2594⟩,⟨Z3351,(R (R Z7734 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,(R (R Z5104 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2016,Z6112,Z2016,Z2016⟩,⟨Z2859,(R (R Z7018 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3820,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,(R Z5386 u86 86),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6456 u92 92),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3063 127),(R Z7352 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4523 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1509,(R (R Z5661 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2398,Z6700,Z2398,Z2398⟩,⟨(R u63 Z3232 63),(R Z7644 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,(R Z4905 u86 86),Z714,Z714⟩,⟨Z1822,Z5828,Z1822,Z1822⟩,⟨(R Z2669 u20 20),(R (R Z6881 u68 68) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3417,(R (R Z7769 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3682,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1084,Z5152,Z1084,Z1084⟩,⟨(R u106 Z2112 106),Z6162,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2946 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3859,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u82 Z1332 82),(R (R Z5455 u32 32) u96 96),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2319,(R (R Z6506 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u63 Z3139 63),(R Z7397 u83 83),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z582,Z4748,Z582,Z582⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5720 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u108 Z2493 108),(R Z6729 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),(R Z7683 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4947 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R Z5954 u68 68),Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R Z6926 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R (R Z5009 u32 32) u96 96),Z758,Z758⟩,⟨Z1941,(R Z6022 u68 68),Z1941,Z1941⟩,⟨Z2787,(R Z6972 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z261,Z3742,Z261,Z261⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5329 u32 32) u86 86) u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6320,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z2997 106),(R (R Z7138 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5538 u32 32) u96 96),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2362,Z6566,Z2362,Z2362⟩,⟨Z3197,(R Z7572 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4838 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1749 106),(R (R Z5748 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2541,(R (R Z6827 u68 68) u92 92),Z2541,Z2541⟩,⟨Z3317,(R (R Z7714 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5053,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1970,(R (R Z6075 u40 40) u104 104),Z1970,Z1970⟩,⟨(R u63 Z2824 63),(R (R Z6994 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3773,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1273,(R (R (R Z5369 u32 32) u86 86) u96 96),Z1273,Z1273⟩,⟨(R u108 Z2225 108),Z6412,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4377 u32 32) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1490,(R (R Z5606 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2383,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2383,Z2383⟩,⟨Z3217,(R (R Z7617 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨Z702,Z4872,Z702,Z702⟩,⟨Z1801,Z5787,Z1801,Z1801⟩,⟨(R u49 Z2607 49),(R Z6846 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,Z7744,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,(R (R Z5127 u32 32) u96 96),Z1046,Z1046⟩,⟨(R Z2027 u104 104),Z6126,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7024 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3828,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,(R Z5408 u86 86),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3086,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4539 u32 32) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1519,Z5670,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6713 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7650 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,Z4917,Z718,Z718⟩,⟨(R (R Z1840 u40 40) u44 44),Z5834,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2673 u20 20),(R Z6889 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3434,(R (R Z7780 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5160,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2119 106),(R Z6256 u83 83),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2955 113),Z7105,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3864,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1343,(R (R Z5462 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2329,Z6512,Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4758,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5724 u32 32) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6739 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z7687 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4951 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1905,(R (R Z5968 u68 68) u83 83),Z1905,Z1905⟩,⟨(R u113 Z2745 113),(R Z6931 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z5017,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1947 u40 40),Z6030,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2796,(R Z6978 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z269,Z3756,Z269,Z269⟩,⟨Z1235,(R Z5340 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2181 106),Z6326,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3003 106),(R (R Z7154 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4008 u32 32) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5543,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R Z2369 u42 42),(R (R Z6603 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3201,(R (R Z7581 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z679,(R (R Z4851 u32 32) u96 96),Z679,Z679⟩,⟨Z1761,(R (R Z5752 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2546 49),(R Z6831 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7719,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R (R Z5077 u32 32) u86 86) u96 96),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1974 u104 104),Z6088,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2837 127),Z7000,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨(R Z1282 u81 81),(R Z5373 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6436,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3045 127),(R (R Z7339 u83 83) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z502,(R (R Z4472 u32 32) u96 96),Z502,Z502⟩,⟨Z1496,Z5623,Z1496,Z1496⟩,⟨(R u106 Z2387 106),(R (R Z6651 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3222,(R Z7633 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z706,Z4879,Z706,Z706⟩,⟨Z1811,Z5809,Z1811,Z1811⟩,⟨(R u113 Z2634 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R (R Z7750 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z148,Z3661,Z148,Z148⟩,⟨Z1064,(R (R Z5140 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2095,Z6140,Z2095,Z2095⟩,⟨(R u88 Z2900 88),Z7033,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1314 u18 18),(R Z5414 u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 Z2287 108),(R Z6480 u92 92),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3100 108),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4544 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z5711 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6719 u68 68) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7665 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4937 u86 86),Z722,Z722⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5865,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R Z6898 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3703,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5183,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z6267 u40 40) u83 83) u104 104),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2965,(R (R Z7115 u92 92) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5473,Z1364,Z1364⟩,⟨Z2342,Z6528,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z7437 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4766,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5729 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z7691,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4979,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1918,(R (R Z5982 u68 68) u92 92),Z1918,Z1918⟩,⟨Z2757,(R (R Z6939 u40 40) u104 104),Z2757,Z2757⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z5025,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1956,(R Z6054 u92 92),Z1956,Z1956⟩,⟨(R Z2803 u86 86),Z6982,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z277,Z3761,Z277,Z277⟩,⟨Z1247,(R (R (R Z5352 u32 32) u86 86) u96 96),Z1247,Z1247⟩,⟨(R Z2211 u44 44),Z6342,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u106 Z3007 106),(R Z7160 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,⟨Z1468,(R (R Z5587 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u106 Z2375 106),Z6624,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3209,Z7588,Z3209,Z3209⟩⟩,⟨⟨Z690,(R (R Z4856 u32 32) u96 96),Z690,Z690⟩,⟨Z1774,Z5776,Z1774,Z1774⟩,⟨(R u113 Z2573 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3331,Z7729,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z5084 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1999 u40 40),Z6096,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2849 127),Z7012,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),(R Z5381 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2274 108),Z6448,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3056 127),(R Z7347 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z506,(R (R Z4517 u32 32) u96 96),Z506,Z506⟩,⟨Z1505,(R (R Z5654 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u106 Z2391 106),Z6666,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3226,(R Z7639 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z710,Z4900,Z710,Z710⟩,⟨Z1815,Z5813,Z1815,Z1815⟩,⟨Z2658,(R (R (R Z6868 u40 40) u68 68) u104 104),Z2658,Z2658⟩,⟨Z3399,(R Z7763 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3668,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5145 u32 32) u96 96),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2105 u42 42),Z6146,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2921 49),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3847,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u82 Z1322 82),(R (R Z5432 u32 32) u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2300,(R Z6490 u92 92),Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R (R Z7392 u83 83) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z565,Z4717,Z565,Z565⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5715 u32 32) u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z6724 u40 40) u68 68) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4942 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1892,Z5869,Z1892,Z1892⟩,⟨(R u113 Z2727 113),(R (R Z6920 u83 83) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R (R Z7819 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3718,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5187,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2169 106),(R Z6288 u83 83),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2987,Z7124,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5510 u32 32) u96 96),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2347,(R (R Z6543 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3177,(R (R Z7454 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R Z4795 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5740 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6808 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7696,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4991 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z5990 u68 68),Z1923,Z1923⟩,⟨Z2770,Z6960,Z2770,Z2770⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R Z5006 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1932,Z1932⟩,⟨Z2778,(R Z6968 u116 116),Z2778,Z2778⟩⟩,⟨⟨Z250,Z3733,Z250,Z250⟩,⟨Z1171,(R (R (R Z5316 u32 32) u86 86) u96 96),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6310,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2992,Z7129,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R (R Z5534 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2356,(R Z6558 u116 116),Z2356,Z2356⟩,⟨Z3194,Z7488,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4815 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1735,(R (R Z5745 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2535 113),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),(R (R Z7705 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z810 u96 96),Z5049,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1967,Z6064,Z1967,Z1967⟩,⟨(R u63 Z2811 63),Z6991,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z291,Z3767,Z291,Z291⟩,⟨Z1265,(R (R (R Z5365 u32 32) u86 86) u96 96),Z1265,Z1265⟩,⟨(R u108 Z2219 108),Z6406,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,(R Z7296 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z495 106),(R (R (R Z4271 u32 32) u86 86) u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1480,(R (R Z5603 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u106 Z2380 106),(R (R Z6640 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3214,(R (R Z7614 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z695,Z4865,Z695,Z695⟩,⟨Z1797,Z5784,Z1797,Z1797⟩,⟨(R u49 Z2595 49),(R Z6842 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,Z7737,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z5110,Z1038,Z1038⟩,⟨Z2022,Z6120,Z2022,Z2022⟩,⟨Z2860,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,(R Z5387 u86 86),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6464 u92 92),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3068,(R Z7353 u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4524 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R (R Z5662 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2401,(R Z6702 u116 116),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,(R (R Z4910 u32 32) u96 96),Z715,Z715⟩,⟨Z1828,Z5829,Z1828,Z1828⟩,⟨(R Z2670 u20 20),(R (R Z6882 u68 68) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3418,(R (R Z7776 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z194,Z3683,Z194,Z194⟩,⟨Z1085,Z5153,Z1085,Z1085⟩,⟨(R u106 Z2113 106),Z6164,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2947 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3860,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u82 Z1334 82),(R (R Z5456 u32 32) u96 96),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2321,(R (R Z6507 u40 40) u104 104),Z2321,Z2321⟩,⟨(R u63 Z3140 63),Z7412,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4749,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5721 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6730 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),(R Z7684 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4948 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1899,(R Z5956 u68 68),Z1899,Z1899⟩,⟨(R u113 Z2739 113),(R Z6928 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,(R (R Z7828 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3555,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z5010 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1942,(R Z6024 u68 68),Z1942,Z1942⟩,⟨Z2790,(R Z6973 u92 92),Z2790,Z2790⟩⟩,⟨⟨Z262,Z3745,Z262,Z262⟩,⟨(R u88 Z1218 88),(R Z5335 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6322 u40 40) u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2998,(R Z7142 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z471,(R (R Z3930 u32 32) u96 96),Z471,Z471⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z5539 u32 32) u96 96),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2363,Z6568,Z2363,Z2363⟩,⟨Z3198,(R (R Z7575 u92 92) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z669,Z4839,Z669,Z669⟩,⟨(R u106 Z1753 106),(R (R Z5749 u32 32) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2542 49),(R (R Z6828 u68 68) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5054,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R Z1971 u104 104),(R (R Z6076 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2826 63),Z6997,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z297 u86 86),Z3774,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1274,(R (R (R Z5370 u32 32) u86 86) u96 96),Z1274,Z1274⟩,⟨Z2235,Z6420,Z2235,Z2235⟩,⟨(R u63 Z3030 63),(R (R Z7332 u83 83) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z499,(R (R Z4379 u32 32) u96 96),Z499,Z499⟩,⟨Z1491,(R (R Z5607 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2384,(R (R Z6647 u40 40) u104 104),Z2384,Z2384⟩,⟨Z3218,(R Z7620 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z703,Z4874,Z703,Z703⟩,⟨Z1808,Z5788,Z1808,Z1808⟩,⟨(R u49 Z2609 49),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R Z7745 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,Z5129,Z1048,Z1048⟩,⟨(R Z2028 u104 104),Z6128,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7026,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R Z5411 u86 86),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3092 u44 44),(R (R Z7367 u83 83) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4540 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1520,Z5675,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6715 u68 68) u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,Z4918,Z719,Z719⟩,⟨(R (R Z1843 u40 40) u44 44),Z5855,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2700,Z6890,Z2700,Z2700⟩,⟨Z3437,(R (R Z7781 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3697,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5161,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2121,(R Z6260 u83 83),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7107 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1349,(R (R Z5463 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2330,Z6520,Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R (R Z7431 u92 92) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4759,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1659,(R (R Z5726 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2514 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z7688,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4955 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1906,(R Z5970 u68 68),Z1906,Z1906⟩,⟨Z2750,Z6933,Z2750,Z2750⟩,⟨Z3503,(R (R Z7832 u40 40) u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z5018,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1948 u40 40),Z6032,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2800,(R (R Z6979 u92 92) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z270,Z3758,Z270,Z270⟩,⟨Z1236,(R (R (R Z5341 u32 32) u86 86) u96 96),Z1236,Z1236⟩,⟨(R u106 Z2182 106),Z6328,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3004,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3004,Z3004⟩⟩,⟨⟨(R Z483 u42 42),Z4045,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1447,Z5547,Z1447,Z1447⟩,⟨(R Z2370 u42 42),(R (R Z6604 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3202,Z7582,Z3202,Z3202⟩⟩,⟨⟨Z682,(R (R Z4853 u32 32) u96 96),Z682,Z682⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨(R u49 Z2547 49),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7722,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R Z5078 u86 86),Z935,Z935⟩,⟨Z1975,(R Z6090 u116 116),Z1975,Z1975⟩,⟨(R u127 Z2840 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3797,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1283 u81 81),(R Z5378 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6438 u116 116),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3049 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4513 u32 32) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1497,Z5645,Z1497,Z1497⟩,⟨Z2388,(R (R Z6652 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3223,(R Z7635 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z707,Z4894,Z707,Z707⟩,⟨Z1812,Z5810,Z1812,Z1812⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z6865 u40 40) u68 68) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3393,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3663,Z152,Z152⟩,⟨Z1065,(R (R Z5142 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2096,(R (R Z6142 u40 40) u104 104),Z2096,Z2096⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7034 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z349,Z3842,Z349,Z349⟩,⟨(R u82 Z1319 82),(R Z5415 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u108 Z2288 108),(R (R Z6482 u92 92) u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3109 108),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4548 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1545,(R (R Z5712 u32 32) u96 96),Z1545,Z1545⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6720 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R Z4938 u86 86),Z723,Z723⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R u49 Z2713 49),Z6899,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3454,(R (R Z7801 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z5184,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2976,(R Z7116 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z5476,Z1366,Z1366⟩,⟨Z2343,Z6532,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z7441 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5730 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z6781 u68 68) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7693,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4980 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1919,(R (R Z5984 u68 68) u92 92),Z1919,Z1919⟩,⟨Z2767,(R Z6943 u116 116),Z2767,Z2767⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z5026,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1957,(R Z6056 u92 92),Z1957,Z1957⟩,⟨(R Z2804 u86 86),(R (R Z6985 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨Z1259,(R Z5353 u86 86),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z6344,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3008 106),(R Z7167 u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z488,(R (R Z4145 u32 32) u96 96),Z488,Z488⟩,⟨Z1470,(R (R Z5598 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2376,Z6628,Z2376,Z2376⟩,⟨Z3210,(R (R Z7590 u40 40) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z691,(R (R Z4857 u32 32) u96 96),Z691,Z691⟩,⟨Z1782,Z5779,Z1782,Z1782⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6837 u68 68),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3333,(R Z7730 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3639,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1023,(R (R Z5091 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z6100,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R Z7013 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3813,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1288,(R Z5382 u86 86),Z1288,Z1288⟩,⟨(R u108 Z2275 108),(R Z6450 u92 92),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3057 127),(R Z7349 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R (R Z4519 u32 32) u96 96),Z512,Z512⟩,⟨Z1506,(R (R Z5655 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u106 Z2392 106),Z6668,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3227,(R (R Z7640 u92 92) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z711,Z4901,Z711,Z711⟩,⟨Z1817,Z5814,Z1817,Z1817⟩,⟨Z2659,(R (R Z6871 u68 68) u116 116),Z2659,Z2659⟩,⟨Z3412,Z7764,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3672,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5146 u32 32) u96 96),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2107 u42 42),Z6148,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),(R (R Z7065 u83 83) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3848,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u82 Z1323 82),(R (R Z5443 u32 32) u96 96),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2303,(R Z6492 u92 92),Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R Z7394 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,Z4719,Z567,Z567⟩,⟨(R Z1551 u86 86),(R (R Z5716 u32 32) u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2477 u44 44),(R Z6725 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4943 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1893,Z5870,Z1893,Z1893⟩,⟨(R u113 Z2731 113),(R Z6921 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1155,Z5188,Z1155,Z1155⟩,⟨(R u106 Z2170 106),(R Z6292 u83 83),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2988 u42 42),(R Z7125 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5520,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2348,(R (R Z6544 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3182,(R (R Z7461 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),(R Z4797 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5741 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6809 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7697,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5000,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1924,(R Z5992 u68 68),Z1924,Z1924⟩,⟨Z2771,Z6961,Z2771,Z2771⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R (R Z5007 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,(R Z6008 u68 68),Z1933,Z1933⟩,⟨Z2781,Z6969,Z2781,Z2781⟩⟩,⟨⟨Z251,Z3735,Z251,Z251⟩,⟨(R Z1181 u83 83),(R Z5323 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6312,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z2994 106),(R (R Z7130 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1404,(R (R Z5536 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2357,Z6562,Z2357,Z2357⟩,⟨Z3195,(R Z7567 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4816,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),(R (R Z5746 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2537 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),Z7711,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3591,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5050,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1968,Z6072,Z1968,Z1968⟩,⟨(R u63 Z2814 63),Z6992,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3769,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1267,(R (R (R Z5367 u32 32) u86 86) u96 96),Z1267,Z1267⟩,⟨(R u108 Z2223 108),Z6408,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z496,(R (R (R Z4272 u32 32) u86 86) u96 96),Z496,Z496⟩,⟨Z1481,(R (R Z5604 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u106 Z2381 106),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3215,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z696,Z4866,Z696,Z696⟩,⟨Z1798,Z5785,Z1798,Z1798⟩,⟨(R u49 Z2597 49),(R Z6844 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,(R (R Z7741 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1039,Z5111,Z1039,Z1039⟩,⟨(R Z2024 u104 104),(R Z6122 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2880 u40 40),(R (R Z7020 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3826,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1295,(R Z5388 u86 86),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3071,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4532 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1517,Z5668,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6706 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7648 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,Z4912,Z716,Z716⟩,⟨Z1834,Z5831,Z1834,Z1834⟩,⟨(R Z2671 u20 20),(R Z6885 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3420,(R (R Z7778 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,Z5155,Z1086,Z1086⟩,⟨(R u106 Z2115 106),(R Z6244 u83 83),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2952 113),Z7103,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3861,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1337 u92 92),(R (R Z5460 u32 32) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2326,(R (R Z6508 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z7423 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4750,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5722 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4949 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1900,(R Z5958 u68 68),Z1900,Z1900⟩,⟨(R u113 Z2743 113),(R (R Z6929 u83 83) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3498,(R (R Z7829 u40 40) u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3559,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z5011 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1943,(R Z6026 u68 68),Z1943,Z1943⟩,⟨Z2791,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z263,Z3746,Z263,Z263⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5336 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2179 106),(R (R Z6323 u40 40) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3001 106),(R (R Z7145 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z480,(R (R Z4005 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1418 u20 20),(R (R Z5540 u32 32) u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2364,(R (R Z6575 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3199,(R Z7576 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z671,(R (R Z4849 u32 32) u96 96),Z671,Z671⟩,⟨(R u106 Z1755 106),(R (R Z5750 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2543 49),(R Z6829 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R (R Z7716 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z5055,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z1972 u104 104),Z6078,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2829,(R Z6998 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R Z298 u86 86),Z3793,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1277,(R (R (R Z5371 u32 32) u86 86) u96 96),Z1277,Z1277⟩,⟨Z2241,(R (R Z6423 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3036 63),(R (R Z7334 u83 83) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4380 u32 32) u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1494,Z5611,Z1494,Z1494⟩,⟨(R u106 Z2385 106),(R (R Z6648 u40 40) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3220,(R Z7627 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z704,Z4875,Z704,Z704⟩,⟨Z1809,Z5795,Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R Z6852 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z7746,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3656,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1049,(R (R Z5138 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2029,Z6130,Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7031 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,(R Z5412 u86 86),Z1304,Z1304⟩,⟨(R u108 Z2285 108),(R Z6470 u92 92),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3094 u44 44),(R (R (R Z7370 u40 40) u83 83) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4541 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1532,(R (R Z5708 u32 32) u96 96),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6716 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,Z4919,Z720,Z720⟩,⟨(R (R Z1844 u40 40) u44 44),Z5863,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2701 49),Z6891,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3439,(R Z7791 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5163,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2135,(R Z6264 u83 83),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,Z5465,Z1356,Z1356⟩,⟨Z2338,(R Z6522 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z7432 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4763,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5727 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7689,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4968 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R Z5978 u68 68),Z1912,Z1912⟩,⟨Z2753,(R Z6934 u92 92),Z2753,Z2753⟩,⟨Z3505,Z7842,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z5020,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1950 u40 40),(R Z6040 u83 83),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2801 u86 86),(R Z6980 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z272,Z3759,Z272,Z272⟩,⟨Z1239,(R Z5348 u86 86),Z1239,Z1239⟩,⟨(R u106 Z2187 106),Z6336,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3005 106),(R (R Z7156 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4057 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1452,Z5550,Z1452,Z1452⟩,⟨(R Z2373 u42 42),Z6608,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3203,Z7584,Z3203,Z3203⟩⟩,⟨⟨Z688,(R (R Z4854 u32 32) u96 96),Z688,Z688⟩,⟨Z1770,Z5758,Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R Z6833 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R Z7727 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z5079 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1976 u104 104),(R Z6092 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2846 127),(R Z7006 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1285 u81 81),(R Z5379 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6442,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3050 127),(R Z7343 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4515 u32 32) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1499,Z5652,Z1499,Z1499⟩,⟨Z2389,Z6660,Z2389,Z2389⟩,⟨Z3224,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z708,Z4897,Z708,Z708⟩,⟨Z1813,Z5811,Z1813,Z1813⟩,⟨Z2652,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z2652,Z2652⟩,⟨Z3395,(R (R Z7752 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z154,Z3665,Z154,Z154⟩,⟨Z1069,(R (R Z5143 u32 32) u96 96),Z1069,Z1069⟩,⟨Z2102,(R (R Z6143 u40 40) u104 104),Z2102,Z2102⟩,⟨Z2912,(R Z7035 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3843,Z353,Z353⟩,⟨Z1320,(R Z5417 u86 86),Z1320,Z1320⟩,⟨(R u108 Z2293 108),(R Z6486 u92 92),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z7381 u40 40) u83 83) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4552 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5713 u32 32) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2454,(R Z6721 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4939 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1873,Z5867,Z1873,Z1873⟩,⟨(R u49 Z2718 49),(R Z6917 u83 83),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3455,(R (R Z7802 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3706,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6272 u83 83),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2978,Z7118,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,Z5484,Z1367,Z1367⟩,⟨Z2344,Z6540,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7443,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4788 u32 32) u86 86) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5731 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6782 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7694 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4981,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,(R Z5986 u68 68),Z1920,Z1920⟩,⟨Z2768,Z6945,Z2768,Z2768⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z5028,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1958,Z6058,Z1958,Z1958⟩,⟨(R Z2805 u86 86),Z6986,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨Z1260,(R Z5359 u86 86),Z1260,Z1260⟩,⟨(R Z2214 u44 44),Z6348,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3009,Z7168,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4147 u32 32) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1471,(R (R Z5599 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2377,(R (R Z6631 u40 40) u104 104),Z2377,Z2377⟩,⟨Z3211,(R Z7594 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z692,(R (R Z4858 u32 32) u96 96),Z692,Z692⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6838 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3335,(R Z7731 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3641,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1025,Z5092,Z1025,Z1025⟩,⟨(R Z2002 u40 40),(R Z6108 u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z7014,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3814,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1289,(R Z5384 u86 86),Z1289,Z1289⟩,⟨(R u108 Z2276 108),(R Z6452 u92 92),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3061 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4520 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,(R (R Z5659 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u106 Z2393 106),Z6672,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3228,(R Z7641 u92 92),Z3228,Z3228⟩⟩,⟨⟨Z712,Z4902,Z712,Z712⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2664,(R (R Z6878 u68 68) u116 116),Z2664,Z2664⟩,⟨Z3413,(R Z7766 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3677,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5147 u32 32) u96 96),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2108 u42 42),Z6156,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),(R Z7070 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3854,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1324,Z5444,Z1324,Z1324⟩,⟨Z2304,Z6494,Z2304,Z2304⟩,⟨(R u63 Z3128 63),(R (R Z7395 u83 83) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,(R (R Z4740 u32 32) u96 96),Z576,Z576⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5717 u32 32) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2478 u40 40),(R Z6727 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R (R Z7675 u92 92) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4944 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1894,Z5871,Z1894,Z1894⟩,⟨(R u113 Z2732 113),(R Z6922 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,(R (R Z7821 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3721,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z5189,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2171 106),(R Z6302 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2989 u42 42),Z7126,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),(R (R Z5521 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2350,Z6546,Z2350,Z2350⟩,⟨Z3185,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z647 79),(R Z4798 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R (R Z5742 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R Z7698 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5002 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,(R Z5996 u68 68),Z1929,Z1929⟩,⟨Z2773,(R (R Z6964 u40 40) u104 104),Z2773,Z2773⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37233 ok37233)
