import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s20982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5829873772398985314328) (lf 90117) (lf 90117)) (node (lf 3825508361) (lf 138552693194836) (lf 3825508361) (lf 3825508361)) (node (lf 16175079633) (lf 9002902895471056437256) (lf 16175079633) (lf 16175079633)) (node (lf 135805122822326) (lf 1108015258624950320) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10268778631) (lf 864776895194464284) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864341) (lf 138004279705614) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764505) (lf 1098959680723746836) (lf 119311441764505) (lf 119311441764505)) (lf 3473693)) (node (node (lf 117108257235077) (lf 810742495758942252) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 936838892849070116) (lf 516147) (lf 516147)) (node (lf 843877) (lf 91262686642208) (lf 843877) (lf 843877)) (lf 3391829)) (node (node (lf 18143888187405) (lf 8265105214304626065460) (lf 18143888187405) (lf 18143888187405)) (node (lf 614467) (lf 1062958374113345606) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 7969885242734605287460) (lf 16980484325) (lf 16980484325)) (lf 1008913529518686238))) (node (node (node (lf 1597579) (lf 94568200896536) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 85221278351368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704470319301) (lf 9002749775282748817420) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566573) (lf 9002902928456405270596) (lf 8389566573) (lf 8389566573))) (node (node (lf 11611119757) (lf 8265105201110486532124) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424645268) (lf 127553751908372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 9076861015148939018260) (lf 1827027) (lf 1827027)) (lf 3326247)) (node (node (lf 87421443301523) (lf 810743595270570030) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 127554490163238) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 1107993268392067104) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 855771350710796430) (lf 123157516910646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 47834058006599) (lf 1062968269717995608) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407344877742) (lf 9076770951952484466724) (lf 131407344877742) (lf 131407344877742)) (lf 11677491246))) (node (node (node (lf 11074084997) (lf 954846689523990552) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1107970729612066824) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 1107963581577822222) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 9076770970644182138950) (lf 3260675) (lf 3260675))) (node (node (lf 11745353871) (lf 810734799177547806) (lf 11745353871) (lf 11745353871)) (node (lf 7010591510958326464662) (lf 138004279771158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843421) (lf 9076536757075279380502) (lf 1843421) (lf 1843421)) (lf 3506485)) (node (node (lf 18143619768341) (lf 1080959575597318190) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685058221) (lf 16846225456) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 1108019656671526944) (lf 15369543845) (lf 15369543845)) (lf 3539325)) (node (node (lf 10625756967207516225560) (lf 8855401031261475225664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120437257) (lf 7305577260705321746440) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507124990184) (lf 9002893904764476096550) (lf 132507124990184) (lf 132507124990184)) (lf 1008913531800387648))) (node (node (node (lf 2617434119) (lf 711654508266242076) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 698140415144149006) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603593) (lf 1107963581577953294) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 9076861052532334362712) (lf 3244303) (lf 3244303))) (node (node (lf 29139004497941) (lf 954849988058873886) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 118757658394656) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 1062977065475473430) (lf 15101321431) (lf 15101321431)) (lf 3260741)) (node (node (lf 119307280507017) (lf 864790089333997620) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 1130533261190987832) (lf 12819292335) (lf 12819292335)) (node (lf 131957033582820) (lf 1062939679261065252) (lf 131957033582820) (lf 131957033582820)) (lf 107212853329948)) (node (node (lf 3691372583) (lf 1135030259721961544) (lf 3691372583) (lf 3691372583)) (node (lf 61028331806791) (lf 1044926382142177288) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329169461) (lf 936856480001851440) (lf 68727329169461) (lf 68727329169461)) (lf 14228676692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7895909108658213191704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 138552827412566) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 9002947931467330224136) (lf 14295916691) (lf 14295916691)) (node (lf 974937) (lf 1044942878038065208) (lf 974937) (lf 974937))) (node (node (lf 9597722763) (lf 8265006121918684200988) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1107970730014720014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374647448) (lf 7305649324896429572116) (lf 119311374647448) (lf 119311374647448)) (lf 3408159)) (node (node (lf 7822230220957885309074) (lf 105564659515436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548467) (lf 1107975678689460260) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 1107976775717404704) (lf 1925349) (lf 1925349)) (lf 3359063)) (node (node (lf 846763051944411276) (lf 131953475846196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 1130537660177088582) (lf 1663171) (lf 1663171)) (node (lf 62129856700463) (lf 9002902910864219226148) (lf 62129856700463) (lf 62129856700463)) (lf 13087522846))) (node (node (node (lf 1089541) (lf 810731500642664472) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 882790748243132424) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 1098955282677366796) (lf 134704738771093) (lf 134704738771093)) (node (lf 1139548161054572732) (lf 9002947964452679057476) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 747682760361295894) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 936831191234117654) (lf 1728715) (lf 1728715)) (lf 3440941)) (node (node (lf 100615985504407) (lf 7084369475098456277038) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 1130534359494672422) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 1062958370958917664) (lf 7852564549) (lf 7852564549)) (lf 3285391)) (node (node (lf 8191210140077751713934) (lf 963875879145504832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126458200121538) (lf 130857454231662) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856946225) (lf 1108013062688784420) (lf 62129856946225) (lf 62129856946225)) (lf 1008905283517022260))) (node (node (node (lf 13221601413) (lf 10201137176) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 738675560435449868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441748119) (lf 7231862345302922264590) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 9076861042636729712710) (lf 3514795) (lf 3514795))) (node (node (lf 14026924169) (lf 9297969747952281223198) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651826838) (lf 1107970730551590934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 972859988790083606) (lf 16980353237) (lf 16980353237)) (lf 3424567)) (node (node (lf 18143619768329) (lf 1008901980485697582) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980091053) (lf 138004682096688) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 7305658340891777351716) (lf 6912794663) (lf 6912794663)) (lf 1080953530968047640)) (node (node (lf 1351843) (lf 138551351017536) (lf 1351843) (lf 1351843)) (node (lf 1925323) (lf 9076473698983914684424) (lf 1925323) (lf 1925323)) (node (lf 132506990739664) (lf 8707800042780114944038) (lf 132506990739664) (lf 132506990739664)) (lf 10939383880))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (node (lf 4362477613) (lf 747682759824424974) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348761) (lf 1044953870335934478) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 9076870070726705397868) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 963857187447881758) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532537) (lf 130852286480416) (lf 532537) (lf 532537)) (node (lf 6510288977) (lf 747687700647411744) (lf 6510288977) (lf 6510288977)) (lf 3211591)) (node (node (lf 119309428007061) (lf 105565196386356) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953509409) (lf 936856485035114564) (lf 35737953509409) (lf 35737953509409)) (node (lf 16108036324) (lf 7305739405685070168100) (lf 16108036324) (lf 16108036324)) (lf 1080953531236483100)) (node (node (lf 1035927981531652258) (lf 16912449608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100948774286038799349235726) (lf 127552476020744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135041812513980628) (lf 972886377069330480) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 6420178589958019465240) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 138554572243056) (lf 11745452171) (lf 11745452171)) (node (lf 48933972254741) (lf 1099005861554978824) (lf 48933972254741) (lf 48933972254741)) (node (lf 958521) (lf 1044943977549709368) (lf 958521) (lf 958521))) (node (node (lf 1206988890263601156) (lf 954848888547246108) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716973625493) (lf 85222083657748) (lf 101716973625493) (lf 101716973625493)) (node (lf 778323) (lf 1044926382947483668) (lf 778323) (lf 778323)) (lf 3178785)) (node (node (lf 30238650343447) (lf 116559775957036) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564851) (lf 882796796832153638) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 130849266073632) (lf 1925351) (lf 1925351)) (lf 3490135)) (node (node (lf 8117414155484147122316) (lf 100060793208886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868501719538221060) (lf 127557308735568) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503521126143398363182) (lf 8707800041680603316260) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 94568939323436))) (node (node (node (lf 1409392645) (lf 819738699897421848) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 936833943771676680) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406036) (lf 1044953870201716748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1024097) (lf 1099005865581510724) (lf 1024097) (lf 1024097))) (node (node (lf 9961448981879698046982) (lf 8264916051025648255006) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407855638) (lf 828747553654112278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 6789140491931134230550) (lf 1663131) (lf 1663131)) (lf 3506479)) (node (node (lf 100615985488007) (lf 9297978763947629002798) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 138001863180336) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 1107999865461932064) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 35736342749209) (lf 1008911876090347584) (lf 35736342749209) (lf 35736342749209)) (node (lf 1035945575395639430) (lf 135255500742774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194641) (lf 127554489286694) (lf 7584194641) (lf 7584194641)) (lf 12080144436))) (node (node (node (lf 7231862348606289805445) (lf 117657945423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 1130511268005314572) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 1044925283033186318) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 1062977069367787600) (lf 3211529) (lf 3211529))) (node (node (lf 13959807116) (lf 7896026205547059920926) (lf 13959807116) (lf 13959807116)) (node (lf 3825655861) (lf 137999849668640) (lf 3825655861) (lf 3825655861)) (node (lf 16980353181) (lf 9002893895968383074326) (lf 16980353181) (lf 16980353181)) (lf 3440955)) (node (node (lf 18143619751945) (lf 117659421818926) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592303) (lf 1130511270958104632) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 9002758795676143108132) (lf 15638257831) (lf 15638257831)) (lf 13087473688)) (node (node (lf 1351717) (lf 963886874261880904) (lf 1351717) (lf 1351717)) (node (lf 14027366541) (lf 738665108900970504) (lf 14027366541) (lf 14027366541)) (node (lf 16577880275) (lf 1071984265803972646) (lf 16577880275) (lf 16577880275)) (lf 131948912164899))) (node (node (node (lf 11208351879) (lf 9297942725255005323292) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 828747553117241358) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 9076870019049658892302) (lf 53332287332425) (lf 53332287332425)) (lf 3211543)) (node (node (lf 99516071190675) (lf 9298113863140357341214) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 90170355744804) (lf 101717107974297) (lf 101717107974297)) (node (lf 106389051217826615441096736) (lf 891802890870751264) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3342663)) (node (node (lf 972878684850667668) (lf 1080962874132201524) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 96716463925156082222497824) (lf 138004280148036) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1941613) (lf 9002839860469435924516) (lf 1941613) (lf 1941613)) (lf 13087506460)) (node (node (lf 3288653861) (lf 16107044942) (lf 3288653861) (lf 3288653861)) (node (lf 62128917192777) (lf 1044936277746974728) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135041811574325428) (lf 1071971067906097200) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 698140414741495816) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 738667307924226060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072827) (lf 1071984267011932216) (lf 2072827) (lf 2072827))) (node (node (lf 1155211) (lf 1134992876326420508) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759972) (lf 1130512368053829652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1044942875622146068) (lf 1810643) (lf 1810643)) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 123156845821996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466539) (lf 936839992360697894) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 127555697311776) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 86441664234464075638292494) (lf 12214403126) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 15369674949) (lf 1130534362313244752) (lf 15369674949) (lf 15369674949)) (node (lf 1080995317913796782) (lf 1044953871812329508) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 11544059948))) (node (node (node (lf 4630683653) (lf 864774696573861912) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 1130533257969762312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 738668406630514702) (lf 1761367) (lf 1761367)) (node (lf 925761) (lf 8707800060372300988486) (lf 925761) (lf 925761))) (node (node (lf 10671480971) (lf 783713201815928862) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669479) (lf 1130512368188047382) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 7969732112650693017622) (lf 8389369941) (lf 8389369941)) (lf 3375413)) (node (node (lf 7896026205551489900690) (lf 9298023799943902789678) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559221) (lf 138002668585008) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 134155988795424) (lf 15906676933) (lf 15906676933)) (lf 3219847)) (node (node (lf 53328528777241) (lf 8265096213702441074752) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852103) (lf 1130538762238869612) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107241) (lf 1044936279760240678) (lf 132507192107241) (lf 132507192107241)) (lf 105564055650368))) (node (node (node (lf 4764803079) (lf 6420178592157042720796) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 972862741059141644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076770979996205891734) (lf 7969741115451901263886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260685) (lf 9076861048134287851600) (lf 3260685) (lf 3260685))) (node (node (lf 1543675923) (lf 7896071241543333707806) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 107762541953056) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 7969930271034297679894) (lf 6510338079) (lf 6510338079)) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 819754093060210740) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 1130517868027969592) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 891802890870849572) (lf 16577781959) (lf 16577781959)) (lf 878297595318222876)) (node (node (lf 1026919682631049378) (lf 1008923970718318664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062963874826322060) (lf 7969732104954111623176) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389566579) (lf 891813885987192880) (lf 8389566579) (lf 8389566579)) (lf 1008922877850550356))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 936833944174329870) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 81367081943060) (lf 6510288969) (lf 6510288969)) (lf 3424537)) (node (node (lf 86321931657349) (lf 131951999451166) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845495992472) (lf 828752499644497956) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709958095064) (lf 1062939679260966944) (lf 123709958095064) (lf 123709958095064)) (lf 3211601)) (node (node (lf 1302683) (lf 1135006070466002996) (lf 1302683) (lf 1302683)) (node (lf 12953551032) (lf 972886381565771846) (lf 12953551032) (lf 12953551032)) (node (lf 16175177957) (lf 1044942876695887908) (lf 16175177957) (lf 16175177957)) (lf 89620801503262)) (node (node (lf 3288653833) (lf 9298167936022699835476) (lf 3288653833) (lf 3288653833)) (node (lf 1513271053890756680) (lf 9002893888271801679880) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 135805928259798) (lf 129757942218800) (lf 135805928259798) (lf 135805928259798)) (lf 16107724912))))) (node (node (node (node (node (lf 155653) (lf 6420169582758764707864) (lf 155653) (lf 155653)) (node (lf 3825606665) (lf 9298167937122211463254) (lf 3825606665) (lf 3825606665)) (node (lf 5839167571) (lf 9076689871766028861448) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 1108016358136594480) (lf 974965) (lf 974965))) (node (node (lf 10268778629) (lf 864776895597117468) (lf 10268778629) (lf 10268778629)) (node (lf 64324987297813) (lf 1062934733740933134) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 1107966880112705556) (lf 123709622509721) (lf 123709622509721)) (lf 3490077)) (node (node (lf 117110136316053) (lf 7822230229749414133804) (lf 117110136316053) (lf 117110136316053)) (node (lf 417835) (lf 127554355945508) (lf 417835) (lf 417835)) (node (lf 942187) (lf 828753594659684384) (lf 942187) (lf 942187)) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 117659824472116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1130533262130511942) (lf 680003) (lf 680003)) (node (lf 139104127590573) (lf 1044943976207532068) (lf 139104127590573) (lf 139104127590573)) (lf 1134996726899245086))) (node (node (node (lf 1335443) (lf 783709902878392344) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 137997836484616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510599237829) (lf 1044926382410612748) (lf 121510599237829) (lf 121510599237829)) (node (lf 114852565098911132447113276) (lf 9076689904751377694788) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286285) (lf 8855401011470265925660) (lf 1286285) (lf 1286285)) (node (lf 1499191) (lf 138004279754772) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 738672804677025814) (lf 1827019) (lf 1827019)) (lf 3424553)) (node (node (lf 100615582834835) (lf 8855247898978539700270) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056347) (lf 138004279902246) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 936857579513495584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309933)) (node (node (lf 999886538786652302) (lf 131953610063926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217785703672605851654) (lf 1130533263338471512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 1062977066414997540) (lf 1974385) (lf 1974385)) (lf 98966985883700))) (node (node (node (lf 13221568645) (lf 963853888912949272) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 1130538755527983112) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151174) (lf 6125057700878335901710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 1062977068696698950) (lf 3293443) (lf 3293443))) (node (node (lf 783713206178758790) (lf 810734799580200990) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 1062934734277804054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 747680004737122326) (lf 16980386013) (lf 16980386013)) (lf 3522869)) (node (node (lf 13745439023113) (lf 1135002771931070510) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 129752774836272) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 747687701318516772) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 6051207670890045292552) (lf 48933166948361) (lf 48933166948361)) (node (lf 1085498367919587536) (lf 9076680881059448520742) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 12886237248))) (node (node (node (lf 4764917767) (lf 7895918118056491204636) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688749) (lf 1130485979371716622) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973401685) (lf 1044942875219492878) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 1071986469256413292) (lf 3260687) (lf 3260687))) (node (node (lf 46731190542357) (lf 963857187447832606) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 15570526240) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 1108013061749260310) (lf 15101321375) (lf 15101321375)) (lf 3293509)) (node (node (lf 119309428007063) (lf 7822284277342989189172) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292319) (lf 1071957876786708536) (lf 12819292319) (lf 12819292319)) (node (lf 131957033582820) (lf 1071946878650023972) (lf 131957033582820) (lf 131957033582820)) (lf 954870333855924252)) (node (node (lf 88859811120685952352403462) (lf 15033172040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523106831) (lf 9002758780282980319240) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576213) (lf 127556502716464) (lf 139104664576213) (lf 139104664576213)) (lf 1008923977362178134)))) (node (node (node (node (lf 1106053) (lf 8855139800492854706200) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 9298240000213807661152) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 9076734907762302648328) (lf 14430134419) (lf 14430134419)) (node (lf 974905) (lf 9002893914660080746552) (lf 974905) (lf 974905))) (node (node (lf 7453250302387237781643) (lf 8855301932278463594524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 1130538755930636302) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687640) (lf 7674584206371291693076) (lf 123159866687640) (lf 123159866687640)) (lf 3440927)) (node (node (lf 7822230220957885309060) (lf 963864884029227052) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548459) (lf 91269867372582) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 107756703318048) (lf 1990885) (lf 1990885)) (lf 3408215)) (node (node (lf 990878240020267148) (lf 138550545711156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 1107994370387132486) (lf 1728707) (lf 1728707)) (node (lf 61030076637231) (lf 9076689887159191650340) (lf 61030076637231) (lf 61030076637231)) (lf 783720904101576748))) (node (node (node (lf 872488965) (lf 7822230218754297856024) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 1130511267736879112) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470204565) (lf 1044942875085275148) (lf 134704470204565) (lf 134704470204565)) (node (lf 1139548160517701820) (lf 9076734940747651481668) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 25840603750411) (lf 131951865233436) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 1130494776001740822) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1107967979624333334) (lf 2056403) (lf 2056403)) (lf 3457325)) (node (node (lf 118208171548823) (lf 819750794525327406) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 1130538757541249062) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 1098987168514752544) (lf 7852564517) (lf 7852564517)) (lf 3309935)) (node (node (lf 18144022470681) (lf 1008911876090298432) (lf 18144022470681) (lf 18144022470681)) (node (lf 117661100425350) (lf 138004683096174) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584211025) (lf 9076861023945032040484) (lf 7584211025) (lf 7584211025)) (lf 1080962877555081268))) (node (node (node (lf 11074183301) (lf 10201186328) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 747682759690207244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 7305649321597894688782) (lf 122610110881943) (lf 122610110881943)) (node (lf 3547567) (lf 9076870049835984470086) (lf 3547567) (lf 3547567))) (node (node (lf 14026907785) (lf 98966650126366) (lf 14026907785) (lf 14026907785)) (node (lf 9076653868811560468630) (lf 90170355646496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1098960780235505686) (lf 14832803997) (lf 14832803997)) (lf 3506487)) (node (node (lf 31338296188951) (lf 1080959575597367342) (lf 31338296188951) (lf 31338296188951)) (node (lf 16980091037) (lf 134150821412912) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 7674593222366639472676) (lf 16040927463) (lf 16040927463)) (lf 1134996726496591896)) (node (node (lf 1368227) (lf 117653516173384) (lf 1368227) (lf 1368227)) (node (lf 1663115) (lf 738665108095631368) (lf 1663115) (lf 1663115)) (node (lf 7986913395) (lf 1044953871946547238) (lf 7986913395) (lf 7986913395)) (lf 589891))) (node (node (node (lf 11208302727) (lf 94568469331996) (lf 11208302727) (lf 11208302727)) (node (lf 7583703085) (lf 1130494775464869902) (lf 7583703085) (lf 7583703085)) (node (lf 5973401673) (lf 1062977064938602510) (lf 5973401673) (lf 5973401673)) (lf 3195157)) (node (node (lf 83418980840616371656237074) (lf 1008893184392675358) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543129) (lf 138004682096672) (lf 4362543129) (lf 4362543129)) (node (lf 53332287299617) (lf 90163174998048) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 119309428007049) (lf 98961281581108) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543153) (lf 1130517868833275972) (lf 4362543153) (lf 4362543153)) (node (lf 7449976939) (lf 7674674287159932289060) (lf 7449976939) (lf 7449976939)) (lf 1080971123422527516)) (node (node (lf 1035923583015338118) (lf 14227767374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 1098953083654111240) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980596) (lf 127556636950576) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1135030262339436640)))) (node (node (node (node (lf 1597573) (lf 711652308840333336) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1130480481410842632) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 1108013060809736200) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852466233) (lf 1044949475107930168) (lf 7852466233) (lf 7852466233))) (node (node (lf 1206988891270258692) (lf 963856087936204828) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 134702591025317) (lf 882790749048438804) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007699) (lf 891794094777827348) (lf 1007699) (lf 1007699)) (lf 3277089)) (node (node (lf 47830836387863) (lf 8265105209906579554348) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564843) (lf 1130511269750145062) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 135247849455648) (lf 1990887) (lf 1990887)) (lf 3359067)) (node (node (lf 1302559) (lf 954863182198407222) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 138004280246352) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507192090799) (lf 8781587017975575740452) (lf 132507192090799) (lf 132507192090799)) (lf 963864889196724268))) (node (node (node (lf 2483134469) (lf 8264961083723387158552) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 127553751810056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9002984002601856041108) (lf 9076861010750892507148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024065) (lf 1108013064836268100) (lf 1024065) (lf 1024065))) (node (node (lf 9961593097067773902854) (lf 9297933719155262193694) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135802102669491) (lf 1130504671606538262) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 7231862349700968775702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309873)) (node (node (lf 118209782210711) (lf 100067235512366) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 108862053597232) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 127557845057568) (lf 15638241477) (lf 15638241477)) (lf 3342711)) (node (node (lf 53328528793625) (lf 1080969471202017344) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120453701) (lf 138005219967094) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194609) (lf 1098969576328527910) (lf 7584194609) (lf 7584194609)) (lf 12215148598))) (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 891797947766325260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571270) (lf 8781388847497343172622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 1071984268622544976) (lf 3326217) (lf 3326217))) (node (node (lf 13959807112) (lf 100066161770526) (lf 13959807112) (lf 13959807112)) (node (lf 31339772813337) (lf 10402267168) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 9076680872263355498518) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 48930482233365) (lf 123156980039726) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362592287) (lf 891813891691561016) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 9076545771971115532324) (lf 16577847527) (lf 16577847527)) (lf 878288799225069596)) (node (node (lf 3557138469) (lf 1080980466318344264) (lf 3557138469) (lf 3557138469)) (node (lf 15906414733) (lf 7231862342004387381256) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 1099005863568244774) (lf 16577880243) (lf 16577880243)) (lf 1335374))) (node (node (node (lf 13355835527) (lf 95667980976156) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 882790748645785614) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288981) (lf 6051207677487115059220) (lf 6510288981) (lf 6510288981)) (lf 3277079)) (node (node (lf 117108257235091) (lf 8265105202209998159902) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719513) (lf 90168208261156) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025179345) (lf 936838887815544864) (lf 123710025179345) (lf 123710025179345)) (lf 3457353)) (node (node (lf 237595) (lf 1135006070465953844) (lf 237595) (lf 237595)) (node (lf 106115624304824) (lf 1062957274601717828) (lf 106115624304824) (lf 106115624304824)) (node (lf 68727060930605) (lf 7305793448880598712356) (lf 68727060930605) (lf 68727060930605)) (lf 774708756708950046)) (node (node (lf 3825524773) (lf 16912449614) (lf 3825524773) (lf 3825524773)) (node (lf 1513271052884099144) (lf 7305793433487435923464) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2023543) (lf 127557845057584) (lf 2023543) (lf 2023543)) (lf 1135039058432458864)))) (node (node (node (node (lf 1597575) (lf 774702703623634968) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 738675560167014408) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974708232082422267924) (lf 7305649320498383061004) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056435) (lf 9076861034940148318264) (lf 2056435) (lf 2056435))) (node (node (lf 10537246853) (lf 10469572636) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424759956) (lf 936833944576983060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1044943975133790228) (lf 1810635) (lf 1810635)) (lf 3227943)) (node (node (lf 84023517438318590189256710) (lf 131952938975276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466523) (lf 1130517866820010022) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 1107986671322202144) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 86441664369572614550798358) (lf 12214452278) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295801989) (lf 1098992668690514000) (lf 14295801989) (lf 14295801989)) (node (lf 1080995317913796782) (lf 8707836070477622345764) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 95668451000366))) (node (node (node (lf 4630814725) (lf 8265006119719660945432) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 1071941932593037320) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254343) (lf 747675606019473422) (lf 65426915254343) (lf 65426915254343)) (node (lf 794689) (lf 9002947965552190685254) (lf 794689) (lf 794689))) (node (node (lf 11745222795) (lf 9297942726354516951070) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 1130517865746268182) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 1044925283570057238) (lf 6241820701) (lf 6241820701)) (lf 3391797)) (node (node (lf 7896026205551489900678) (lf 105564793733166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559213) (lf 118757658394672) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 135255500439584) (lf 15906676901) (lf 15906676901)) (lf 3375485)) (node (node (lf 53330676293661) (lf 8855392024062220468288) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 1108016360619688046) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192107217) (lf 8781478932684030279718) (lf 132507192107217) (lf 132507192107217)) (lf 107215269249088))) (node (node (node (lf 1543626759) (lf 6641539521041959993372) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 127553751842828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 9002758783581515202574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293453) (lf 9076897076931306881104) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 8855301933377975222302) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 138001863180320) (lf 3825655833) (lf 3825655833)) (node (lf 6376054863) (lf 1044949472826228758) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 819754093462863924) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953575607) (lf 1130522266074546232) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 936838887815643172) (lf 16577781927) (lf 16577781927)) (lf 810737553593761820)) (node (node (lf 1026915284114751620) (lf 1080981565829988424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472298791052) (lf 9002749773083725561864) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 8389566549) (lf 127555697311792) (lf 8389566549) (lf 8389566549)) (lf 1135023665269669972))) (node (node (node (lf 1122313) (lf 7084369465202851627036) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 1130517865209397262) (lf 16308953267) (lf 16308953267)) (node (lf 53332287234073) (lf 828743699054985236) (lf 53332287234073) (lf 53332287234073)) (lf 3375389)) (node (node (lf 99516339658901) (lf 138549069316126) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717040857240) (lf 882795697320525860) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709958095056) (lf 1071946878649925664) (lf 123709958095056) (lf 123709958095056)) (lf 3244369)) (node (node (lf 1269907) (lf 12080234548) (lf 1269907) (lf 1269907)) (node (lf 1597507) (lf 1130522267014070342) (lf 1597507) (lf 1597507)) (node (lf 16980517101) (lf 8707745998485074772004) (lf 16980517101) (lf 16980517101)) (lf 107212987547678)) (node (node (lf 3825524745) (lf 123159530176596) (lf 3825524745) (lf 3825524745)) (node (lf 16175079633) (lf 9076680864566774104072) (lf 16175079633) (lf 16175079633)) (node (lf 135805928259766) (lf 130857453862960) (lf 135805928259766) (lf 135805928259766)) (lf 16912769148))))) (node (node (node (node (node (lf 90119) (lf 702645109585575960) (lf 90119) (lf 90119)) (node (lf 1333096278577676296) (lf 123159664394326) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 7718215763) (lf 1044949471886704648) (lf 7718215763) (lf 7718215763)) (node (lf 7986913369) (lf 7305793459875714990136) (lf 7986913369) (lf 7986913369))) (node (node (lf 83572078723204) (lf 7822284264148849655836) (lf 83572078723204) (lf 83572078723204)) (node (lf 93089501971846011145191444) (lf 1071941932995690510) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622493337) (lf 6125057704176870785044) (lf 123709622493337) (lf 123709622493337)) (lf 3522845)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 1062939682415673380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 127554489204768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490133)) (node (node (lf 85837127663781805736280076) (lf 9298167918430513791028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 1071965573368102982) (lf 1614019) (lf 1614019)) (node (lf 16980484269) (lf 8707755005684329529380) (lf 16980484269) (lf 16980484269)) (lf 10940039198))) (node (node (node (lf 1597587) (lf 783709903281045528) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 828747552714588168) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134704738771141) (lf 891789696731316236) (lf 134704738771141) (lf 134704738771141)) (node (lf 1139548161054703836) (lf 1044949475913236548) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1417357) (lf 117658213859356) (lf 1417357) (lf 1417357)) (node (lf 31339772698647) (lf 1062934734143586324) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 747680004065984534) (lf 2056415) (lf 2056415)) (lf 3375405)) (node (node (lf 118207768879251) (lf 9297969756748374245422) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 1062940781927301158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 972886377069330464) (lf 1876069) (lf 1876069)) (lf 3162479)) (node (node (lf 999903581552459926) (lf 138550679928886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 129757942603884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211053) (lf 1071984265669754916) (lf 7584211053) (lf 7584211053)) (lf 954862087988478004))) (node (node (node (lf 10000375941) (lf 1080947480969412632) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 698136016963354636) (lf 61026184060943) (lf 61026184060943)) (node (lf 103366625961301253300994070) (lf 738668407435853838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3449251) (lf 1099005865715728454) (lf 3449251) (lf 3449251))) (node (node (lf 9597722761) (lf 7822230222052832739358) (lf 9597722761) (lf 9597722761)) (node (lf 9076653869361651925142) (lf 1071941933532561430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 828744798566744086) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 31337759301653) (lf 11677532206) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091061) (lf 130852286480432) (lf 16980091061) (lf 16980091061)) (node (lf 7449927751) (lf 6789149506826970382372) (lf 7449927751) (lf 7449927751)) (lf 107212852977692)) (node (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (node (lf 12101460469257547055112) (lf 7305586267904576503816) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132507124990160) (lf 1044943976341749798) (lf 132507124990160) (lf 132507124990160)) (lf 12885450816))) (node (node (node (lf 4765048839) (lf 8855148809891132719132) (lf 4765048839) (lf 4765048839)) (node (lf 4362477615) (lf 137998239006734) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348809) (lf 1044943974731137038) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 1108015266275442796) (lf 3293455) (lf 3293455))) (node (node (lf 46732801155093) (lf 1134993975838048286) (lf 46732801155093) (lf 46732801155093)) (node (lf 466997) (lf 16846225440) (lf 466997) (lf 466997)) (node (lf 14967038111) (lf 9076861016248450646038) (lf 14967038111) (lf 14967038111)) (lf 3342661)) (node (node (lf 101715094446217) (lf 8265006135112823734324) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 891820488761327684) (lf 12819226783) (lf 12819226783)) (node (lf 15638249700) (lf 1098968476816900132) (lf 15638249700) (lf 15638249700)) (lf 963877533110681628)) (node (node (lf 100617059360903) (lf 1135039055815114824) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806735) (lf 882780298319101960) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461525) (lf 1098986069003108400) (lf 139104664461525) (lf 139104664461525)) (lf 14362632278)))) (node (node (node (node (lf 1138821) (lf 85772107743256) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 131956428636256) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 1044953869933281288) (lf 1744981) (lf 1744981)) (node (lf 7986683961) (lf 9076680890955053170744) (lf 7986683961) (lf 7986683961))) (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 85222083526676) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866671256) (lf 1044925283435839508) (lf 123159866671256) (lf 123159866671256)) (lf 3473695)) (node (node (lf 1237015) (lf 1080958476085690412) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 137999849750566) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 108856349163552) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 990895282651873428) (lf 8265006136212335362102) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 1130538759688732742) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 7969930278730879074340) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 878297596391964716))) (node (node (node (lf 1409359877) (lf 8264952076524132401176) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884133) (lf 891797947497889800) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406084) (lf 1044943974596919308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9335178535360133824700) (lf 1044953873959813188) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 25840603750407) (lf 138548935098396) (lf 25840603750407) (lf 25840603750407)) (node (lf 93694038668630720082395158) (lf 85222217875478) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 6125057705276382412822) (lf 1728667) (lf 1728667)) (lf 3408175)) (node (node (lf 100615582834823) (lf 819750794927980590) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 101165472088112) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 1107994367903711264) (lf 6778560549) (lf 6778560549)) (lf 3342703)) (node (node (lf 35736342749213) (lf 1135012667535720512) (lf 35736342749213) (lf 35736342749213)) (node (lf 126457193447558) (lf 134155989114996) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584210993) (lf 828753594659766310) (lf 7584210993) (lf 7584210993)) (lf 1135006073083625524))) (node (node (node (lf 13221666949) (lf 7896161310237346398232) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 85221546786828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 7674584203072756809742) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 9076897071433748742214) (lf 3383707) (lf 3383707))) (node (node (lf 9530605704) (lf 819741998432305182) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 91269867290656) (lf 1515577) (lf 1515577)) (node (lf 2072797) (lf 1107967979624464406) (lf 2072797) (lf 2072797)) (lf 3359035)) (node (node (lf 48930482233367) (lf 1135002771931119662) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 135250333057072) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 7969741127546529169444) (lf 16577798375) (lf 16577798375)) (lf 10939990040)) (node (node (lf 1400995) (lf 123151745400904) (lf 1400995) (lf 1400995)) (node (lf 14027415749) (lf 891787497707929608) (lf 14027415749) (lf 14027415749)) (node (lf 16577896691) (lf 9002983976757023670310) (lf 16577896691) (lf 16577896691)) (lf 1597512))) (node (node (node (lf 13355786375) (lf 783712101901647900) (lf 13355786375) (lf 13355786375)) (node (lf 7583834161) (lf 85221681004558) (lf 7583834161) (lf 7583834161)) (node (lf 48934106505241) (lf 1071984264193359886) (lf 48934106505241) (lf 48934106505241)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 1134993975838097438) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466969) (lf 135250333057056) (lf 466969) (lf 466969)) (node (lf 6510288929) (lf 828752495148040224) (lf 6510288929) (lf 6510288929)) (lf 3260743)) (node (node (lf 828746454143238280) (lf 954862082686779444) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543137) (lf 1130522266879852612) (lf 4362543137) (lf 4362543137)) (node (lf 16040960235) (lf 7969822192339821985828) (lf 16040960235) (lf 16040960235)) (lf 1134996726765027356)) (node (node (lf 1035927981061849222) (lf 14362001486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412361) (lf 7231952413996934955016) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513849524) (lf 1062958370958917680) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 15033720928)))) (node (node (node (node (lf 1138823) (lf 711652309242986520) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 698136016694919176) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 9076861008551869251592) (lf 64327135043605) (lf 64327135043605)) (node (lf 729145) (lf 1044953873154506808) (lf 729145) (lf 729145))) (node (node (lf 10537246859) (lf 1008892084880998428) (lf 10537246859) (lf 10537246859)) (node (lf 134702322458773) (lf 1130511268542185492) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 127553281327124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309861)) (node (node (lf 47832447000599) (lf 9298122878036193493036) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564827) (lf 891803996086911014) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 882806686598234144) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 18144022421519) (lf 963870381587365942) (lf 18144022421519) (lf 18144022421519)) (node (lf 97926681115941660810297348) (lf 1062963871671484496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192058031) (lf 9002947946860493013028) (lf 132507192058031) (lf 132507192058031)) (lf 1008900885470511148))) (node (node (node (lf 4630618117) (lf 100065759117336) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 138004279656456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 6051198666989325418510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389533761) (lf 7969930297422576746566) (lf 8389533761) (lf 8389533761))) (node (node (lf 9961593105863866925062) (lf 94568603549726) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505339063) (lf 1130511268676403222) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321749) (lf 7305649325995941199894) (lf 6510321749) (lf 6510321749)) (lf 3309875)) (node (node (lf 6715326495144419672198) (lf 8265006131814288850990) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 138001997414448) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 1108004263508508704) (lf 15638241445) (lf 15638241445)) (lf 3449251)) (node (node (lf 53330676293663) (lf 12885540928) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166964805) (lf 1099008061853302892) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722499121) (lf 1107976775717486630) (lf 62129722499121) (lf 62129722499121)) (lf 12214362166))) (node (node (node (lf 1006706695) (lf 131951596797976) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 1130512367516958732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191327264458147414166) (lf 9002749776382260445198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 1099005866386817104) (lf 3178765) (lf 3178765))) (node (node (lf 13959790728) (lf 864777994706092062) (lf 13959790728) (lf 13959790728)) (node (lf 3825655861) (lf 16844718112) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 1044943975268007958) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 31337759285257) (lf 131953073193006) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 1130512370469748792) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 828752495148138532) (lf 16040911047) (lf 16040911047)) (lf 774708756574732316)) (node (node (lf 88255274414894044026257412) (lf 1135023662652096584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1062970472298791108) (lf 7305649318299359805448) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9224480056519836713138) (lf 9076861025044543668262) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 639043))) (node (node (node (lf 11208417415) (lf 7084360458003596869660) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 891797947900542990) (lf 12282405043) (lf 12282405043)) (node (lf 5973385289) (lf 9002686729286012026900) (lf 5973385289) (lf 5973385289)) (lf 3375385)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288703129) (lf 137999715532836) (lf 106115288703129) (lf 106115288703129)) (node (lf 1013431976714764496) (lf 972867685371379744) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457359)) (node (node (lf 253979) (lf 12080185396) (lf 253979) (lf 253979)) (node (lf 12953567420) (lf 1130533261996294212) (lf 12953567420) (lf 12953567420)) (node (lf 13429734148749317144620) (lf 7674728330355460833316) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 878307491057238046)) (node (node (lf 2617548809) (lf 8265105231896812109908) (lf 2617548809) (lf 2617548809)) (node (lf 1513271053890756686) (lf 1044942874816839688) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986667575) (lf 1098997064119550000) (lf 7986667575) (lf 7986667575)) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 7895981166252251250712) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 747682759421771784) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400518164) (lf 7674584201973245181964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056427) (lf 1044943978355015748) (lf 2056427) (lf 2056427))) (node (node (lf 11610988677) (lf 1134992876326469660) (lf 11610988677) (lf 11610988677)) (node (lf 9002839869819446395028) (lf 936830094608564244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1044953870738587668) (lf 2056413) (lf 2056413)) (lf 3260711)) (node (node (lf 84023517546404981246148614) (lf 138550008840236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 972868789379727398) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 891820483057057824) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 86441664369572614550798350) (lf 8265105215404137693238) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1026937276495052932) (lf 127557845606488) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957436268718) (lf 8781623046772594769956) (lf 131957436268718) (lf 131957436268718)) (lf 954870335063883822))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1130534357481406472) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 78068547059726) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 9076734941847163109446) (lf 3162371) (lf 3162371))) (node (node (lf 10671480967) (lf 95668115193886) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418983) (lf 972862741730230294) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 8781388851895389683734) (lf 8389369885) (lf 8389369885)) (lf 3424565)) (node (node (lf 7896026205551422750854) (lf 95662746697774) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559197) (lf 138003205521456) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 1108015258624950304) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 10625612834976808796184) (lf 9298113881832055013440) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 48933166964745) (lf 8707502788712033533960) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192074449) (lf 1044942876830105638) (lf 132507192074449) (lf 132507192074449)) (lf 954870336271843392))) (node (node (node (lf 2617368583) (lf 7084261378811794538524) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 138004279689228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 9076545759876487626766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 1099005866923688024) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 138001997414432) (lf 466999) (lf 466999)) (node (lf 6376054815) (lf 9076734915458884042774) (lf 6376054815) (lf 6376054815)) (lf 3178821)) (node (node (lf 84122774184073) (lf 8264961099116549947444) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 127555698122808) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 972867685371478052) (lf 15503777959) (lf 15503777959)) (lf 878300893853155356)) (node (node (lf 1026919682161262724) (lf 1135024762163740744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062970471896088716) (lf 7231871349203642138632) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389566517) (lf 1107986671322202160) (lf 8389566517) (lf 8389566517)) (lf 1135023667417153620))) (node (node (node (lf 4899151881) (lf 819740898920677404) (lf 4899151881) (lf 4899151881)) (node (lf 1482805) (lf 972862741193359374) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 882786895388737556) (lf 6510288921) (lf 6510288921)) (lf 3391773)) (node (node (lf 117108525703317) (lf 6641611587432091074604) (lf 117108525703317) (lf 117108525703317)) (node (lf 105565532897432) (lf 891802896575283236) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709958062288) (lf 1098968476816801824) (lf 123709958062288) (lf 123709958062288)) (lf 3342673)) (node (node (lf 1269899) (lf 8265096207105371308084) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 127556637646918) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 9002893903664964468772) (lf 139104396091565) (lf 139104396091565)) (lf 963877533244899358)) (node (node (lf 3825606693) (lf 9298239993616737894484) (lf 3825606693) (lf 3825606693)) (node (lf 1843409) (lf 1044943974328483848) (lf 1843409) (lf 1843409)) (node (lf 135805928128694) (lf 134155988795440) (lf 135805928128694) (lf 135805928128694)) (lf 16912449603))))) (node (node (node (node (node (lf 155659) (lf 702645109988229144) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 131955757547606) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 8707800026287440527368) (lf 14430150867) (lf 14430150867)) (node (lf 7986913337) (lf 7674728341350577111096) (lf 7986913337) (lf 7986913337))) (node (node (lf 1006739467) (lf 7896071240443822080028) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 1130534357884059662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687700) (lf 738671705970737172) (lf 123159866687700) (lf 123159866687700)) (lf 3359007)) (node (node (lf 6641530511650192507012) (lf 819749695013699628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 1071946881670430756) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 1071947978161569824) (lf 1892581) (lf 1892581)) (lf 3539285)) (node (node (lf 85837127663780156267462668) (lf 123157382692916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 1130534361642156102) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 8781541981979301953572) (lf 1957999) (lf 1957999)) (lf 10603749406))) (node (node (node (lf 7158066364012550996100) (lf 95667712540696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 1130504670667014152) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311307415701) (lf 127552744456204) (lf 119311307415701) (lf 119311307415701)) (node (lf 1139548161054703804) (lf 8707800059272789360708) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10537246853) (lf 9298167905236374257692) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 738675561106538518) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 891795194289324054) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 87421443301511) (lf 98967723868206) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 1071947981182058534) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 127556636950560) (lf 7315693637) (lf 7315693637)) (lf 3244399)) (node (node (lf 999903581552459918) (lf 105558351347776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217821735768159698950) (lf 138004548878444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856946257) (lf 1099005863434027044) (lf 62129856946257) (lf 62129856946257)) (lf 963869287243235380))) (node (node (node (lf 11074117765) (lf 1134990677303164952) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1130484879725854732) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 6789140487533087719438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 1108013064970485830) (lf 3482023) (lf 3482023))) (node (node (lf 14026924173) (lf 8264952079822667284510) (lf 14026924173) (lf 14026924173)) (node (lf 9076626847213796245654) (lf 1130534358420930582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 891795194289455126) (lf 1810645) (lf 1810645)) (lf 3408183)) (node (node (lf 48929945346069) (lf 963865983540903982) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 130850138996784) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 7231871364596804927524) (lf 7986798663) (lf 7986798663)) (lf 810737553325326360)) (node (node (lf 417827) (lf 131954281152576) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9002686722688942260232) (lf 1663051) (lf 1663051)) (node (lf 132507124957392) (lf 1044949473899970598) (lf 132507124957392) (lf 132507124957392)) (lf 13087801408))) (node (node (node (lf 9597689991) (lf 9297870667660967264284) (lf 9597689991) (lf 9597689991)) (node (lf 7583703087) (lf 738675560569667598) (lf 7583703087) (lf 7583703087)) (node (lf 6510288983) (lf 1044949472289357838) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 1108019664321953908) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 10603790366) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 129752774836256) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 9076897045045469675542) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 119307280490633) (lf 9298023803242437673012) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1130512371275055172) (lf 1581121) (lf 1581121)) (node (lf 16108036326) (lf 7231952429390097743908) (lf 16108036326) (lf 16108036326)) (lf 1008913529384468508)) (node (node (lf 819750800901554310) (lf 16107044936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028197523471) (lf 891787497708060680) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 1107993268392067120) (lf 139104664330421) (lf 139104664330421)) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 6346391613663047041048) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 138553498501216) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610181) (lf 1062977064535949320) (lf 64327403610181) (lf 64327403610181)) (node (lf 958553) (lf 7674737348549831868472) (lf 958553) (lf 958553))) (node (node (lf 9887652997285959254020) (lf 85767142047772) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447589) (lf 747682760227078164) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 9002749779680795328532) (lf 761939) (lf 761939)) (lf 3490079)) (node (node (lf 17044108140563) (lf 11543314476) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056381) (lf 828753601303609382) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 15569649696) (lf 1876131) (lf 1876131)) (lf 3473751)) (node (node (lf 990895282651873420) (lf 105565330604086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734143692805) (lf 1130522267685158992) (lf 46734143692805) (lf 46734143692805)) (node (lf 110620845065368920025317422) (lf 1044949473765752868) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 810742501865848876))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1130512367248523272) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 8707754992490189996044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1024113) (lf 1062977068562481220) (lf 1024113) (lf 1024113))) (node (node (lf 43433863667727) (lf 6420241643651337650206) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 137998776008726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 738672805482364950) (lf 2056395) (lf 2056395)) (lf 3457327)) (node (node (lf 100615985488019) (lf 7896026214343152943150) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 107762541953072) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 127557308121120) (lf 15906709733) (lf 15906709733)) (lf 3482023)) (node (node (lf 53328528793629) (lf 12885491776) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035945575395639430) (lf 138005085749364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856716849) (lf 882796790993518630) (lf 62129856716849) (lf 62129856716849)) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 882790748511567884) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 7969732108252646506510) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 1044953874765119568) (lf 3178761) (lf 3178761))) (node (node (lf 114358739894408) (lf 819741998834958366) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558581) (lf 91267719807008) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810589) (lf 1044942875756363798) (lf 1810589) (lf 1810589)) (lf 3391803)) (node (node (lf 48929945346057) (lf 8265105211006091182126) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592311) (lf 882806692436803640) (lf 4362592311) (lf 4362592311)) (node (lf 15638257863) (lf 1044926384021225508) (lf 15638257863) (lf 15638257863)) (lf 10201096216)) (node (node (lf 1466531) (lf 639048) (lf 1466531) (lf 1466531)) (node (lf 15906513093) (lf 1107960283042938888) (lf 15906513093) (lf 15906513093)) (node (lf 16443662515) (lf 1062977066549215270) (lf 16443662515) (lf 16443662515)) (lf 123156241842254))) (node (node (node (lf 10134610055) (lf 8855220867485170778140) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161333678124) (lf 137998239137806) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973401625) (lf 9076861011850404134926) (lf 5973401625) (lf 5973401625)) (lf 3162391)) (node (node (lf 83418980840616371656237060) (lf 10603839518) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106115288719541) (lf 747687708499165220) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510223393) (lf 882795691481792544) (lf 6510223393) (lf 6510223393)) (lf 3293511)) (node (node (lf 972861642219094152) (lf 963869282075738164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362477601) (lf 127556503429188) (lf 4362477601) (lf 4362477601)) (node (lf 9224444023324234301610) (lf 1044936279626022948) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10469531676)) (node (node (lf 8486322024707295297670) (lf 15033172046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434569) (lf 7305739390291907379208) (lf 62127843434569) (lf 62127843434569)) (node (lf 1103514964915290292) (lf 127557308121136) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 7895918115857467949080) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1130484879457419272) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 1107962482066194444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1024123) (lf 9076770962947600744504) (lf 1024123) (lf 1024123))) (node (node (lf 11610988683) (lf 1080949679992668188) (lf 11610988683) (lf 11610988683)) (node (lf 6936804533563976614036) (lf 891797948303196180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 9002839851673342902292) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 47832447049751) (lf 117659287601196) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 1130512369261789222) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 891813885987192864) (lf 1892515) (lf 1892515)) (lf 3440987)) (node (node (lf 86440483642843358226989070) (lf 1080963973643829302) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11953940565910645915652) (lf 1071971070926241872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957436268774) (lf 9076734923155465437220) (lf 131957436268774) (lf 131957436268774)) (lf 1135001675037114412))) (node (node (node (lf 2483200005) (lf 864774696171208728) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 1062934733338279944) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834291348) (lf 6051207674188580175886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 925793) (lf 1044949476047454278) (lf 925793) (lf 925793))) (node (node (lf 9961593105864873598982) (lf 7084333437505344225310) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101717107859607) (lf 891797948437413910) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 7674584207470803320854) (lf 6510321693) (lf 6510321693)) (lf 3326259)) (node (node (lf 7895918115861830975622) (lf 8855301942174068244526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107741) (lf 114359611818032) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 130857453862944) (lf 16443613413) (lf 16443613413)) (lf 3187075)) (node (node (lf 35736342732825) (lf 7896161332227578953792) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 1108015261108060268) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583965233) (lf 7231952430489609371686) (lf 7583965233) (lf 7583965233)) (lf 13087719478))) (node (node (node (lf 1543577607) (lf 138548666662936) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 936833944040112140) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 9076536752677232869390) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 1108013065641574480) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 864777995108745246) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 101165472088096) (lf 4362543159) (lf 4362543159)) (node (lf 6510338127) (lf 9076689879462610255894) (lf 6510338127) (lf 6510338127)) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 138550143057966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 936849887965347896) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 882795691481890852) (lf 16040911015) (lf 16040911015)) (lf 878296495806578716)) (node (node (lf 810742502000967812) (lf 14227767368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990906280788394124) (lf 7674584199774221926408) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2007157) (lf 882806686598234160) (lf 2007157) (lf 2007157)) (lf 963886881576763476))) (node (node (node (lf 13355901063) (lf 810733699665920028) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 1130512367651176462) (lf 12148170899) (lf 12148170899)) (node (lf 5973385241) (lf 738671705165398036) (lf 5973385241) (lf 5973385241)) (lf 3408153)) (node (node (lf 117110136283283) (lf 123155906297886) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532897460) (lf 828752501791981604) (lf 105565532897460) (lf 105565532897460)) (node (lf 1013431976714764496) (lf 127554354970656) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178833)) (node (node (lf 1286299) (lf 1008905279020580916) (lf 1286299) (lf 1286299)) (node (lf 12953567416) (lf 1130517868967493702) (lf 12953567416) (lf 12953567416)) (node (lf 13429788193594314358828) (lf 7969876235535350530084) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 86866250981406)) (node (node (lf 3825606695) (lf 8855401042256591503444) (lf 3825606695) (lf 3825606695)) (node (lf 12396716473473078771784) (lf 8707745983091911983112) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13798700558169410289718) (lf 1108004263508508720) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 16107044931)))) (node (node (node (node (lf 1335435) (lf 8264916047727113371672) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 1130494775062216712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311307530437) (lf 1044925282898968588) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 8707755023276515573828) (lf 2072701) (lf 2072701))) (node (node (lf 1155205) (lf 10469621788) (lf 1155205) (lf 1155205)) (node (lf 9002857884217955877012) (lf 972862741596012564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 1099005862360285204) (lf 1810587) (lf 1810587)) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 7084360467899201519662) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1400987) (lf 1130522264866586662) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 127556502716448) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 117659958689846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 138004280311896) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 9002983975657512042532) (lf 131957436235950) (lf 131957436235950)) (lf 11678277678))) (node (node (node (lf 10000343173) (lf 83568118792216) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 1130537656016338952) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254295) (lf 1071934784021987342) (lf 65426915254295) (lf 65426915254295)) (node (lf 3187075) (lf 1044953874094030918) (lf 3187075) (lf 3187075))) (node (node (lf 11745222791) (lf 7084360459103108497438) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 127553751924758) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 9002749780780306956310) (lf 15101305045) (lf 15101305045)) (lf 3473717)) (node (node (lf 1253401) (lf 963865983540854830) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 15570526256) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 1108016358136594464) (lf 16443547813) (lf 16443547813)) (lf 3441021)) (node (node (lf 10625756950164884652056) (lf 116561118134336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 48933703852101) (lf 6051198663690790535176) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057856721) (lf 8707745999584586399782) (lf 132507057856721) (lf 132507057856721)) (lf 963877535526600768))) (node (node (node (lf 4764852231) (lf 711654507863588892) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 1062934733606715404) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 1071934784022118414) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1108013066178445400) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 86866653675550) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 114359611818016) (lf 3825655833) (lf 3825655833)) (node (lf 6375989279) (lf 1044953870872805398) (lf 6375989279) (lf 6375989279)) (lf 3195205)) (node (node (lf 101715094462601) (lf 100067638165556) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 138004280049720) (lf 12953575583) (lf 12953575583)) (node (lf 131957033582820) (lf 127554355068964) (lf 131957033582820) (lf 131957033582820)) (lf 878307490923020316)) (node (node (lf 8412526040113556504708) (lf 14362001480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472298741900) (lf 7969741112153366380552) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7852433461) (lf 891820483057057840) (lf 7852433461) (lf 7852433461)) (lf 14227767363))) (node (node (node (lf 9740205143286557491204) (lf 100066027552796) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987412517) (lf 127553751859214) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509781) (lf 127553281196052) (lf 123709622509781) (lf 123709622509781)) (lf 3440925)) (node (node (lf 99516071190661) (lf 783720898397323308) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532881048) (lf 1130512369127571492) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709823844560) (lf 1107975676205760544) (lf 123709823844560) (lf 123709823844560)) (lf 3375445)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 138004280164422) (lf 581699) (lf 581699)) (node (lf 16175177901) (lf 7674737337554715590692) (lf 16175177901) (lf 16175177901)) (lf 1008895937332641822)) (node (node (lf 3288637449) (lf 131955623329876) (lf 3288637449) (lf 3288637449)) (node (lf 1974481) (lf 8707754990291166740488) (lf 1974481) (lf 1974481)) (node (lf 1112522164304265398) (lf 135255500439600) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p20982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c34014439383961c4209bc15d010900be2198499086d00a66bf802f17ae363c1c984130cd632dc09f8085007e322c0148d8d02a633ca014cf031a96356c042803d183a00fc6458029001e1524032837f160233cc0c08137074a1ba437787390e32195c34f80d11e660a8c77682fb05fa030419c81891e6221b2799c54900ca07140f18f3184be024a09bc4390916122409b84bf1e0b138c27d466b827e021401f8c8b0a8f050467944139b1e00bc5eb8d7f08260e4a074c03501b210440c080e88237017c1bf843d032a0e9408d86eb000e1cc433080b08827104c65b815f010a010c01f803d0cd5104e2a38d4b0a9201947828c1d08260214021803f0cd735d46458c1d160233cc33581811b1a2014208818b09962102335cc8b183a2c046798181100a062c26584c50919104e1bf816b02ca020c6c68c8b19e610f406c803103020e9437487390cd603a42068413082236546ba8531073b0e141ce4f05807a03140428cf3189a06547674547839615440f68ef10572151a1c9c3930a4a35ac2b2854d1e093cbe265818a9e5b181c6ca439387263bfe6a58f2f1ad50c6618c8252872735fc7968c1d1ad63ca46ba80350aa2072c0f5823d06fe159c2b285a30a5e36441c986e30e321acc6ad821b1dfe09ba796cd6b1e5a352c797c1f71ab53cb62a881cb03d607b41b0803d1ad62c040428565018a14c46ad8cf3189a36541b48f2d196e0afc3038d969e5b04340ca81a111aa3a0417288c09e57159428585f89e53154478a4f278072104406c8395023a1b74337c7370cdd3c7e21384291e3e35d2228c451057604e22bac56b0ae93c9628a8517004d3bde77b86ee9e4710546ca4f218aa2159278fc5291b293c763058d6a9e37128c27d402f805e363a78cc1cb03d93c5e2a78f158a661592017c70d1afe3c546b5802f1dd3352c376c1f91ab5151e6ca814f8c06365a017c05906fe072c2a88ec103da32dc15182b91b2e151c22086e70dda1cdc394864f0ce600bc6c6814f00fe000c08e402f80b200bc774807e9e2b080c6ad4f13857207b2788c5b90a96166a783c3851e0d3c3e2dc859a9e1b090c6ad4f0b8cfa1a22784c19519e53c1e026839c9e0b182c6cb4f038aa23b02780c40d084e0e546ba4eff86d233ca017c029005e00b46458d75084e3bf61c2853307393bee005801b0a7a10941ce4ef98e761ba277bc7190d3d3b3e09f816b02ca3634645843d01b2046a28cc4a307a9112e28c85a08893112c22484b288b70e1c767445988b2128422d4ea780f23a9a77ac53d084a3b4231fc3850c7d3ba60a48cf282370dfc1d2811b1dd21bb22a3c54708820e92779c161075f01a404242c98ab201b41d742c7858e0c441644ef18a621592777c7310cc13bb6007800b02693bae005813687530e1c1d44ee98e5219ca150c07307590a76150830905393b9e25f84e109ed1c4603c8710827711341d441398276005c09c45f18392011c0eb45ed8be2142c2f646ab8e5e1aaa4dec5dd0bbe26f2772c20904953b8e2a081de8c03173429e85ea83df0d8c1b281ee81b7036c09b45998a1216622fec5fd0a26180227fc35f06e913f627f849709f91b2639a86c8831f05dc0c74ee189c613da106c1cd041a009a76fc35d06e53b762a483a386fe0e8a76dc37f00ca0e9276cc1cb0aae148a76bc0851dab019c068441f883e3b42769cecb0ded1c0e39a87029da30e14767c04307391746291861b0ba212ca766c37d07253b2e39b86e69a0b343c68281f119ed217e440885f03622012764c54b0abd3b1e2f386288d2f0d8c34b4ec582ea0d5c088819a9d8705d41ac80af033906960bc81a48c6b111c322868a8c57283431a8a0e8217133431541098212003c08543798392010429f829303b90dde1bc830706ed19e639a86789d83072c15b81ec9d7f131c1ed4ebd870e153c1d74ebb803a04da1d5c38707553ae61c281c9009e009a75bc40709653ad610582309d671ce433547258e6e1c92542ca87150a12ca758c7190dc5113e2e685fe8757113c1d5470d8a9e3ab2045c17d01151a1e38686869d5f0e1c1d54ead870e0eb2755c5550aba0952753c3871d4d1c6e38d86869d5315b42cb4ea78aba0eb2752c55b03d93a8e0e581ee9d43036c09a471b8e861c6a080c0f30202009a74fc20b04b10636265818c87630e1c1d84e9d870e15741d84e9182ee3a4274dc1cb0aba07ba74cc33d06e93a5e19f83749d1f05dc7474e958dc219b6394866c8d8713041eb464b8c961b0a749c6190c551cee39c86de8e2315740f646f58cfa1c72323c6470de91a9e39e86a68e1b1d0c39d46458c8a1c32365c7110e3e1b2a745c1771d153a462678e8f867a063a746c6bd0e6a19fa745c4d10696063a744c1d31abd15a635e87350e7d159e2b385070ad13a1e0e98cec9d0b144c28c85969d07141c28485969d030bd43414e7f839a073c1924e7d841608da73dc6d90cfb1cf433e46bb8e7a1aea73cc389071612ca73bc271051139d62318403083139ce13a820b06820c92384c173097a060a326c64d0e12111a390c27105611a5e0bc8129034918fe29e839c8b3f1cdc34b459d8b3a14442cf45058c7e1c8428246af8e5e1aba738c0db004d069e0bc81a69cdf1b5c736c7430d0d1a3e38f868e8d070ce41b946498c921a0a0c6c17701fa0632735c177031915be2b7831f0965) (ReplayFast.packedGroup 6 0x35342a881eb1e320d74094837311be0cf40d7888e8e4f000439389cb0e2a0afc6c18d99087636a239bc0010db61c1479487338e660ee439acd5d03ee3532399cd5903ee3522398c36906ee269a04ac095004d1c9e3938d828e5f3a142fc472d89c6069a394c54b1d511c9e1f18c508e3f0f8c1f08c528e33130427d46db8db6366238bc4a108611c566af81f71a9d1c4e2ab81ea8e0b1c146c083b31aed1c161df83b91ae51bee273848a801319b400446db8772360a0f7c1471e4d051602e814482a705e40f740e982a603a22b7c61d0add151e2d485468c471864763418382e6060a0cbc175032d06760ba819c83ab185c31141c3838607520c2c1730309061e0b9818687230df41c8439786fa0e5a0cfc175033d066e0ba819a833305d40cc41e3838a078a1d2c37f07490e9e1bf83a68d0b1b6c34246d58e3e1c12320c6d50c81199e36a86668ca71b5432946438e32190a377c7190ddd199638c86648cb71c6432d46f38e5e1bca35ec7350d791a8e39a86a28d9f1cf436746b58e7a1ad2368c7430da11b163a186c48d271ca434946d38e621bea32bc7390cad18f639b863c892b1c5c24a46d18e261252367c71509290c1636883048d6f1b4c18246b58d9e0c12139c6b504e5190635b827280131904004463d8c7a0022321c64300111c462a4806507c60e8a380c1771e5d10de02f84368de311fc77342a1870e0a82373c1c91dc51b8e0328edc8217186408546df89be3b0a1d5c077075503760bd80dc8bab186c2ea41eb839607aa0f4c1cb03d106260bb8188831705dc0c5419182ee06420efc1c903bd07760e481dc83b307240ec41db8392076a0f3c1cb03cd18a630c86288c4f186431346258c3218920ebc1c903ad068e0bc81a2835305e40d441a182f20682316c6190c590afe03a82be8d9b01d478146a180f23a6a11dc2fb06720bf2090c121004d08d611a830b04751a7603686998aaa3ab2164c387089a0b22339c3611ce5198603580068cbb010c779464f8dd63bbc05b42bf83960afc75241ef839607bc0d045f783960ae42ad81e88b1b1b9c39b864f00fd001e0e580068aef1cf438045759cf60dc2292c0791d390e561be83948a07109c0b48488857b01cc1d8406386720dd2003c55b1e2500066c780070a9e0e1c000806317ad04ee0b282bc8003363c003854f070e00047788f171b2a35d41e1813b1b1910ce2638430875b153c08ec38700c701b41d640298a9e0e1c03c83ac800f00a40298d7f06fe363c08e8bd700d201ac0338cb71a9631340e28549000e152c2a68d931b2e091c1f384410556018a003cd5b023a2f5c6c780011afe1594285802900ce31340358d4b00d232dc029800708660aac6cb4433854617ea003c2410a9207140f1869b0d3a1cc439486610ce633cc0ca8007016105161208549038a0dfc1f381450e4e1cb439886d50dd61a6c33383a703c6045c05b414587ce15ac2d4858e823b363c08e85511dd104762198d7e80c7078c77b83a6805335fc0008d8f0052018c6c683bd076a05145eb8d751a96010c78a81c500ca1524042854b0a9a04fc0af81651b26365c65b8c8b08760364155811d0ce61ca434e8f0d03c5047e39b865c80c70dfc0008d8f1602356c34c816b0ace104c04285a31916003c01e8c1d023e150c2a8854b0a9a352c6c98d97038a090c0318065196e33cc06881810a4a078c35086d50e5a1ccc2c685910a060e842fb45478436149c2ba452585460bec17e8135067203040c4887280c7071403180d9055611040f1869d0e5219cc2a3811c823f363c2b385a30aca3bc4292852f1b2a364410d811f0dc61c6439186210aed1a666ad8d8f17ae1a642a881f91a951a662198bd688a3058c22844339b1e00041db8f151ae900a60148d7e8827059c15ec03f010907b629982bc805300a477f411f8a6635d42928eed00720e5a003c0b7000e0e8408f414f800e0462014c145005236320a2c0011b1e0ed47948d748053053c65b80291b1e15440e58d6b08662f5c794856503d607b4778852f06c2365434c8085007e00f4645829d1dda0a040a2841310551a666ca8cb7189a356c6b58b0102ce33cc0d08c8b053a06541b4828106ee22fa219cd5b040635aa014c029029f053c78e8d96857b109c783424f8e861b34182414f9b1e15440e582bf03d900a66c785511ad600a46cb8ef11e5900a66ad8d8f0aa2072c6b580291e5215940f581ed1de214bc12782bd1b2a36440a7803f007a322c14e8c1d046a3bb4140821b1206104e26383de829f363c2978d911b2a14346ad8d6b1602021406280bb02ce307411a802719160a7410d80dd1dda0a042048902805335ac1018bd6800300a4000806d17ae01e4774413b8276053a000c0291b1e35fc219841300d6352c0338c4d1ab609042a48069196e014c67980011b1a046e0a6811a8003356c6268cf3196e065412085491d9e0714580886d0282322c00081e305460aac6cb854d0aca142c2fd400186fe1a64350869b0e721b5439886df0de219841d280b108720004388848890db204c43688229e0303640a38411007203b2767cf091d9d104e20980288ddb17342fc44138826352c3768bd69ddb14cc2988f231ae921b61b281a0886710cc0358efe8e233c7c780466b8502105407644378a8a0f9c1d1443397ae35ac0fd8d4b082701c406940299b1e)) (q (ReplayFast.packedGroup 6 0x1846288d6b1896240c2a485330c9e122c2b38f1518ae139c2d1854b08821c7c1d38ed307e9017e08c805f00d6054e62480848167010c042405f823202cc6ba82b50e4e000424584e71b0e054c1d9823b01a2017c2818d4680bf034400083b300be23ac6758f1507a6152c67c814519f5017e2a4805f00020f8c0ca85031aae090405b88151dde1bac34d83a7022a078a281c5671e2a0f4c2a585c484770f8c2b385a3196632b478a85490a9632f41fa82470dee1c942c8415382320ad4059848b091212fc39385671aea000465a8d4919e2356412081531aee152c2dc84fb1e2a14620a9c19500b6159c2d1848b09ce054c00040b39aea00043938119056a1c546b78cbb19ee02cc1f18d82816706546a7866700b61ce477a80b3183e0f4c6af8d83048202dc6d18eef028a1bac34d8da5074e078c22082a3047636a2059c19500b61ce404380b30cc61a4c245850309ce32340a08181037d08ee2a9823b05f6140c2ff85d3053d199e2a48d82856b04640008667056a31446278d6b0772312a333c705008601ac042464f8a9a159215ac0010e4e35d436d87050a6633cc39b873301a20f4c32783b91a9a366c0a282b51b39193e0ca805b000235246bf8d85048216d40a98d77056b152c2b24153816e0fd433386fc8233046415a816702d6054c61a8c39188e31141b4864f18a21544778829d18aa0a041bb89608c9f311c62281f71885054e15a816b02ce35d408c872700021cc439a83e30c9e15440a98ef1053a1cf446f819518ee33f44b5828118991cf614e8c7312d5193e02f800107c6256c39e8d45189a193c6aa473d90e6065439e8c5290e7237c0d0836306be264416b89a68e6b32d46448cf11ad20654580855102a63bc414e8d8905022302398c0011b060f8c398806b0e6a322c46f473583420d8c1b281e68e6305ac6c94661867a39aa243c35f03410ad66ba82b518961c9c61b8c4f087a04640008c3909d613f44ec42b5890e35d408c872700021cd40a9873102ca198415a83e3111e21cc67a8da1032a1104471488f911e272a398c00111c20f8c398887319ea065446f4731994632c43988cae91c332d46788d691ab206541b4837711a91cd639381191aea121c000873502ca0ad41f1805f0ce221cc67a8d4d1aba0654327c7110482193a439cd8d000119c61f18ca3197232b427588730e210ad665a8c8919e219c40ca854d1de23c542b2802f1b1235cc28584150bfe238415a81a08e6b32dc39a8d6c996f00045808d8d12b732c465681f7195d223e65c843b198119c665a8d8119e235fc447819513b2361c471448798a235d408c87270002360c65d8d8d1b3105c61b181a08233034409f8727000205c4382816702d635d439c89031966016c4758195196e121c035855102a63c6477882a3053a256c1f18d731912362406c80390502105408c80ed1d6619c24adc2e51185121e382816b02ce35d465b8cb3120623ac0ca8739007a02044ad848707c62c02243c739090e233e2a68f2a890f32dc659890311d6065416388cf0346361c2508497086a121a4adcef10a2a145c2a5854d1aee0b1c46781a30942256a65bcd690766359a4adc8cf03420c4406e8099004d233e16e88ce91d733bc1d98cf082e31c9c0008171186e23ac6288c4b0772313c0b3816b1dea3ca461a8c4718aa0a746218281054a356c38f895a91d701b475e8c508e6735741dc8d588c0f251c08b892c883f1534376417181a20e1401e80011aea05c40b381650db6352c299839d01e6020404c87330396009a0a9c06b0aa2054a0b8cd7501a200f4393800102e205ac77a829d196e14cc1ce841f090a3ca430388eb19e231dc6768ce919fa0f8c152828112b7256c1638d958a9a3c52475c5330c0e00f41c281950102026405185650a2e152c0138d7701ba0c2418883730342235c43081bb11d5181e6588cbf0c0e15942a68cc0996f02040b88ef50e4e00046ba816b053a35bc65d8cf7032a32dc0d0836506c6079c38a471784f203720b8cd7501a20e1401e872700021cdc36d8cf3032a14cc1ce81711ab635da0b8c4c70db605c438b8081007a02646ca80268e2f145c3bc8ef10e2e068a6cac40901ba0c24188827904ee0dd417b4d938e2a35ba6c8c4cf031532ce65a83b3196527364e68d8711bd363e25184f69b1b0f8c21e89ca911f10f421f8d8a8e0b1c140368ebd111e3662639cc7319620a0465f4d8789c6068a6bfcd8109d633c26bbc3e507c6361a215c42b0c7d35d60368eae9ad701b475e4d5b8a963c526a5cd69077235b2679ccb9077232d265bcd831b4e32341f1828111852bfe57e8aff0965322e65d819519ed314e656819519d13136658819519d91c9e3938c49807a0342280cecd0a020e8a60ec52f17af16e42b14b019a9235a40fb8d589207312c1d98c488e731ce46c1488f877e35e2393c06900021c9c75780851de6057c6b68c471ad233b427583b907c613f44e648738ace1bac2d186d307ed1d0e2aa83b08e4f3bcc00087270e8520ae297855e8e8701a47578cf518721cdc67883e3139610ec67f82bf19d21cf60fb8cea8e730ecc6bc473799ea0ee4678472780d2000475780851de61cdc39384fd1d5e1ce439e83e3188a313c27589d903ee10ec62182bf18ad1cf61668d591b020da4275837713551ce616689cd09d635741b481f7134e) (q (ReplayFast.packedGroup 6 0x310e29d81dc986b310c4f181af186a226a621c33b09863a4c314815d18720ddc2be85831332251417a89e70ace099c0f08db10bee07a40f38dff0a2601d403886090bde121440e4c398676238a61bc40708a930d60508e8a855f07841574c338142225260ec3fd09f91cfe25e873e982b363c1ed4bb982060a6a5dbc5db0bba25b2580c067018520de41b884895fb130c4e5c57d1d2520de09f81b1035606cc4e5883693b30a4402581dc9087019c42149cd8afe217e0528236906f20dc42f84c51355272e4f189a79136028439948d586b60dd242fc85f103620da42fc33b068e20de42f8837036e06b44094837906e06ac46a499589c61a5a4c8c1af035a26aa4b5c33f11c523061b288c092c3154c2fc473f84e2178619985e101ce0a2436086bd0c921cfc0c381d5011a15c411b495b81c2060a481c1051cd523ae381841691d30e8472548e386ba0dd2470c4c50cc1237e138824e911f138444748cd81ce061a460c0c10e59223e23f84f890e736ec436c55103d1210e02080849063156408e481f8a7e076240ecc691a66065466f481b8142063a341c35b05df0bbc341480f85ca25c239ece8d05151cde02581d68e6b14d40ec4733898a3a3a398c4c5031d0fe603b8eae82bb0d6c1fc40db82ba036a397c5350082076a393c06f1ce11c5603986988e2716f42b14711808e03521cac4150729140603885008def011c0ed46cb8a821bda223c2b10d96111a359c04b0d65053e0ca814e8e0b01d47604295809614fc14a81dc8dfb1c2c22146f7809e0e7236dc6d307e510ae027869a809b013421546b38a6a0a440ee469f8a5a3b32332c27505890a862a782a08b1b130c74943a78a6a1592137c54f0ac908a62ae81ea816f151402c802b07c216341d1408f811e305405b8dab03fe380205bc08f182a02dc6ea81f91c0102de73285351e41023e137803d011e1bf470d816b1c020214779805300da01ac03380cb19ca39246ea8c6f1cb234f42a4824103e20f8c6d58e65016e14d43328eef0aca076c34f86eb0a9608a40f183a704ae0454412426f8db63394619808f0dfa386c0b58e010dee39640648c6f1a7a021c02d81950e0a002c036806b1c9237541208549016219940f8869f0d6636ac73281e30a6a159c15181db0b460bf4109836704dd1c1637b8e59011e1bf470d816b1a7a032463786db19ca30cc700813b010a32840208141006636aa37bc3eb011e1bf470d816b0dee010c76b46db811e380477980410db636aa37ece651c022ee45db81fd03ee36ac0de8dd48df70104779466f8a7e0772275c5511de10f7e13a83610589047e24b84568237141c756408f9cca0eb4732811f1c92023c6d580411cc238045dc8bb70a6a07741a081bd1baa1524032811b0772396406480cb07fe0ff46378c331cfa158c12080870a9639a41f380b512923bbc23286eb074d046e5db8bb9011e36ac0de8dd5008214d40ee8e01023631bc03380c5010a0f7c0fb8e1a87bf30cc69e811f068239240478dab1cc20a440af8ca10312339422c8181087a224a08dce49176e2ee40478dab037a37542a480411cc238041208d3d023607dc6728e1b04cb01a40af8084837b0104035869a829b14d40ed411f811e36ac02081db0a6a3992047c08f0192396406281d1046a38046198217037a047c0a641bd80ce1c34732408f9c02023c0a6c6db19c9023e6378e61011e396469e8e65029a06f41dc83de837b13ac0ca810d139905361f183de823f04347308e4908b210f41dc890a811f043463781d11cc238040658c33046a34f410b814d032a00cc650808f02ca07f470d408f901e206c0d18d8709ca207c232881c8067065404382170066016c0c0808f0caa196408f8693016209940de414f80b6047c337814f01611bde1f583d88db707c40fe8e651baa1b3470d469b8aa214d4339cf1903d6077433981da8ce315040ee4667862608da2e9c54103b5164602081d68a0700e41be80d900123c021efc3ad1c910f661ec849b07bd046601c81188a03094438943f985e60dca1d2c03507490fde11286ab0d6d0e961f986f90dee1cec76585008723156c0f542b5832a1104474423b9df210da05bc05b016d05c62a9872e82a7152c60e40b7832a02da08cc411072103de2618624816713041ea405f80be01ac08c815280c303dc06e405f80be04643938001056a35ac0b88c4b01661c7c6218549186e01840008c390476210c1d2814d0dd6313c36986fb0ace168c1fc423b8a9611047958c56816705c415a8d6b1896310c3938c3700be046437186eb0da630e4000883f029a02cc627417180be0464393800104760f8c1fb817119590fde11d800102321c9c02f82b507ee00041f1817182e220fa1cac52907290fde38886eb0da60f8c33880b38ace122c2d180b284770464000872700be0ad46b583f71aee152c6a48afd196a33c40ca823b1de205346c48d810ace122c24485b91b0e12fc6c286250c4223921fbc2b51ad63524393811900be32d457e8cf1032a05c411d43f587ea238c088899487eb045408988cc82e3272c08a8113132205c446f42b598a20004393805f1aea32ec6c18d05032a353c1f1805b0e221bac77780b70482357a11dc81310da06840f08363106102ce27383f680bf0464000805f0476310c0358e9d0166240a11dc72700be30dc15a81190002) (ReplayFast.packedGroup 6 0x1dce186831f046e2f1c3b9478d98da276c52f4773968a1dcc186831f046e12c40bd8315093e05f41ee8385004e072c12a8c4f164e1e346368a4514bd31b610b821b16092c9e636824504822c9a636c4b1094e127c2568a6904862a12627c17d02f2030a5a2c773061a0c7c11b84b102f60c5424f817d02f22d0c5268b4515e208741ee8385004e072c12a8b0b0f1a091c0618a6c8ee712c40bd849f02fa1dcc1ed83dd070a009c28b850f0e262cfa522ca4b148a292412082190f192f1e0bd817d189d1dce5e3830d063e08dc0bd817d0ee6086410d8c4f14911dce258849f0ee60f72627c1db039214340134aef95de07c40ff8a1c95df2bbc0fc8a1a93cb2c0c0f88b208ee70c3418f823702fa05ec1c2802713ca12c424f83db0ee6145c28781f10e262c823b9c17702fa05ec1c280270eaa05e43b98eb907fa2b2c0d78794978f27940bd817d164a2f1c01381c9189d2f1e186831f046e27945928bc7189f07c45824bc78a1a076a4f2c4b102f6127c0be81cb004e0e141ee478d82f605f43c6878b004d276e10c8a488333044c0cc462389920d1431149d3852607624e8c4b712b5264e7458045101d25c6108825889cb0e141c483d482670d8c27281330349256628985070bdd25061b18129034104ae272812b034524fe1f486470e1d24ae272812b034904c61b181310341248626c88dc921b389460283b71c6d240621383d6901f134440748df89a20d2c31447018d7a34f212dc4d11979095e12d831304ad03f607e870081f70d0c07d4105820a239c48088de920f15ec1ea48df820a26bc46f85e0920306b44d748df9136225e0518e8a8d4b1a944d7480f869639aa352c63913cd178631989e8888f028c0c542e5822e339a113c4e1090613da082c8e70bc2041463682270d4a0cf419f833905ca0ddc17982cd080213f4242848302d205ac0b185ed01a6035405485f11202111c4b6897312de25642ed8117197e2f1c0ff8cca888f120c24281d310fa203c223487d8bba177c4ea480f997e323c0738993022e2742172c339067e0cf4113890d112e25c44f282e503a617741fe880f09fa12144e985ed01ce35c439b8c96901f0ce44b8833d112e0cfc179899709fa1214241816902c6274c2f68c4f13b51a9608288811a9e1784473810518da089c40788e3080205741bb837509fa0b340b4816b069a121424180d301aa02a404685f11202237c352887c91bf248449588df127d240648389011216237e1388c548d4b08240ba825f12ea0cd40e98af3190e087c07386a511be264a407c227121a225c4078971066a074c1fe815d11c613f44cb8941090a120c1ab81e104e2274c4ed80e7022e0a1415686c50d7121f643b8447888e21f26a7c5e111ce04146368227098a39ac1bb89e702d2264262fc2f306ed089e11389e3121f18c44f441e98ab607a2113c90f18be0ddc17a833f11c605742688e8b1cd6325404680df0ae225144ba899904be089a205c40b01b9352e19f815c9a8f0cf40ae4c95867e3a4a636c10511ce17844878c9502ba238c4a285a30ace238c2ce8999139e078405785891ba231b4670c07103cd31ae670819518d533ee24284fc992b168c2b38339067e0cf4317889912e609ac67d81d70be2012c613818119290a1e35e82869a8b18dc4f14d3d865e074c172828a81f703ec0c44cfd8a76076a62fc89b035e278a09cc35d1d01041609c85e111ce041442481b318bd33ee1358e8899f3079417d4c5f93c60cf42628e6b0e66243c62f8cb18c5e27a262fc5a30c52238c65889cf0b3a25140638589015e098c62f41398272239a1fac33911c5041647381050273226c0d58848820b21244738cf9067a131473581050c520ff4658410593ce0cf42628e6b08020dd427e84fb06b61384244813907ea041421485fd133227a44ba89df0bba17d46734cf993c606cc42446a9849e1a94110424b8d1e092a113c32f04e20b440e982850d52089a4d3c53b03b11ade0f086b186ae05d418286b70d921abc4d3468f8d1e1ac2679c1e1049115a62b48286911f12fc4474cf184d6074c1108303050d33be0ec8ce58a7e14ec3164cc181463a4265ec34b1d2532e61a5818c8d531af43544cb7891232ce27084fa996313ec27e84e108521222656c40109f5328e04180d48bc317844734ca18546078416e8db918a23862646c33b06e9220617a83768bc3178444089ae95fb0d2457e4c8b87fa130427b4097813a025a637c5510abd025e04b802698670ff405285851829225625183da910306b461985e1110231bc1a48894888f09c42234c7587ae31ce29c839c9867206c619464b8c961c1a619c1b5035a30ca637c6330c72226457e88969127194403f444786ae117c24184851126224426e81170bea100c2234c57814a035262ac35709ba045c2fa819f0562314e364868a98a3155c0f44c4f822e039c63a4c4d898a39aa625c07104b1206e1a3881a9893102406e4c4383ca02fc1294c358d0a1c1a4c8c40109f9225631988989037131440d4881932222040da8894986730cc745863313c120de0508836934f0ab40ca8248906f062411b823101f2310a2f0c837067630d44f48c4913c6269c25e8377059a0bcc17a899912ea09c41ba83130bc2275c24284fd080218bc4f34c49867606bc44d80a1031203ec07c833b06ea0c4c11b8c478462)))) (q (q (ReplayFast.packedGroup 6 0x8a41e88b73076e2912128c0cb04a11e2e0bc8ae7020a20e4541878b17020f8c40388b7102a2c14186831b02f20ee45d28ba11dea07b45da829f154a0a0c46187a3032a1e6c0348ac28f1722dc3e78a5f0092201c036878a900f20e440348d782f605f40e58079004d22de1f5849f09620f5241ccb43102a2c143e78a5f018a28a240ac7cf14be011c5d280a50299201e1f580d287e705ec0be83f28f9f0fac258849f011a0f6a3dcc17702f21d8444188610362201a3b0c76111ae06ac41c4761836e06b440a47578016030a066c0cd0452019c06a822900e2019c3ab85bf0eb103363b0831f062a03442df822904b229fc066806900d62b8c0bc8b3f157e1ee46b88195116d1ee6590824717511e763b5877b87ca0f8c5c247798ef21ee40da87ce8ed712c4253849f095a29e454283e114e91d862dd80d10452019c2dd80d48eb32c840fc8b3e8eaf08a4005831f061a1d5c50a807114661d8411b875914411d8651982290eae2854039807100de14bc50e8a21063e0c540a98a3b04aa090c3278a19143a28b42538315063612b452082cb08ba1104155892e801300240764759829a2bba3abc0a901991c161f389468d3304142b7cb6f0ef62df21d2c50d0a1e009a136ca4f169e2b640c08291152508a634c826d0f3608a2136c7610ade07240e589e484531d8452d83a50d3215bc128831f02f60c340bb817d045216ec0648a7f15c61e74136823116061c1410b8aa10eae00fc013426d863e05ec0bb831502fa14ec02081dd1ada009c3b5826704da1d643af82530d063c62382c9e51606155c0fe803316ba1c1455f479d82f605f40c08aa1007e009c1c38b7d007e2dbc042817902ce04143bdc3b5173908a63b086990ade09443bd879d0ec22ea42b7831f062a096453f824504511e761d280c90d3108a63b08ba914b60e9434c856f063e0c34064822903d629fc5be8d6d07ce01041188b03042e23fa3bdcba916de0c7c0bd8315093e12b40be8b2104aa090c4f281f70a7601040ee8b5d004e0de41488bad086a2a8420a879c8ec30e943b982508df31d843bd81ad0f750e9634c83a503961e6c37c4a4b80822f1a524c551149100161f08004949314bc2b247c9959607f456b47918ada3c421d2c56f074a295c4f284b1094e127c256870d0f211e6e0bd817d070a010c0134791962a07c457f478b9ada3ab21d2ca570ade292418f8a4b09622a6c1868a5704620e9434c856f04a2127c1eb8315063e094c3c5817b02fa010c01387910f92085c1f18a668f1705ec0be83b314e6010c6b680270a3a2cbc7878b270f161e6c10b871e94e72bec5398b11042e0f8c12088fe9497295c2b78a4b15be2792597c30d06360ee46398b03173a10942138217175a2a8414f82830f1d2b7e128852f165e2f5a525c31f062a313a524ca4b03e2292254dc4b1093e0e141eb4a5782fa05ec75c86f98962127c1eb43f38392010401343a59632295c34c856f02f605dc24f84ad02fa07c40fb8b9100022d5c0e48eb900821acc1bc802716d22a6c5cd8435082a1d8c0c08ade800b0ecc01a83f3074a1be4002865701212bde2d783e107e5293632784568d33035457b869914992bde57b8a330ade05ec0be8c6d16fa28cc5b783b71afd32fe1018b5c98db3ae464b4c4f84aa313a57bc69904a216fc297831f062a32fc63782548e5307fc1018af68d3309442dd872904a21a642b78a330ada07e40ff820316422c0c5ae81cb0aae14ec5e38c6d0026148a34cc251063e0c341188ce70b7614ec34c8d7f82f235de0828ae29ae30dbc5714ce784a20c3418f82310a7616ec764469982fa05ec75c869915223b245194a9195220edc7648b7c95233b245b74a4d863e0c540be81791d5a157412a8cbc900315b476c456f8ade2cfa3adc195100115be258817b093e05f42b7875b004e0e141eb856f1ada35a4128475b8ade35b41288d691ae22cec2b782510a5e2934258849f07ae0724578830d02ee0c6c0f68a91073a10945a5829f0506339c3ad4d718ade35b4128852f1ace2cdc22f84a7093e13d427487ec9adf3c546b6c17b02fa3c92597c31f062a05f40bc854b0aa20954061456f84a215bc3b9c5bf0acd15be128856f165e14bc0bc8b3704de2ccc1d987729ad314bc6b3c5bf0abd15be128852f009e010c578856f14411dce0828ad28adf07d47908b0a84a31dcc128856f165e013c0218af1144207d459f8f29161515be258849f0add274e29f89d299cf06045694033828200ca665c179148b04145734a2983fe28da395c08701210946258849f04a215be1c683dc84a31dcc2b78a4514521cac0e880cd189e09445774c9783fe2c0a522cc9700f629145774c978ade325c0be817904a2030a64bc07b019931b618d84ad000e339a2b7c49f09621dcc25384ad0ade0c7c18a8ccb04aa31b40ff8203192e0f726adc53504dd353e3918eb11d99339e4e985d4992f0044009831b095a013c5818ce715ed31b618f83151996095424f84a7096212b42b787730022004c18d8c9718da0e3439581fd14662894673c5510a66001c2918ef10ba931b6258849f07b928a6258849f18d91cae395804f0086286a395ca2900822bea377c6ef0e55332e64b8cbf82fa05e465ec0c30199325e24f84b10ee631b602183dc968b15440f54a45893e12c40be817b1d720f724edc44d0589) (q (ReplayFast.packedGroup 6 0x240a22bc35f0e590fce1f385a90a8a09142b5858e831b0cf40c641478a76051a1d7c04f0ba50e9619f858c8637013c373431586be24aa17ec4e3090a13e212ec4b901c60cdc0c14251814203ea07ec0a301f908e631a819a8013021c0188008845f1374089819a844f069c082417d897a06120bdc4cf031d05362c2810a828f011c11781de819b136c201893f088902d603780c280f30f9c49e405380ee001e06681470eb205f40a9822900f203340a3817d0a76054c114800b03b6084c0a681dd05221d64038807500a60c7c2538315095a05ec5be8aa114b62afc53f802d0286089c05a800704b22ea422e8bb1048a0942113c08716fa14ec1f383e317522e442dd83cf01222a4432b889282fb325c59f4147819a051c51940b58ada033418d84ad0eb205340bd81ff16fa29fc58180590a76054c1148a5b0036002c01580871db207740ed8293042617542fb823d016a197c32b872a82f7033459f414d997e2cfa066c315061a0dd40a68153019a159a0a9c04702f905362978147094e12b40a6855102f6288450d81fd144a1b3450c856102a616fc51d8007146229041378a2d08ba089a0bdc147029a05ec57887290aa21b34297856102a616fc003826f161200045838aa70962129c24f84ad08ba2bfc113c44107c227b20bdc20103fe2cb40a9817b000f0c7c18a85f71896001a0bdcb4d09d6180c5a5414d95de2c2c57881f51441051e0bd808102f601b403580670e0a0c540a3830d06e609743dc822714fe2d740a683e71751089e0bd806d094e019c12e8227062a0c7c0358253028e0c6c1d782c1095a05e42df882b0a9a117411c8ab114e22c3c5a9860716c508e625383af02f601b425682270b7e20ac2a6845d0e0a05e40828315028e0c341b980670f7201ac11c8a6903ee29b212ec705062a051c18683730f7215b411385bb0e0a0c540bc817b00ce0c7c035825300da0ebc25384ad0b36140c2a5845d020a05ec0338a7f028e2d7411cc17b00da01ac1d7870502f205341f983a1032a052c40b4227862a05ec033831f00d6094c036800b0e0a051c18683730f7203440be8239044e1e443ce422796322d5c0fb8b3682fb14ec11781da82f708a401e8085045200f417e8d6d074a1c1418a8147061a0dcc0bd84a7093e05f40bc8227004e072c11c80cb0ac609742dc84fb0e1a1de422b876b0ef60f9c5cb422784521c1418a8147061a0dcc0bb8179070e032c0828457044e0e8437c422782ee127c34c8765044e1d7e3af81ad036a1d9a3afc75f035e1f023b2c765035a1efa34cc49f02f21e04113877c88af051c22b8b52875f1c140bd817d00d208a401e83a50f1608e40e5879b004e0e1c1d7817902c21a623c5c069045200f417e8d6d0ac91e060bb81790eea1d4c0dd87808e0b1c14566806b028e2b4c11483a50f911c160a38ad703ee2b4a22bc4b1094e127c2568b33045207f41d28afe87e72aa40fb8aac829b2c540fb8b32828f129c2568179028e05ac0af878b029a072c003879b08ae292474e856f1aed05360a3815f02d6129c256814d07e614bc5268d6a87e71e2c0a6838707e608e20a6c78b029a09760628228829b1e2c0a3878d0a5e057c25384ad02d6115418f8315063605e432782cb010635b46b7882b0b72094c12e8705159a2c5458e814d16211e360a38ae302d605e4082856f079e2df45ce83b917211e2e0408146856b0f9c15a47058e0a29d45c58b8516f2091c155843f125d1c1625384b1093e12b40bc870517762ba454282ab08820654468470582f2181c53e8a89087a0aac4cf4607848e0f9c136c60711710976253831f062a09742568455157a29845548ab7158a2b2421d82470e09051e0a3878b00d601a45548aad03e22afc553826d0e5d1e2e114875b807a02121d2c22f1495051e0a3800b007a08a217ec17b02fa0e920a3c147021a0c3418a831b010a01ac11c852f0c9e0b2c1ba82fc84a311044a34147828e14ec12881da8a07154c2cd426d8afe159a128c22f1daa08a20a3c0cb045201ac128853b03ba0a440a342518ee608e64f28b3e828f032c114806d00d603241e782cd093e12b429d837903ba10d40a382390ee62a8211cc10d02ee129c2568179091211743278ae30282296c53f81810eb5051e18a831f04a608a4029810d02ee129c2568455047207140a38a9f167629f452c8ae1048206040a08802828f09f40a38a7516ca2a5c52980870a05051e0bc814715262a340a6c3b50209051e21e8177028e05341368808847312b424f842f094e043422a8b1d162a2c44547814d887a10440a3884c80ef1e2c5ca8251001605345b98807164a01dc5418067146e20e43e74077900e2c94665814d16e60944005878b172a0c7c1868315063602a440a8ac300d201dc51b8b81077a2e945d083d103da3bec5528bb510722c1411c829f05062d0c12982410f1a23f241cc3d1063e0c3411b85d2902b02a44038b25029a2dcc128800b0f162e5418f830d062a05e440a8a3701962d0c129823715ce09042e981950f1a22ba40ac807164a07e45a14807829a2dcc7948ba4829b05e4522814d146e0edc5d28b811ab6094400d800b11ae2c943e7c1f516090536128800b063e0c340358ba50f9e053411b878b01962e523e7cb25160a07c45a1425184a22e923d1c4250bdd09463c58b9504a228dc3868b8102f2) (ReplayFast.packedGroup 6 0x2142268321061e0c5c0e48b71075e15043388a7308b609442ac8555020602944e68b2317562a8c52e8b4104aa08dc12183cf172616bc437818115c9174622681c90a821564191cb2303f22d0208dc44d02362dc425283870392127430e84af064615042e88bb30ce224a45cf8a7d0c0a2eba53ec293148f182c5af4929889a046c5b88541039212941c3849d0c3a12bc19185d10d9610945d78603176507ee209816b0535046e22681fb146a01b408d844d03f628d40368041010a0e1c30e84af0c360c8c2528317093a0c740e485590ba2148c0ee8b23176615544ed8b93077e2e7c779816b15820b145af82a91251276e0e2827d010a04fc1be8321095e0c7425580c901962a0452e808b00ba009c2cd80d701ba2a8c0048ef308222e7a226c1c90a6a00b20fdc3c3173e07ec2268bb3118615763018bae83f70eac5af8317063a15740fd8b228abb0e4c4ed85248a5714ac57245598c3a186c1c3855c889b186c2ac844d0bf120ee190830f1075230e30d86190526230a41dc3d1079e08da016c61d0c360e1c41d402b805600b4523492f85561104121892e92532d045918321062e09545d58243125124b61f2892c92532d045af830f062e0dcc5728369125129e629d85c894eb141c2fc4a738c3a186c0e483850a82148a538cb7f16e20edc51a4a6d867e18a2534c33d0311299e071877b0e5129861ff8a5f8afe1712125c0af049514ae0d281048387138c1af81a4806f00dc29581c2826f01a401f813694b703640044a598a923b6a52bc0351a9e151a377c6ef07e5294e70783b51c0d293e37a84f0949b1a7c785819a84eb09d41788bb894970cfc0b7462d8a9e0ea22c0c5810bca18b2524c071168928c60d88a30833f0d5c0cf42fd897e0bf2522c33b09fd140e1988502863f0c7c0298571061a08da520c23d194128ee1978cf0906f0d1c41b41ef86fa07ba51bc1f11b8d1f5e19a81848ea7139c3a94775860e0b123afc46508e21f5a3a9c75f0eea06ec3a946a18d4236dc0fc8bec8d43080c3504a3397ca36bc0fd8dd694630d4c117455d8aba148a516c1f51b8d28a66f183b71bd5289628383b094430c4418382988ccb072433249b7936e2d0250ec3391dbd01862048060936f28d41018b5e8dcf1b9c4db4a1b9c5a0edc71f4665839a08ca1c8cce107221992373c6e717c207dc5f84a19899a0f5250aca1517be07c45ec4a1583fe07e46a649a988f226a213bc09f004d018613b806093f30c44183829e8b3700fc2cd8084851f1c6c0cd428d851e0a324dbcdb117d207ec6ed447388ce11cc4db49e584ee03c406e49d180de01c4160498d848a090468349858a26141c2f4417b814605ea157c355055d067e26e8117033d17be28f850d0bdd25f61a988f6927f044c2378359127d25961d789a712bb17c41ec480781ce201c0c145999d92152c2cc48af8bbe22ba4adc46f022624fe3be822e9207214c47b81ab115123fe2f887370311230e29f85ea8cdf19bc46189848cdf177447f46278cde077429d8626919b057c0d242b186ae0ac22c7c3310976233207cc1e70b1e01d40b640a7899e03e405342858d760a12254c737095123fe2ed897c903f207c4d386268653074c675418b86520a22053c0a7031517462ac85d0916f141c45b48fd86ae268246bc33d09fd234619981d48897144c225427f8d760a22110c6a70d6a09fc11048af866222bc0c1405187360142461c5df13f1173e2e785ea8a3b145c28e8596829b0d240a648b78a121682457c0e71005225613c82c4869f15ec3124305869e2682143c287060917362e685fa9127039c426c5df051120ee2a785228ef71dec33f483986160dca419c0470a6a0772415c04103b9205e2a8859483070cc425d80e70305205601f81068b0b0d5c2c248098a0e17aa338c04f0ce1201e33f86bd05090ac608b84dd0562314c0cd42d785ae2574170898c85af0b4416b896490073a341444687897a0cdc343817c8f9f26843e4c5f514091de61a2816e8953131c1ee84a908690a5e3bc8041052d0bbe1b082ee8f7328fc3108a388f3b14d4298829c8f37314c1564779852e1de40ed47918f1a01d4129478d84b2094c3c5c5571e311e062638eb68b1b163450745d98bb214123bec68b0ef719e40ab46f78ef21bdc14b4779852e14fc14d424b8412092a3b5c6df13dd1d9e2e989c48497162412546878d0a1a1a3b2c35911ed10be24b842e8eb312ac24e842e847317d420184dd04711ca625d80e303051c2617482ed10751c1628a851b0b2d1be616e82ed10651b9e10181f91b711a860fb8bdc8d331a64345469f866e1c22160c27505811a6633c81588d0f1d040ea465f9a0230f41238d108caf16244f7464180d63c6231ac291046107a60f486a103ce01d422c45f78a96148a2eac57f0469087e103821e8ba718e4506416f8af6042a077c06700de05ba075c1630349000e077800301d5049e24b88948243049c09045bb8d0e07522cdc0f1004d092e36f8359049516560388f188b27142c28385fe8b1f01ac0f3428d851a0c920cbc111032d163631989c489970d0c2654585822e13740cd456d868639aa2b0c5930b2a148a2a2c4c31865140e0dc89d0833313740cc44eb8662256a05bc3bb016d09ce0e3827289b7071c320417d866e05f201dc03b0d3d0e5601c839481b701a406d44cb8996))) (q (ReplayFast.packedGroup 6 0x2d241f086e30db61baa109c003001229cc109823700bb152c02e423780b200245398543000607e459483e107461bac3698af684270c8418b8a23143e28d42a58255147a0f84121893c823715c408d41e3814a0eba08dc009075e0c84187885e80bb07e4591400980ba0fac00440f982d6021202ec05d0006046c120857101f2084c5bf8b71146a149c0f180cb046e0962109c44d042628ba07cc11b04820174001861d0c36127430c84ab039209b45b38b7f06fa149c29a82930d66230c54c843517120e5420a86dd052e03e429142978a86152c2a68551170e2e3458b856b0b960714282429380ba2d5402e8203166909b62268b4103f23a9c59142598006129418b869d0192089c57541e38006129418b81e2848301741208b830ee62dfa120c1c9070e11345b88ba70a7615645a08b2303f228d4020806d13b607720f1c0c9044e2b5208dc05d16ee11345c940f98c421f72063c61d06420c5c2cb859d0aae094a02ec05d001101e65d3841f011d017603c8b7100ba117c001849d0c3212ac063842d175e21f4309840f0c0a25b45af8bb30522078c551405d80f2017408d8b9e80bb01e44618baf01f201e45d98241118601e400181e300ba2a8a0f1cb710a5209b459180650a9207141bf849d0c3212ac06f8415072a10d436e859f1d96096452c86e30aa610e45d585fd0546078c2c585d9140109b630d855b057217ea12cc61b0bf217ec21c82b914b22c8a02ec07913b20a440b487370a760bec15c805d064628d2120c079173d031e29f80c6846f295c52e411b8006129418b89b70df614aa07cc0790aba230c52340c78c36186414a811a80f314d401580f900f2031c11b8551048209165a481f91651090619080790a6a00ac18b80c7046e154412a80f90006091412c85bf0482273c2c489e684b301e406384af093a0f72122c24515a908de29a861d0642186c18781c90a46359c009823703b5091652481f915a1090608280c1128901e6252853500560c5c0018227064209645758a6515aa091403c40f98ee6084c07c8a3884271cbc02ec321061e017207cc0f90acd046e3ac85e881f328ac2938535000616f45118a3d14ae284c41980f90c9e290a07cca2b093a186425580f90d660a4c21a8a17147e1ee420a8a0081f3182c513400380060c8418780f9075e27342b340f980060024049c3ff0acd00ae2a58712801312bc24e83d702a60f52001c009023629c451a8b7f075e19c436583bd0776084c13e840d173e2e4c1e8842714ba2a8c0158ae50302054404980030cda196202ec0cb046d00260048067023603e4034806b00361874190861b062e0c740e4825300ba2ddc53b8b1715722cd45bf82410a6a193c29182cb171a152c155892d170d0176004811b01f20a5c00d861d0c36072402e872f0a6a09b4291429781f2002408d83af0a8229cc136c3170642019c035825300d20c3c04089cd0b3a0a5c5bb8a77162e2cd45c383e504d90a5e18b832104a616740fd8aab155e2aec5318ac707c609b62d78241129507ee25283170642094c2ce81a9063a12ac0fd8b4114de2c345a4854d0596117430341fb8b3a07ec58d8a6b16520f8c2d78245129507ee252859d062e06a40fd8a7b150e16bc12183e1129507ee2ce84a5062e0c74255824102962eac5cc854d07c60b2c22e826c8297090425284ab07ce22e4412894b022616bc4a38b930c9e117207cc11b0012019c035806901f2032c190801b061e052c560872f0ee608da0a5c14b062e12940d4861d0c3612ac0e481fb164629ac56885350a4615342a5845d16560ad459441fb82960c5c19082530c3a186c252831d095607240fd8a8114de14d4291854d0a960b2c22e8a8b125e2a1a0fdc14b062e0c84129861d0c36072414b819503f609041238b41169214d42fb4297862e12940d4861d0c360c7425581c915ca14d4291854d0a960b2c22e860715d507ee18b832104a60c5c25281a91179052e24e830f031e0c5c1908253094a06a453b8b171572295459a8add0482065442c88110302052c54c8b550d662dfa07cc0810013010408d8321061e021400483850a1a14540ed81dd04a203e4065823703f6359c5cf8b7f076a2dc20fdc085062e0e1428a80f91d020324065830f063a3bcc209816b03f63bc42528317034e2a8c5af8ae5158229745408b4106d606540c0885c81f30c3c18e8a8303f63bc45bf805d96e20ecc5c940098082021419084af061e0c74004805d01f22a14494867081f312bc19080410012017400e808502360c3c18e81c91506104c0b580f9012e1bdc0eb40f98082021408d84af0642002402e8a8302d6104c7798317011602ec53f8391058203e414b83b3162e2d540fb8b34852f0c3c18b8373093a39ac5288adb16262cc454a8b51156a06041b482a510f503e659c8b5903ee2c6a02ec0cb0192022a004c041010a04fc08d8321061e0c5c18e84ab0392009c06b8a7d150a032c0648a7f04fa166c06e815f02460a5c3c6823701f20f3c0048b3d16b607dc58f400995122c5c52a8a7716ce2a640e2805d06fa10440044a89876a2c4c59881f716a12a1608d8321061e2a0c1d789cd0ace2e7c5c983b916fd2a0e5418a8516f60ecc5c74a85877e0ed45bb4a8396ce2dac1dc8b6c94ff0c8418781d703ba14ec11b4a7d9de6104c06e49299dea07ea437c04100da) (q (ReplayFast.packedGroup 6 0x3ec1c38cab1a5a34fc62086071a11077627d811b81d20e942b88619006613cc0298e7881d303a420084fb09c23c1401985150a1a009400d851f023612142fc85e918be04f41b687ff0f121fa43f087b70bb60b9208dc11b09f613847828cc1004a006c0098389070a008405480c311c60c9c19c83d7020e0ad4046875103ba1dc43f084bb030e19ec73687890fd206ac0cc41dd8ea208dc3b180e503b908de1d787e08237006c009808501a503ee28d851502360dec07d411b823603ee382838b0fe20fec07d81a983521f1a08dc3e50e0a0e2c3f883fb046e15fc009850d070a145428d85a111c60ce40ef8377074616e401983870036317c0b58f191a0a0414190873907c6046a1f2c38b0fe21c141fd80fb0982145428d85a111c60ce40128013020e0ad427d84e1091200ca15ac50d0a3e17ac15a430f861e0dd21f1c1ff03e22f821d7c0e30ea10e8e1c587f10a36145446085a0872f0c447404391867213fa1c5c38b0c761f1a1c5c51b0a2a16844b5824486f7052c2d041a78182069a1b9c8df0852203a1b6c7b70bea1fa21b5c6370fe10b0e25b82c28647293c0c14321870e0e14486431d870e391a161c1b905850c5e2bd825a858713c437a850285831c6c27842b5870a0e2c2638434856303840ab429f8976177c73a42998692272a14bc3ff01f7133407d4293830630d420c41918696064213ac4cf088d09b613882d50bea0ac212ccd651aa207e45ed4241853e05a414c41dd867a0ce43ae41a98c661ffa07dc389070a241a032c4c30c320e241c5806481d303a43ff406582f20192074c62f0ff101e60f88dca80bb06a46f440338f9a006c009826d010a01e407d803304820dda019c07900ba03a41da80fb04da143400983851a3e032406583771bc6318c615815f02ca0bd46678c9903ba00cc6bc407980f2017413a807900ba096425f84750f79096603c80e909f2138412c87be838b37b46ac821d184903a61498385070e38741c380e9038a3842074c05d01f609b41c380e91bd509d623c87c081d30e1c69380c9019603a463241c58c2a017207dc05d070e0a4c0e283b5077e38da074c387185a021c01a850d06f6006c009808504ca04ec66a8c9b01d2016c06c8181006619a46c1863d03ba03ec3a2407980ba0e1c1c28079052e090414d83b504ea0dac1b68d0c85370a6c1b6836f1bad0a6e68a836b1a150a5e14d8296848309b400d813b0026099402e85150a1a0e1c1c285631de2193c200802f08b2090214dc3b5070e37ac1b78d26852f0e146f1836f1a3d09d66ec836f1a2d01e602e8079070e0ed41df8e3704ea383c1b68d2280f30e1c1c2805d038a01e413ac013003609b402e85150a1a0e1c1c2826502763bc43278459005e13f4120407980f20dac6ef83b91bc107161c383851c3a0ee47124079870e0e1452983b91c09019627184b280bb14542868565070a38b4136801300360e1414b82750192032c02e80030a1a14541c3856f0ce601e404281dd04fa04fc1bd8dcb186231a40e2806503ee38540af83790522337c72e8c9d082a296a14bc3871c7d017628a850d070e01742b28e3e80bb017403cc2931be5017628a850d0aca09b4009801b070a09d406480cb010a14546cc8c311a6607c40fe8dcb1c2a3c640f5815f12820bcc11e805d0ea601e213ace4f076638b2136c385070e09b413a82938a1a14542b2427594360ef41e18e1c84db145428682750aca09b213ac5150a1a1594606426d870e0e145fe83b517e909661d087ba848b18c43ff42418ebe1f8c23087d8834f0d940d3423789821392109c20b067608ca0fdc6a1146506fe20a8396835337dc2208cc8831301ac09d4151880e10bc61b414b867a238a08dca2917d1031e2f38274816f031c05b8d328207040c653843f1a59040e21e843b1955031e063810319aa0654632410387722072063ccdb032a319a05bcd2f0772349a058c4bf09ed01e609f8c69010e34cc40e8cdf00b602c43318693037e07040c08369193a059470a405d80d631a403c8085007e0174183818880f330c46998df301f6020c03c883703ae36640fe8e150276057c64e803319bd01e6185820b031223fc0b28d9903fa385202ec06b186231a46998df3008200fc6cc8c9d031207f4019830b1c2a337c15b878c8013130c53640038006002453983af10762e4c2a58a5f0acd000e02e80b70236002453986710a820ebc0278003062e0c7436580c700f22e0c5bf8b3516aa15fc2a5854d0aa22e1c5c682c3162e16bc153899680f30fac190830f00f2040c09b808500ce01ac4e681fb15562acc0fb8aae80f30c3c252831d09560a6c77a814b0a9a159c229857f00f22d843068ba282972d7c5a08b9f03ee2c8c2ad860d1765031e1f580090d96017405b8541075e013c190830f094a0c5c255837913b210cc32e816b010a019c03589cd04a606a4063856716462d045bf8ac11502052c5d540b780120e34437405d8012017410985d1001229cc5bf8551166a07e458b405d801229cc02e8551136e00242a089d9042618741c2861b00ba3b64539855102362e9c5d58aa315ca054c0a880b714b9084e1f5811b1472054c06a405d801229cc109805d144616bc51a854b1479017610982370b5e0914004805d14e508de109800914e62d042a585ab1691084e0048a730006084c5a08b0d0a96) (ReplayFast.packedGroup 6 0x7e4689404f9a260c3467f804f179e2bb4121806183f23422027caed04863424027872f04421b2c6898341061e09940308567041a2732187c1f71a350c3615382cf9e523422153c1f11a250a963868d2c853f12ec0738418852714c42978624851b0bcc2fe42518ce20f620f9c361061209e413d809703e508ae12888368007000c11540b786ae02da12dc0e7053d06fe01c81be8497098c1254243800610aa11cc0030d3506961f281a4818f0d140634229899a160201bc283006d06f600181bc844314d441541cf80062bd20e6c32f04410726001828c82f30d2411c40fb814a1752074c34701d1030e0e681c9014a08c200cc0fb0cbe30fc1218c3a800f08a43fa81cf0fda001c3e181790f09001e0038019003f13841b5400789860c340038e928033148428b85f90a3a073c0c986190032007c3e187d30fca0cfc4b58e7f01861e7c1ad8589015e1ecc2fa8c7084b315c412d418b859e09c40c542398afa1992114c6370fe9089e1a287a282f305e430c8410839f18e43fa4191890626420bbc3fd081904d631987fa821707c46e9410784c20dc205bc11704710246266834e80bb11bc149405388ee299a011c4d10321004602e805300220d741ad835f0a2e006401185210bf61e643c2879f04be024444081348123072c04882f50e9a07840888cc28123024405b82a7198902de15582a51b5902466ee82a519990176008835b0f65014e008835d06b61ebc3cc87b30f3e072c0e4825f03c2074c6a14011861e07340e78011067e0c940298571021500462878521081e09641bb879902ee0ce419e80110bd6041c28b850f039201741d780cb0aca15c42e4838b193e0f8c07083e70ed1017608383a3070e18840e487ad0eda10bc07084bf071206ac3c1845709c6032427d401184b20ddc0bb833d0672041c3cc840f0a1e14840b585eb00ba0e1c008802e80bb143c29085eb0ae2145c0e483af019615942e480910ae601743d540918f5a01760e98452802305dc19c850f0a420ddc2f5825902be0cf43cc840f0a2e072c0e4811d1e2a004406580c907fe0ff41d78487085a104c68283e70ae606bc3c140118a2e3c54287816b0ae200442e484fd00ba131c1ce405d8a2e3c5428785210bd60bcc0b5815f020e15c40e581c900ba0ebc1ed842d0826128c68283e70ae606bc466878280bb145c78a850f002214840e480c5090e0e7421884a1080e17fc02f8219012201740818227016e11943bf417786ee096420785710a1e00440e680190a42073c19284ad093e05dc258822901960f5422e81070bd611340b5843307391176008801905ea0212083c01100460594083442f83921eb43b687eb01c206e41c443af875e087410d8d64875f308410c8c2884b3103c1ba8377067a0ce412c842f093a0bcc1d785170a1e14840e4862108ba1eb42ef860305061f6c24085650bfe36a224ec6210f5a1db4070874a885f004401183af085e041c0b4845d8396072431087ad0c1e074c50a8d5c885f072c0e486210f5a074c6438c8503f22efa1c4cc79043231da1c3c3890bba0e1a207c0531cfe10bc19c87af04b217743fd42598a1e14842f581cb039209642078db303ea2faa22ac0c104a510be28b850f0aca10ba223c1d3191d10be0298e7f067210bc1bb844708aa1e5c28785210bd617740088019010a05ac60e8e5d09da1e5222ac44d02d6143c29085eb0392074c2298c1d082613b46cc44538392369a226c01100320212223c3390f5d10be28b850f039607242b28d04885b1eac2ee87f288271ea42ee87ea88230d7c19f8e7e881f07fc0f88be2881b130460a43e78eda15cc3aa42898bae0a22149c4dd02260a4a1f2c1770c320d2c73f43e38f5a15cc3d543af8f1e17743cb43a38e8e17743a5439789b2137c4f7438b8e9215cc3a543898f5a177c3ed43878bb61e921c2c77b0d3d0dee1af8e9686cb045c16a85f506ae1c8211cc4630471048600a800b02410d4e271836a83470d9406081a08243138c09080bd0345004e19e84c50e6239ac0e1801308ad07ce1058e9f04a639f40f982308553130c27c429383620d4c3be819a845b12ec0738292845708ac1168324854b0aa41528db4854f33341538cc281231e4c0e987a6808b086c04840138112011400941a58986138c1a58e6b0e62264c39681a50112004a1b6c0731d5d0dae26083fd09f50c86091812d01350a3e26c828f09e1004e00987268243004c090431d80262002172c0130ac104060098100812f004c04b420d8026083215ac0130a45009e0098026852f0dcc4c8427790621152122c06b082509062a88640846f21f45db89728137004c04c8276812b004c04d809483e7004c29d8800827b003c7754013827a004c31c82970ff107761d08e3c835303044a0401380261f1a09ec013035103ee05480fa823731846da82471c0503ee4c6865e81d302841184065866a1ca2019cd93006607f40f88db88067376c0f98db080430ce41cb82408027004c01087f88027004c1b5402180261fc452582448037149c52b401389821454286856503ba138407d836d0a2a147c2fc8021023603a400480650066006c0098105027a021444084850bdd04f61c2831d06420eec1d98bf481f70094074402183ba13840748065004200961ad8e968043145428f85f906da25ac012801b027a145475180210186))))) (q (q (q (ReplayFast.packedGroup 6 0x79c03a848680ff13041fd8f04802701fc04b8a4b0136004a03fc07f002504060d686de81fb03841738e76819b02f405c801a818702f4098409b8c621ff204bc0130c761f1203fc6370fed01b60368a2508b5004e3f78013020233043b74013826e026c26e80c3012e004c089874e8027040404d80c309ba025c08b87b506b6043400984bb02e60bcc0ae8d4b06121ff403f82c4812f004c25d817302020df41c1837f088a040c38586170aee1ff404b84168187118c009409b8026030c3bb84630135030e00984610f0e026e04d810100260dfc1c08457038602a408680cd0fa9029e051873281371f2c1f584fd08be040400984c109f6134c27187d50f0e0fbc0ba87f71496030c3fe407f8c2e17cc03f4013814e1f1400987df0ede0df41fe84fd090a1d3c04d87fd00120dec3118429084a1e1c3d881ab01c231f204dc4bf07fa13f4242874f003e1f9c30b84bd01fa050a03fc38306fe01fa009c1370fbe063419e84c502fe0dfc1c0815509f213f4009874f0f96134c1f5846d01361f54387864707d202bc47187a082ab132c0c684c50cc205fc00f837d06fe10a41b9842700261d3c3d887fd0226177466883f91c4104de00f87e6826b13042708cac8203029c3e240278792009a053c1010c72029c3fb876f035a1e1c01e8134820304dc26086390f960dfc3fb87e707f611ac0808ee11a4a1e1c1d483f91d5e01cc2a7881c820318e43fb83fb0fce13040bd84a309c61e1c080874f090a18cc3fe857b02aa049a0bdc6390fee0fec38c410387060dfc08140a78c7218cc053417984ea028c48040a78fee0c5c3fe4011814e00420bbc6450885055650c8625028b012431f41439e0a1e1a03fc07f0df902de0d680b6826f18e43fb84e1006e04d631987fc8243177c11641198bfa0112081c07f0e161112009c78700261dba080c4dd146211bc3458645013503f60ba83830702137423786cf0e16026a061c4b906fa0e0c1c086170bb623ac24a409b87060dfc0898444812f175c00440958836123c20e408f8b1a18ec2c68631139101e603c8d9880ff0e041c186ce80e301cc75e406b80d601c440280e7108101c607080e5112101ae43b882901c625b2003c0070241018600383208027001c009405b800e025202cc007013500b6003802c80af001c172404f800e0402014c007012d009e00382b48037001c01340038006076a008c4c109ee128c07e80a318ea05da003c011000e006a008c01b009e006c0bc80110051006e00d80110676030a02ac16b1321013e1fe84c30a1e148401b89910af605bc2518625044e0f52022c5f50009010625f8488807b138c01bc4c3195900c60e9828a80570d0c0bd40298f8618ec3f6401b826a1f0a002cd3b000a3424018802b00362f3c0148d210a6a01041d68d2d007a34d40228c83006e05ac1bc80850aca3504033854b072a310411d8d3e806f001401b8d08808b001468486b3006d00f60228c830d6600f2022c3a70a9634fc00d8bcf075a34b401580451a6203242b38c411a2616fc21b86ef011d01161d3854b1a7e006c5e783ad1a5a00ac0028d09005234841f086e30dd21cec08c403d9a360a54027402b80362f3c0148d21005634d41da83ad1a5900ae0028d09005600de68d81f71a2500ae0028d090062006c5e7816b000a34240148d210a6a010437d826f0aca02146558d2d0a96019c68983b31a7e310469881450ee6023a00dc221000b00dc0028bcf005234840158c830072344c00d8c4100aa00f4372865300fe07fc1db8cff1ab634b201ec03d0aa201146b4808e808b00ac6418551005234842938044803700dc0028bcf005234840158c8300722bb40388501054234fc69683b700b201fc328873b072a350402b808f03fe006c67f8c17008e08e202bc531007a15446b3403d800a2f3c5768d31007a346c1008cff00ae01c4388823880af0014069403d800a2f3c3668cab00ae00a469083c1006e00ac64180390aa201fc328873b072a062201bc005179e00ac64181550286346c3668caa800b00ac641855115da06f467f803d182e001462080d11ad2023c10e80291a4200e4395865b0d2a3bc401b8d40800b00f460b80291a422bb40de8cff0a5a01ac2a8802b190614046898d3f000a34c46b4808f0a8e1c8c75880459de206fc6a04005842e00a469085af000a0a9201ec0cb018a310401e806b1a6201841528cab00b600a46908aed037a33fc29685510c820a8c035802b19060e7c1d981031a6a03e40224103820607ba022caed037a011467f406195da06f467f86cd008b346c0fe8d12805700ac5e7804519fe1acc030402b805610e41228d6b1a6a04dc08141899de23502015c02b039606245e741cb80561acc0228cfe810f02a4069402b80562f3c030c0611a3500ae09b806b168a1544320836107be0b1401f81cb00d615443208279004e2d1457681bd19fe091469a80291a4202ec0f9802b073e0ed422c896f03a6242a014cd3b059e344c0148d3b03e233fc359830e80c3080c689404f8c263502022c1ff1a2500c61538cfe805300a469d402b9d4e34b2014cd13005634b41d68bcf00520182015cd13009e310464181e31a620f4460b803107a2305c0438533079e023c02286550e4a00ac1f98d3e83c7013c1f58f291a2634240f88cff03c60342027c04f00ce01c45e782219a12) (q (ReplayFast.packedGroup 6 0x9441a284fe85af139c1c8808e85970d140a6816f06fd09e62fe8005126617d44a84027811a009a135c9f30b122842128c16f044103ee1ff80a50afe094407d4259835604c2114c0610316016210fc3ff12c907ae0ec88b703d504de0418165026d07ae4d387350b8107962f88318834f048c44a411784e207842c281170f35009e1ec8ebf0732009a083c1071b4d04ae011808e820f374c0fa8c10816b01bc75d80b481ff22c40e988c6819f00343ab4023829a008a029c0051c8e38cc72b83b30209008e02987791232261c07f84c90046033c1bd833f06ee238c0ae8cef059a0cbc4d088f712a6050c1388209068e074c12f8af30d61033e4e28023020e033c16b80ff1972014c2bd83ff05ee069c02b830504d20cbc4a989a111520824138817303a62be409541a9884a0992083c0ff00a606a401180ff197222a40838952819f03fc0118053019e04a4061818b09920b2a0d4c57b07fe015a0d3c31b12b9015e26486250b8a17942f1805682ab02ec4b840cf834e055402980ff065e132401189c511ee254c4be82e3035a0d842bd83ff03a609a41b886d70db239b43538397033a066c054810d031609ac04081e5019e094c046821e834f041c0aa418b84f203cc6244107938a23dc17181ad0452041a0aac0ff004632e445440ff80a6292c4c389c504b206a444b80ff1152014c4d089fb12a6062c0d3857b07fe055207fc89703520b5c454817304120c141978053134227ec138818b01fe15ec1ff808d0d720f6412782f70636074c57c41a9930e008c0f582590352254a12cc89700a615ec1ff8259137222242ef80e71a7a1b0436a86490b1e02341ec838d012a11d44d54259915223dc4fd81ad065108f60d6812083d7008c029823d04b204a434b83630266030c24b857b02de1894184895903d5096644b8765065e271445488f713f609840d682e08047008c12c830c859715ec1ff826a84b30094011c9c50046225c42981b71151008e01182ff0e122464429898704b222a2011c02305fe1c2448c8e87130d09ae02c82ca825f0d8c06181a1025e034209cc0e102ae04e416d42298dae39b43b54053941a1d9c4b5895304520df43b3805304d60bd44d0814305ba29042cc887284d724643b3833f130e207c2ce822904d50df63b38d4b00a71d9c19f84ff00a61d9c660890284d709ac20842298cae254a0a1c95303c22682029c76706f6014a081c1030bfa01144d0413987c219d2097c12f00b1014e48c88f70452014c0a181390ecd050e114805307ba0bd41be8953028626821bec3dd068a0572114c8f7045225ac3b343298bbe039c1be818284530f7419f84cd19de0ca44c34053923223dc3b382290826214c4d0811105be3304454833500a6188c4fd44138ece08a4177841284531d9c20b88a910a6261c19f841b13f608a40ec83288837038403285df06f9105e3b3814b0827254c12589ee87bb174c1ee8934881f044416f805287bb092c4d8434b891e111212cc0e103a6096463d43198636269c1ee425b84b6192c20742cb87b20f6c1cd83cb00350abe0578589033e1a3c77242598e6e33b202ec2eb00b9092618c82ca80470d2c2688ce5004507ae37681eb059504ae0f086b50d5a1b1c12482af015204ac3e442238412098435f86ab04b2088a1a8c3510dbd10460e98d62881f0cc444943eb8b1e30d412d4207840e09521f2c0810035062e07f8e8d0b1d03fe073818a81e303c407f801a8317177c0c541218806118c090434386b60bea181c37b07c90936181824c831f0fac1d440f58c66215a02dc3430ada03d402d818e85c3060c1708574852f0a5c01b84fd09c21222206cd370b5a343a1f5c36d07d50fce7168e33087e333a1f4c3e9104d0fae2aa8ea704ad0fa62c4884a87cf18e441e43e590ae18bc42a43e382260b6a169c2d305b70b6c27543df87be13aa1f0c48f0c990f7e07082e70ef50d46737810786560d4408343c98a060b6e070877a83c70d5416d81e2875f03043c881a2865309ac19440e585be0cbc13880e5109900c6173832f00610e9e26b89b4874718ec484439f817602fc00d42218c7608820e6c6bb0d4e09ac0e68a3a872b06cc0dc838b8c62219a1c4c63111750e1e31b8954870718c447643818c6222721bfc63712350df6380867e86f318dc455434f8c6e268a1a4c63713110d1e12f8328868318c445940a19d32028418983770c6a29a219ec63113490c96318891c864718c44c543218c6222b2187ce9906b60c3617d837685cb18c44f942b185ce0ac2001c53b00050b3e01c866a848716d412140fd866203f20dfc529037d0b1613388da847f08fc12741df8c6e24da025c4e7011d008e0ef804b008e008a152c2a500010ad631b863114210ab631b8854854f18dc47c420d841a08c2152ca371bdd0a56318885684ef177c4784265892e146208fc277023d01e603c8df2848b37bc72882438b52394a11dc631127108e625b84710645089e2b488d0844318dc4e34201896e12d444241f380de3a820f7c9bd12ce176c4b1411f8932047a0f1c1e10559076e31888fa82870b740f08142839718dc50341bd8b123b920c4c27105aa22ba0c2c331030905ee1fd8126816312140584155811a049a0a1cd0310da346209bc0dd0035004e0098642826312f42754103933a17f43e48004813718c4504409799c2) (ReplayFast.packedGroup 6 0x32f2056c34f04e20cc425b84d902ea0e1c1188233011a160c0c2867b1cda067436f80ad18a231bc20689f0815b3404567823e812f09f440f834706fd025601a804d112e009c0098315054e06bc1bc40138026072a026c2b5006b0b3413e8027009a00d417d8cc107fe292c07d821f02660c8419282950172074c28180e1000219fc274867902b601f44874035804e292c01a408f92b23bc201ac027009a0c5462f82cd04fa0cf40ed827119820ffc07d821f06420c940d781d3049e000401a84e9090233d2026c02700260252013c63b009a025c41e84e703ca023c1d380ad062e2234013847b135d013627381e5011e0c5c446877912d20e9c4da80ad0099025e27381e5011e004c4e189b5015a05bc1838317111a1de44958921025e025c013412f911a25a4026c9bf009a26ba056c4e7011e07940b78307062e223400989c3038e06e4495883c812f11e44d7404d87da08e2025c32f0315011619980968027139c025801303ca25ac15a40138c6e012c1608379008a0ab40098349056a013419f80ad11aa268a08cc357055d02b60dc84b70159025e12f8118808b18dc025804d008a057419f82b4808b012c160843906f217f44d1809704a20a9c0d78044812f012c4d182c106f2025c15381af04d9025e13e804b12aa268c02682b5067e10e42fe8a45012e0dfc40f81d303c217d46a9411983a6082430b835504e20b443548621050d02b623482ca809f0c243ba404d8442012e025804d12d60134160804f08d20ffc19084b7037202b419182cb067a04bc0ed811307bd045e1738138809f012c08b82c100960134027843902320cf2027c11711c60c2c1ae8321035e0ebc0ed404d8096013419d89cd041e096a026c04b00260b040268469149607741ca820103be013c1ac8113045e1a2c322863112f20a3c4b942018582012c009804d149611a40ee83950402044c31882e7045a0f24438422d85ce18c4089804b0582292c2348359045e256c34580e10c8a0e04147889884030b040258013009a292c23481dd09aa0e2c161838307da18c447241dd94960ffc0098251057a0c841928377096e06e427580e1059a19fc10f867903a6056c67581f919d22d1467b404d8096292c025804d022f317c14a404d809a0a5205cc4ef035e00041a081d3009d01360258377059a0b0421c832106460cf405c81db035e013413c40b980960c8c19281d3087217f419e809703d602e41a382788173012c172835f06ee10e4276890f01720e846c58d811a923564155816302d607e45e1404f8c622322026c359022d012e02587790c76012c16084d5009e119c446804d107a06e4013c3ff004e26ba027c04b009a0b0444684d508720b6c4d7804f07fe009e01383ed1369009e264857b0c4a178c25b8299074613c438e867d0b8a17243eb854b004d013e4d782c1111a012c02684c9053210e427781c707fe05bc0278307136a17f40d080b903b906862fa898e81733abc1fc80730341013602582c108720804266857b0c4a175c23989bf111a100c4b4822d0806012c266857b0c4a0ffc16084d502e6175c27780b901ce0a7c37f87070d0a163c04683d907b601341e38a9d0da1071e0d781c68173094405c42cb822a0b4a160c89705810abe13182ae8583139c660808e851f13541f683a106960a3a094c12910d504be060812e857b02f4243827380d2034a12dc3ff0afe0bdc530422b9d320c4c115424f8662201a114c35505fd087e07d821e83cb08843b3401384fa004a008c3fd002106ee18d89d3134e17c4254418b8412097c0c541b583fe30120c5c27105a21ada094c1d310f1030e0e98d82817302e445f81af10e902e60da81bb10b501462048432809f131c34b8941018604a425180b90452062c0f2801b009e020c02842258bea21fa108c27105aa096a0e3c8dd037621a20d9c08b00ca02fc02c8ca3003502ae1c980ab1e31066e0df8e95059d043e2c9864e815b02b43bc84e7011e02ee13e83f5002502b613e801307ea0882045c21101760f2c04c808a8157156c22c409b9d560af204aca4b0135004e009888105b9019606980d10077020402c4013860a0b7400981b30076292c14a403b83660ab2009c2dd060a33040ef801314960a5419084b7121e11f417284d90dbe0fb416040358c622802009c1df19820ab4009847d0559004e00986230569004e1ac84d902ea0ce415a8379099a0b2c64a8629096e082419a85710bae00ec0718065006a19ec33f867d1cda1c0c38e86df033a066c7628095083213c405580ad021e0e3c249840507e2093c13987d1002500ee4f5824b13fd00d619a820906b205d407180650cf61a0433f8e6d0d561c0c0ce819b1d8a025420c80ab015a043c2498405049e136c13981c70dca004c01d803504490c6604183e4860b0b7412882a71496076a16ec2dd04410bfe104825f19e50bde2d0854b0b9108ee0688b0101a9077e49381df11020bda0efc23b03be18c431b89251496248a11dc1df0c76247a0efc25103be209c1c38683198208ec525838905fe12dc318847d126225340888357051e0fb44a142ff8c6221c211dc1b3037221620efc1df0ef218ec11d41df8c76077a17bc63b127506f613181bc85c3144c404425184a20b841bd832285c3094431d896885bb139c3bc808e85b7119c4d442d78bea266a128c2d7068a))) (q (ReplayFast.packedGroup 6 0x69a03ec07d0063008c01881a680fb0d7474b80bf025e02fc1ae8e97118223ec177837706ba3a5c05f83fd0376007c0c7898b07fa0d7474b8c8d11c625941938c1d08be06ac16680e103aa24544ee81d300fa31dc09d8bca83ab044c4ad8157123a0c0433b81d30509063e1bb82f306ba3a5c05f8856825f0d7474c88ac817f0ddc17980bf07fa06ec068875b01a502fe177837705e6087c097818f017e0752124cdf90b4e37ea0ddc0bf04e609220c7c82f07fa1bc442885dd07fa1bc41ae8e971096063c42483a1187206ec41081d3055d084e261802283ab30e444788c1059a07542008c1d12ca117c0c7824f01c2096447a88b511de239c0e9821284b3177407084bd035609641f1867f0e02245a127c8cb12f6260c4ba81ab022601f41d08ca7049e2f32109c07d0742322409d8bd483ab18bc60e8989140e23e422f80e1022606ac1c2403186ee0bcc0f282ef06ee02b410f84bd066e0b3415580e1026219fc34286bd0e821774018828b03aa062c0e8857104250306060830b11c504be10f8377051e04bc11782ef0c3e09a42f6817f05e604240718c8105570d840d58375061606e4060c3610182121c15b8454825f0a3c177861f06ee17b410f817f05e604244608c39025e0aac0708c8103560ff445a8965088d0aae30f85ed0556038c4bf42ab990206ac465412f91820a3c10f82ef0c3e04bc0d5860300090a3e1bb82f303ca0ff42608cb709f9087e0a5821f0c5e22aa10fc14b05de21e41558401029630e4177821f098232cc147413d827a0212147c61f0bba04a4452828f031e0abe6c48d83055b0b8477842ab8296077a124c37705e60bbc67c80bf04910aa61b08c4284930d8412442a788ee275a14fc001145a301214cc8610362220a14acc910302308a130c43b087a338a127c13d1de508f608989c282ef05dc0db81ab11b501d603a89f68447243411183c107662ff2111cbf5077638720d2c49b1e35048600381ee823713041b58127094631d2072c483111600ac45140b785ce256a03ac0e5115627fc03a80b710aa02f6071805c816f01d40d68121131202dc4d182f105d2159c68c407591f20d4c05e402b80ea046c4c4802b1155046e21c836704fa0394003880a81cb225c072407580ea22ac08d880f01be017447c411b86ce025203ac0bd01ca01d41b181a5115501d60728075134622ac16c813f08de27fc2fa84390bfa0d9c26582f906e6385a072c633142102f6011824e80eb01d40118633047901d61b3807506c622ac0d2809480eb230421c89a30c6622ac4aa8a110bfa131440d8e8b123602341958261044603944c4805b017a361c03a89550bea167408d426b89c2120c1544267804618bc0d341a18342270a092cd45024a18e44d7412586f604942d182670c5e09aa133c8c1024a168c2ce856704cd018e031830c84cf099c6fd428f913e0e8444d4125824a0dec460862f12ad049631c88c1127503ce09280f3081509e6270803684ef14cc29c85c884db26147784243985632641f981810441050e12182450b5e398a09bc15f026d004e00981428047004c01141038026040a134c0130cdd096e00988fc84a3004c37c424f802618aa11fc013133908f60098a0a8473004c4534233802627d2118c013134108be00989fa845b004c4894225802623ca110c013114108460098a048383004c0e0420f802620b2100c01313010796009885283bf004c45441dd8026253a0edc0131291072e0098976838f004c4f041b9802623da0d7c0131419069e0098a0e8317004c48c41858026278a0bbc88b0362219205cc0b9025718cc44640b9836e04aa04ac095017104ae0d588dc820332a41d58d2281f738d41fc8cd881770c1c33340b1802604aa01ec361034e06ca003c013000e00f40118633140500f6003803d0c72281c2008176807b04e4003c013025603ec0038639132a0bf405d8185007a18cc05840bb915618cc01e88ac800f03ec4ca85fd1182001c05d85a31d5e16744af81b9124d02ee4c4803d017503ee31c80fb0c6604040c581c7035e0ff467d41c78802071c0bb88fa838f10040d6812102ee100467d8a00831722ac20088ad02ef00dc4c8848502b505be0398742820321e44c488cb132206b44bd845f090a25d44bf83a108060404493818f04d23432080c1ad09ba0d44080860b02ee1a2a07dc63901f504e63198a0881f718cc09c80fa8163138c4ca8401016226941088a0081f7284407d891c827304e40b7818b0c7226220dcc97512f617d42c488e88317062c0098023090a15120c5c18b0c7206be50388f913fe08f4455418b8026008c4ca82fd0c72061650389a313fe0844455416f827218e448d41398026008c57e803d1322121409c415b8af602441328145024d04e64828917116a244411e886a825f04bc46285db119104be2ee827681ff004c07f40bb8c66262a04ac633012902e64e48639142102b60098986813b004c4a9409780261f3a04ac62f138d013600989ee806b15441634027844a2292009c027017600d40098348806b004c01380bb14960c8a009c01306ee009a009c2cd006a004c01382b5067e0ab4660814d099a0de41bf86290662140c07081d30bae1cf2009c035009a225c01382f300260c544b5833f04fa02541ba8313069a0a9c1bc834f070e078404b80ad0c4e00340058083013a) (q (ReplayFast.packedGroup 6 0x8ca017c03701620bd4009808302be05ac0b2818d007600bc0288d7500f2159c6ca83ff086602fc204861700ca03340d98103012e012c09e804d016e3902025c23f045a0804112804b03b901460b2816b0102079c3c5835d02aa014418c40798b2201e42c88d05011602ac09982a501920f3c24380c7018604f414a8220818f32ec60f8da31abe10f410d822c818703fc0f8813d18d6309c10e822c815737ac6e281f11b0500ee01b80b105ea004c2c88023010205ac17082ad0c820ec403c803b0117032c06282a500be04cc6f581f11b8900ee058801305ea164401182e10c820ab4682816b00f200dc2278081076206340af8165007614f421085cf01ba022c063823f044207740f082948077031c121822d04020434061403781620bd40098591004602040af816b02ca02ac01d803701de047c170810b1d5a0542085c2e10c02047422c40ef8bda09a46fe810b1b4d00de2c88023055a03bc1348105006e060a077c407086500de2b38591004617b4134817f01de04340c285bf0e1a00dc0c54185875a38ea0bfcd9f1b9a07c46fa403b82fe00ea0c1cd7d1bca07c46e0411f880e047c218417f8162057c0b2840b06120c441ba411f892e047a0b8cdbd1bc607c46bc4009878a00220aec3c3001105661f7800882af11d400441438782002209ec46b001104ee1de8008826f0eec004413387720022092c3b7001104361da800881d70ecc00440c781d6031a084c367000d04162998ed081fb0ccc11340f38c6627ca007c00f102903be1df800881d7098466f84411cbd038e1ff83fd01bf099c0d740c799aa38fc21f8e468183050c124824480d301a409e401786ee3a5c3118342801f003c00b8084805300a410640bd88de0bac0ac40bb8c7208f446e407580ea26ea05bc3a1001101ae0d580e106ae04441cb8a4c808311bc1584037838a00dc60d8219185d00de10b821b1b0900ae13b839c804b0094015830b09fd00ae01280c1026d009646080b0803f088c004c06b135e00240208009020a0d7c063813300c500260c2801f097e00241fe8f04803f002406f837b017500260158a4b030a00241d28537003e031c05e8025006e04244ac855f18fd009601580250309017607080b68057037c01580bd1136038c098818313aa0b9c07088e7030a01ac02e8359111e256c4ee40e3803e25d206fc0c7109102ee01580bd1136037c4f4401f830a1a0c00f80ba81bf09744eb402b81be00ac1bd88e68057061406f80090bae19fc381867b1cda031c05e889b0056188c42489d7054e038c25d841909223b14075402b805625d2075c6831331037e07580df030903ae07780eb005602f444d88e713d225d44eb83370d06103c4cc40ef81d619fc33c818509c603bc27d84fd097e117c0c281c3021a031c05e889b091204cc4cc82df02ae038c4eb40ef87fa0612075c185018e211c075807f0c5e2112075c0c7102619ec73680ee805700ac0c280eb04fa031c05e80f3006e04242b38c7e81e7223c0c240eb830a037c07540ef830a031c04d883f0dbe208a075c18504fa031c05e8109006e03ac30f85ed0bba3202075c0eb06b63a5c4f440eb81d6266413880bd11360cc413e867f0d7a061406382d5031203bc01b812513a903be0758999030a19ec3628a4b07f601fc37888e506ca2772075c9990cfe1af406380bd1136177407e8848818f22040638315020a0614135888f01d617b411b85671a7103ae0c2837705e603bc05d80eb020903be0c8818481d70d7c27180eb1321037e447802a817b33044d7806b8c7201ac2f0802b04f2279a035c0230c66071a012c88f004a02ea02ec943013626b201bc0df11c201aa015c9df006e2124015889b01de26bc02e88e706a6061202ec63300ba02f44f480e113ae188c4ba40ef8056226c4ef8037109211bc020818501de25d4070833105ce03cc473811312b60ac41c283010cee27a435d812585120022079c037109203bc4ba82e70056226c07089df08de01040c2837b038604ec4f440ef80821a0c05d4041806e061408283fd1e0a010427e4037806e031e0778105018d03be0c2807f06f632c44f340c798be02ea01bc0f313d226bc01580ef0176001c06386a5030a00dc200815a81e718cc4d740ef935e061408284e3024a03cc4f3402b830a05fc4ef80ef020a235c27189af024a00ac079c0370bc103be05d8185098a277c07789af11ae198408288e701be351c4248031128a0bb449f40ef912e1782067c8d90356221a05dc5fd000a277c2fa8998802708ac19d88e3013a0cec0ae823106760dd41bb82f5059a238c522815d06260c4401181df037202b4009804d034e0cdc25e82710bba1cfc0578c55045e084424080f303d202ec62c8c5b05c217343048c5c81770c4c06780ef188e02ea077c08d005203bc06f8803030d04ee0868384825f04bc4c4413786ba0eba06ec081026d026e1ae837706ea0c2404d83fd06d606cc27e84a102c605a406e409b86ba00c4031407d8c5e23ea018c35d05de01f401888c11d2e317c74c8c3906ee0dd415c82bb05660c2c12a82530552154c1b584a1092e13840c781a3013605c40ec8401183a07540848427027615940dd41d581ba0e7c244839b086906ee11181051a09068e2858a74831f0b84376412f8bba177c4fe40c180fa0d74060883903460afc22a40bf8046) (ReplayFast.packedGroup 6 0xc403180a10911047e72a8e3101d6391208ec079003d01c66b5807101a500be06f80ad005d004e071803080230044009405580aa004a028c0510025024e0498012803b0074009411b8d86004a059c0b30025026e04d8012823332cc00941118236004a086c1a500250396072801282170dac0094103874a004a07ec995002503d66c3801281d31bc400940df89c2004a05fc47f002502c62428012815b120c00940a1897e004a04ec4e3002501ae1fd801280c713ec009404d89ea004a025c4c5002501162608012806313f4009402f9916004a012c0f500250066626801381be02c40098881005e011408180310162004c017804503be08c401281b9017e22040f2811104b600642c3804d072e3b14344868d0d1619f435786c902fa023418f810b013a02bc0f0824d03c5011619c80a0805f00c40c580b100262204118801907ea027462881e104be03a46804013806200940dc825b02ea08c405880bf07fe02b4138802f03be12f403581e506ee004c166818b12ca074c02585dd0666185c143821501f900be0568031004a06e40ba8231016202fc0a5809d005e004c022818a805f00c408c4019806202fc01780b107fe171c2e28119023a0fd404e886d00c60064074ccc10205018e058806303ca04641288231004a06e42b880a901d2047c2eb8cc103be040c19b84bd0b760432074c23103ca046405883f5013a07840318313004a06e4088829103e6330c652825f020603a40c5411f87ea02740f081e513f207440a98a6901aa040c03d810d040a1a8c345411d86ee02c208cc30d016100be01880250372096c0ba823101620ffc2e285710b8e02fc30b888106ee004c056802f0316034c06a833304e2205c046804503a602741fb835d040d045e17b85c4806302c434180b106b600c404e80ad1d32317c0ef80bf03ca040c098867b009a39b408b410383ca077c0128102822f009436f81b8819f0ffc2e480d301aa0f4c0674025822e00940584117872202c2024cefd0087010c024407d80fa23e201ac5650c9e00d2024c04901a904361ab819682170cec1058a1d06ba072475a4103835606e2080c4df0356044434c8ec4804b009404e8267035e29140f5818b04be040207bcc73024d038607080f68203012c0c581d3015903fe7178e4301d6394207dc023012903de07d8e26804703dc01140fb9c72049460340f584ca0daa070c0e101d604dc5fb40e19c3e050c5ff401181c2225c66089c90c5e0042070c639002303845038401002204fc265848909f90386008813f061e270c09c8a070802004409f8296819f171c0b7801e80230034503840104ea028c06a81670021016e06781b1036e218a02ac4c500b501060d5811309ba11bc02a80e105ce010408b83010cee180c13f40ef887226d405b8159020203ea06ec195029e1a440e04097812e38ec60481251c5103367288143181d032e3ce829d130a159204bc0971c4204dc5fc40978286025a045c08b140d0326196832b10d5029e343812a80ff1d8414c40299a5e347c0758d26803b15fc052817b06d50036006881906a60792006c00d107a0074410814d01e9007600680c703ca0074413802907fa225c406807f10aa15ec3bc882f00ae0ca4427407f801a0f9a014c00d107a06b444b880c803b003441e8897101a06b400e8779105e0b8c1a8884a803b003441e8897101a06b442a824b109500360658827001a20840f2801d10aa0fec01488350d0620bc4b2825f019100a60f2801d10aa032c413884b00fe2064057800d104204d4428819f0d1a1abc114401d909601fc40c800d014e2082006c07f1032032c19d81e503260ff405280d504760344033801d019a003401440cd83ca0ff405280d110860352065c09b03c9029e2d181e5014e20340b984c107fa026c1bb8cb30b3a209c1f482cd10a204641ac80af037a08241318b47106a1ab46f886830b620734417407f83ca01fc18140c983a6012a063c0f51079030e5fd80eb180502ae7158e3d024a302a04bcc0101d63022042c2c90109022e2fa89a28097012c6ae808b17a204ec0ae8d5f012e3562045c04b1aba022c6ac813300020ffc06f804b1aba022c6ac81330185024e2708780811704742a78d5e810b1494163404b9abe022c6ac80ab17a2012c049800101d6355c0828043090a11fc02f80670109024e02584010acd012e04980ab17a2022c6ac800101d6355c063856700960322063c0ab17a2022c6ac800101d6355c77a8d6503da321c08280c71aaa0a74140820f0902080405b81ca818f022c6ac80c71aae03ac0498000818f04fc245848d0846031c00080c981562f447948d430086022c6ac8f15010a152c0338d6304ae311438f824703b5031e0f68c87039e2bc41e68449195e050467540ab818e02ac000808b1ab204946ab83d103da008c60c8c8719d606041e783ff1b22358411a81af047215cc43540c78156030e1fe80008157022c09b8d5881170eb45e8808b01560002045c56708020eb4045800117a202ae0a180979e2e355a045c567054216f46b18c451d4e350c12b8247013901e66ba836d01a501766088e55026e391202ac1ab00b90146241810880970154017403b993206046154037805e05ac60e402f805e0bcc058402f82d6008c058801305ea164401b802f0bda09a401d8e5d048205fa01dc157027a)))) (q (q (ReplayFast.packedGroup 6 0x741e98efd028a0e74081803f0a0e1654012812f020d0096071802a803b0054071816b01aa027c05282f503ae02b4146800d0162007403c8021005a15ec2f68603012d00760718567003e14940b8401581c605ac06a809f014a02c400a86cb19fa00b200ac0e302d60354056801507a600742b3811c803b0054071816b01aa0f4c00680ad0af60094038804b004e007405b8d7303fe2fca012c0e302d602b408e401581c605ac06a809f02d209d404680b1015a00b477e800b002a033c007c0ad021202c40078074802b038c0b580d5013e02c41ce80150942042a00ac50901c605ac06980d502c627940d9805900e6045c00a400d81c60e3401280e3015a01e4071800d01aa050c075838d027e014c04b8055178200e40df84150dc219b402b8163178a0364076827d0506051c5ea40579782038c06980d5027e05b45f7806f0336035c02c405581c600341c68053012e050c07581690c222fba029c00d028603ac5e6838d0096038c00f80ad06de107c010805302d2182c5f74053816202b402980551102023a02ac567034215ec17882ac80a7038c06a816d06ee01840d0400d815a05ac00b805306ee159c0758deb0b6e0032029c16704ea02b400b808302c205ac075857b0af215fc1bb8cfd00a602c4056803504da193c06580070242068472640539bd6360c0fe8e10809b0134075814317dd01365f681371c09012e02580eb02862f9a025cbe5026e377a005c5b1001500fe02580e3007e03040698715003e038c01f80c10b46010c741839c8097013402580e3007e03fc34e80c0809b012c082804d0b6e37e2026c0e31ca1012e2d880e3009604142d98dee8097038c01f80c1009616d46f180eb0d3a37aa025c03f0b66004201fc5a30acd00b607180248013038c004400b805a002c07180e100120122016c0e30016303c72881371c85002e071802d019a002a016c0e31d4e153c005802d028637240fa85650a6a0002016c087177a1c542e28566801700fc753800b1b9e07e46fc400b809600b403b862d0e1a002c77e8093079a03a2025cea7007e38bc6df826f0a6a07d46bd402d974e2dd4299802c807f2fdc60780450a6628e403b862d0e1a037c005839d017e024c1e6804c802f038c03c400d802e159c0064023815600860618143026e388a00bc0e30012010c6398017073900360718013004202b403c8029003e00340b38161018a03d4085806509421c5c2fe808b00a5008607180090026122408c8213012900460718dee801b038c06880670012003402580551b223a2c031803f01ee0082006c0e3001200340418110801b003400889c6804317b4097811e802f038c08680b30a7a03ea00ac56701c600247418013002e007c29e80450046046404a848901c6007c29e80090082141c2858013002a008462f812f0116399a020c6cb0a6a007a013c1391385007607989b4802f007400b8df8803b005c2d68e62802f16942d98dfa802b02b42fc4011836e22aa007c0e513820fac4c44009806202c4004801701d2003c4f680e9006202c404e80a100c6134c004800d001e23d40088377059a026c22f88a512a228240d580af06b20674344867d02fa04c4046898301aa1a0c03d8101133d003e07480310162027400788ef01d200c40588009001a044c00780150d060d6c1ba8e99064e010200ac0e9006202c404e800900d201e42fe82d719ae03a401880b1013a00240348cdd026e03ac074803101620274004806901360ddc6718cd3179200542b3400f81d200c4058809d001201a40068079016e003c0898ca7035600742fe8cd71982009a00ec0e9006201e4058809d001201a4341835b06ea3a6419d8965025232d2007c031016e03a4058809d001201a40068079001e3a641ad805a801f00c405b80e9016202740048069013601e400e800d00b61a0c02b8cc7029205045f3800f1925016e2fe88d3022a17d466b405786b6323402b401d806202dc07480b1013a002404d80791a1a01f400e8057916a097c45e400981d2015c00480bc80af01fc01880b10142018c048800d06e603a402b809d00f202d402d8177017a0564053407f80fe00c405880a100c6024400680e900ae027422f89c7017603ba053cd230356223203fc0e900ae270a004c0e900ae270c053803100fe10941c6810d014205e40748057139202c404e807908be26d405c80b71a56188469483d301aa034403d80a903321a343798008814f00c405880c680ff00c40748057139202c406380e900ae270c0748057136a0434050803102f202c4074809d00f202dc03f80b91a4501fe01880b70226043408d808d016615c4050817900c6128407480570162027403c807f194e347405381430bae2f3406d8434817b015c01880b1013a237203fc1ab111a00c4050810d02f10056021803101f23c5400a851104760f4c08b405b80b602dc03f4057806202c404e800d0c66015c0d881b711f60dcc4344057806202c4006809d05d618cc31c8079019202f45038a0911ea053448b835112a215ec02b40bd8c6618e401880b1001a028403180b71a4602f447c88fb012315ec0d48090817b0bac68b81131462329c34584510cf2001405e8603028634ac2128d1c819302c407988ef029a188c1b980c9008327b444f897b0082003205ac9b5036223ba034c09b016a01a4069409d813a) (q (ReplayFast.packedGroup 4 0x38ca005c0e3015a047405880150006038c069802d0a0e16543734003801e0054005800d0162009c0168de31c12011405680b1005a00ac0b0808302ce038c01a84a1094e1c5c2e485c700060c744b082c68007038c13d844b06c20e7c001803983fa017a01ac0e300c500ae056802a805b038c021839c8057038c08e40278a12141c007800b002a003407180ad004e14e42e185a1034600f2013cde31c12038c53c81fd1af100661b48e08801f00541bb800d016202b40718049001e059c0b080350a621e7429a801b0042014400c88cf009d00860f78d7d1c1607f46f2401b84260a4a007c0e3015a01c40588049002a0034025804d003600d4020800e8037038c0588049001a02b4038804b002a013406a80d3011204b4091801b008e003e10181fd17a5002e2b3801506ee005405880e300421b2c021863f18e6009406a80d300160234051809900c2003c0b68a2113a203c2012c0b101c6010c639863f0d9602b40b3806d04ea0a74084803f131226cc44580751382039c05b8c9a804303f41518015001a02b409f80e30042059c0b080851bc600a401280c51b22382470e803b06d2221c05b8882804b38246678c6306d2065416280dc804302b4071801f0a4a07ea00ec5fd00410056071816b01aa034c05880a5013e005417a82f303ae) (ReplayFast.packedGroup 3 0x2a00ac0e3015a007c00788cf0045003e07180ad00f202c40078603012e012402e400f816202b4035800f130a0ea4136801f028a0352007c0b100d601140ad8062801b06d46f7400980121222005ce57182604dc72340059c2638240758e108007038c05680b1001a0054001800b00920ddc00781670482043c002829b0341001607180491c1a00646f38369000900661bb80190a9a370c0fb8de680331594778853500361e74010400f802a038c056800b00e202c40248003009a182c00e400b80060054058800b0102003c3658ed10a0e3c64019400f815a005c00a83770006003405680e31bc600a400c85fd0342))) (q (ReplayFast.packedGroup 2 0x5c0628153002200e4002400b8136004c00380e300060ddc17a82f3006e159c0698c5712ca338414f400781c600c4005816b06ee020c040816702c209d400180e3016202b408581110942056c02c871713ca17f42f680070242068472d400b81c602b403c80e301aa027c05880ad002a01241ce81a3001e) (q (ReplayFast.packedGroup 1 0x42a000c0130012000400385668003038c00180ad00f202c4002801f0d9600340004005805e002c00380e30026000c086816b0ace009402283d707aa) (ReplayFast.packedGroup 0 0x101be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20982 : (runProg 6 (evenMask 217) (s20982,get4 s20982 0) p20982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h52 h60 h63 h64 h72 h80 h88 h100 h102 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4904,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1003 20),(R (R Z5852 u63 63) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u72 Z2076 72),Z6853,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7680 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z172 72),(R Z5138 u100 100),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1323,(R Z6148 u52 52),Z1323,Z1323⟩,⟨Z2272,(R Z7199 u80 80),Z2272,Z2272⟩,Z3455⟩,⟨⟨Z500,(R Z5433 u100 100),Z500,Z500⟩,⟨(R u29 Z1473 29),Z6370,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R (R Z7411 u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩,⟨⟨Z682,Z5638,Z682,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6582,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2777 102),Z7532,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4965 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,(R Z5982 u88 88),Z1117,Z1117⟩,⟨Z2170,Z6956,Z2170,Z2170⟩,⟨(R u64 Z3169 64),Z7738,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u72 Z287 72),Z5178,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1359,(R Z6210 u52 52),Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z7285,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩,⟨⟨Z539,(R Z5511 u100 100),Z539,Z539⟩,⟨(R u93 Z1497 93),(R Z6426 u52 52),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z7451 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3765⟩,⟨⟨(R Z771 u80 80),(R (R Z5701 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1770,Z6634,Z1770,Z1770⟩,⟨(R (R Z2839 u103 103) u127 127),Z7550,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5014 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z6022,Z1154,Z1154⟩,⟨Z2209,(R Z7080 u80 80),Z2209,Z2209⟩,⟨Z3323,Z7780,Z3323,Z3323⟩⟩,⟨⟨(R u72 Z334 72),(R Z5237 u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1407,(R Z6272 u52 52),Z1407,Z1407⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7318,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3569⟩,⟨⟨Z566,(R Z5547 u100 100),Z566,Z566⟩,⟨(R u93 Z1531 93),(R (R Z6472 u52 52) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),(R Z7486 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3879⟩,⟨⟨(R Z802 u8 8),Z5739,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1831,Z6755,Z1831,Z1831⟩,⟨(R (R Z2888 u88 88) u128 128),Z7594,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5065 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,Z6106,Z1203,Z1203⟩,⟨Z2244,(R Z7116 u88 88),Z2244,Z2244⟩,⟨Z3385,Z7825,Z3385,Z3385⟩⟩,⟨⟨Z471,(R Z5270 u100 100),Z471,Z471⟩,⟨(R u20 Z1424 20),(R Z6322 u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2409 109),(R Z7383 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3637⟩,⟨⟨Z600,(R Z5598 u100 100),Z600,Z600⟩,⟨(R u93 Z1590 93),Z6516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7507 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R Z4160 u103 103)⟩,⟨⟨(R u20 Z941 20),(R Z5781 u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1983,(R Z6812 u52 52),Z1983,Z1983⟩,⟨Z2965,(R Z7644 u88 88),Z2965,Z2965⟩,(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4915,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R Z5862 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2116 109),Z6860,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7691 u52 52),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u65 Z221 65),Z5143,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z6162,Z1330,Z1330⟩,⟨(R (R Z2292 u100 100) u124 124),Z7206,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3462⟩,⟨⟨Z508,(R (R Z5463 u63 63) u127 127),Z508,Z508⟩,⟨(R u93 Z1485 93),Z6394,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R Z7421 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩,⟨⟨(R Z718 u80 80),(R (R Z5649 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2797,Z7536,Z2797,Z2797⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4981 u100 100),Z35,Z35⟩,⟨Z1127,Z5990,Z1127,Z1127⟩,⟨Z2178,(R Z6979 u88 88),Z2178,Z2178⟩,⟨(R Z3207 u128 128),Z7745,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z300,(R (R Z5186 u63 63) u127 127),Z300,Z300⟩,⟨Z1370,Z6242,Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R Z7299 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3530⟩,⟨⟨Z544,Z5521,Z544,Z544⟩,⟨(R u29 Z1501 29),Z6436,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R Z7456 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3823⟩,⟨⟨Z776,(R Z5711 u100 100),Z776,Z776⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6658 u52 52),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2844,(R Z7555 u52 52),Z2844,Z2844⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,Z6046,Z1169,Z1169⟩,⟨Z2219,Z7085,Z2219,Z2219⟩,⟨Z3337,Z7789,Z3337,Z3337⟩⟩,⟨⟨(R u72 Z386 72),Z5245,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1411,Z6286,Z1411,Z1411⟩,⟨(R u109 Z2361 109),(R Z7336 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3575⟩,⟨⟨Z570,(R Z5561 u103 103),Z570,Z570⟩,⟨(R u93 Z1535 93),(R Z6480 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),Z7492,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4106⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5752 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6777,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7607,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,(R (R Z4558 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5072 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1212 20),Z6118,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2249,(R Z7152 u52 52),Z2249,Z2249⟩,⟨Z3412,Z7844,Z3412,Z3412⟩⟩,⟨⟨Z481,(R Z5286 u103 103),Z481,Z481⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6334 u80 80),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u64 Z2452 64),(R Z7398 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3644⟩,⟨⟨Z607,(R (R Z5607 u63 63) u127 127),Z607,Z607⟩,⟨Z1623,Z6538,Z1623,Z1623⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z7513,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,Z4174⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5788 u63 63) u100 100) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1999,(R (R Z6823 u52 52) u88 88),Z1999,Z1999⟩,⟨(R Z2993 u124 124),(R Z7653 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4923,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R (R Z5871 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2151,(R Z6871 u52 52),Z2151,Z2151⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7699 u52 52),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5150 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1347,(R Z6186 u88 88),Z1347,Z1347⟩,⟨(R u45 Z2302 45),(R Z7221 u52 52),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3469⟩,⟨⟨Z518,(R (R Z5493 u63 63) u127 127),Z518,Z518⟩,⟨(R u93 Z1489 93),Z6410,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R (R Z7430 u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3722⟩,⟨⟨Z722,(R (R Z5664 u100 100) u103 103),Z722,Z722⟩,⟨(R Z1734 u38 38),(R Z6606 u52 52),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2812 u63 63),Z7541,(R Z2812 u63 63),(R Z2812 u63 63)⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4992 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),Z5998,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2185,(R Z7016 u52 52),Z2185,Z2185⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7756 u52 52),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R Z321 u8 8),Z5217,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1383,Z6250,Z1383,Z1383⟩,⟨(R u109 Z2326 109),Z7309,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3542⟩,⟨⟨Z555,Z5530,Z555,Z555⟩,⟨(R u29 Z1506 29),(R Z6456 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),(R Z7466 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3854⟩,⟨⟨Z783,(R Z5727 u103 103),Z783,Z783⟩,⟨(R Z1817 u103 103),(R Z6666 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u64 Z2854 64),(R (R Z7572 u52 52) u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5046 u63 63) u127 127),Z87,Z87⟩,⟨Z1193,Z6064,Z1193,Z1193⟩,⟨Z2225,(R Z7089 u52 52),Z2225,Z2225⟩,⟨Z3352,(R Z7803 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5252,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u20 Z1415 20),(R Z6300 u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2365 109),Z7359,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3593⟩,⟨⟨Z576,(R (R Z5576 u63 63) u127 127),Z576,Z576⟩,⟨(R u29 Z1555 29),Z6496,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),Z7498,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z883,(R Z5768 u100 100),Z883,Z883⟩,⟨(R u102 Z1963 102),(R Z6794 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2933 113),(R Z7619 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4633 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5113,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z6126,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2253,Z7168,Z2253,Z2253⟩,Z3424⟩,⟨⟨Z488,Z5296,Z488,Z488⟩,⟨Z1442,(R Z6354 u88 88),Z1442,Z1442⟩,⟨Z2457,(R Z7402 u80 80),Z2457,Z2457⟩,Z3651⟩,⟨⟨(R Z614 u80 80),(R Z5613 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1627,(R Z6548 u52 52),Z1627,Z1627⟩,⟨Z2734,Z7519,Z2734,Z2734⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2047,(R Z6833 u52 52),Z2047,Z2047⟩,⟨(R Z2998 u124 124),(R Z7663 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4936 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z5966,Z1108,Z1108⟩,⟨Z2159,(R Z6947 u88 88),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7719 u52 52),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R Z5155 u100 100),(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1355,Z6200,Z1355,Z1355⟩,⟨(R u109 Z2314 109),(R Z7251 u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3500⟩,⟨⟨Z533,(R (R Z5502 u63 63) u127 127),Z533,Z533⟩,⟨(R u93 Z1493 93),Z6418,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R Z7438 u52 52) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨Z746,(R (R (R Z5671 u63 63) u100 100) u127 127),Z746,Z746⟩,⟨(R u102 Z1755 102),Z6616,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2835 u127 127),(R Z7546 u52 52),(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5004 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,Z6012,Z1146,Z1146⟩,⟨Z2189,(R Z7068 u80 80),Z2189,Z2189⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7771,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u72 Z328 72),(R Z5227 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1395,Z6260,Z1395,Z1395⟩,⟨(R u45 Z2335 45),Z7313,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3563⟩,⟨⟨Z561,Z5540,Z561,Z561⟩,⟨(R u93 Z1527 93),(R Z6464 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R (R Z7476 u52 52) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩,⟨⟨Z790,Z5733,Z790,Z790⟩,⟨Z1823,Z6684,Z1823,Z1823⟩,⟨Z2867,(R Z7582 u52 52),Z2867,Z2867⟩,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5059,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z6074,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2239,Z7100,Z2239,Z2239⟩,⟨Z3376,Z7810,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z408 1),Z5262,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,(R Z6310 u80 80),Z1419,Z1419⟩,⟨(R u45 Z2386 45),Z7370,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3615⟩,⟨⟨Z590,(R Z5588 u100 100),Z590,Z590⟩,⟨(R u29 Z1567 29),Z6504,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),(R Z7503 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4136⟩,⟨⟨(R Z931 u84 84),(R Z5774 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u102 Z1973 102),Z6799,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u60 Z2947 60),(R Z7634 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩,Z4656⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5126 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z6138,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2259 60),(R (R Z7190 u80 80) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3434⟩,⟨⟨Z496,(R (R Z5309 u63 63) u127 127),Z496,Z496⟩,⟨(R Z1462 u124 124),Z6359,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7406 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3690⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5630 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6574,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u102 Z2772 102),(R Z7525 u52 52),(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R Z4222 u103 103)⟩,⟨⟨(R u20 Z995 20),Z5845,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z2056 u8 8) u38 38),Z6845,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7673 u52 52) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,(R (R Z4720 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4907,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1006 20),Z5855,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u45 Z2084 45),Z6854,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7683 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u72 Z178 72),(R Z5140 u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1327,Z6150,Z1327,Z1327⟩,⟨Z2275,(R Z7200 u80 80),Z2275,Z2275⟩,Z3456⟩,⟨⟨Z501,Z5436,Z501,Z501⟩,⟨(R u29 Z1477 29),(R Z6378 u52 52),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2499 49),(R Z7412 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3710⟩,⟨⟨Z694,(R (R Z5642 u63 63) u127 127),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6584,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2778,(R Z7533 u52 52),Z2778,Z2778⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4969 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z5984 u88 88),Z1119,Z1119⟩,⟨Z2173,(R Z6965 u52 52),Z2173,Z2173⟩,⟨Z3183,Z7739,Z3183,Z3183⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z5179,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1360,(R Z6212 u52 52),Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R Z7293 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3510⟩,⟨⟨Z541,Z5517,Z541,Z541⟩,⟨(R u93 Z1498 93),(R Z6428 u52 52),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),(R Z7453 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3816⟩,⟨⟨(R Z772 u80 80),(R (R Z5704 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1788,Z6636,Z1788,Z1788⟩,⟨Z2840,(R Z7552 u52 52),Z2840,Z2840⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5015 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z6024,Z1155,Z1155⟩,⟨Z2210,Z7082,Z2210,Z2210⟩,⟨Z3325,(R Z7782 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R Z352 u103 103),(R Z5239 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,Z6274,Z1408,Z1408⟩,⟨(R u109 Z2358 109),(R Z7320 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3570⟩,⟨⟨Z567,(R Z5549 u100 100),Z567,Z567⟩,⟨(R u93 Z1532 93),(R Z6474 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,(R Z7489 u88 88),Z2575,Z2575⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5742 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z6765,Z1833,Z1833⟩,⟨(R Z2889 u88 88),Z7595,(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5067,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1205,Z6108,Z1205,Z1205⟩,⟨(R u60 Z2245 60),(R Z7131 u52 52),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3386,(R Z7833 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z472,(R Z5271 u100 100),Z472,Z472⟩,⟨(R u60 Z1426 60),(R (R Z6326 u52 52) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2412 109),(R Z7386 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3639⟩,⟨⟨Z601,Z5601,Z601,Z601⟩,⟨(R u93 Z1591 93),Z6518,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7508 u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z4164⟩,⟨⟨Z962,(R (R (R Z5782 u63 63) u100 100) u127 127),Z962,Z962⟩,⟨Z1984,Z6815,Z1984,Z1984⟩,⟨Z2978,(R (R Z7646 u52 52) u88 88),Z2978,Z2978⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4917,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z5864,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z6861,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7694,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z244,Z5144,Z244,Z244⟩,⟨Z1333,Z6164,Z1333,Z1333⟩,⟨(R (R Z2293 u100 100) u124 124),Z7207,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3463⟩,⟨⟨Z511,(R Z5467 u100 100),Z511,Z511⟩,⟨(R u93 Z1486 93),(R Z6402 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R (R Z7424 u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩,⟨⟨(R Z719 u80 80),(R (R Z5652 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6594,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2803,Z7537,Z2803,Z2803⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4984,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z5992,Z1128,Z1128⟩,⟨Z2182,(R Z6995 u52 52),Z2182,Z2182⟩,⟨(R Z3208 u128 128),Z7746,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z314,(R (R Z5189 u63 63) u127 127),Z314,Z314⟩,⟨Z1380,Z6244,Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R Z7305 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3531⟩,⟨⟨Z545,(R Z5522 u100 100),Z545,Z545⟩,⟨(R u29 Z1502 29),Z6444,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R Z7458 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3824⟩,⟨⟨Z778,(R Z5712 u100 100),Z778,Z778⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6660 u52 52),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u64 Z2848 64),Z7559,(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,Z6050,Z1172,Z1172⟩,⟨Z2222,Z7086,Z2222,Z2222⟩,⟨Z3339,Z7792,Z3339,Z3339⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z5246 u63 63) u127 127),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1412,(R Z6294 u80 80),Z1412,Z1412⟩,⟨(R u109 Z2362 109),(R Z7340 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3578⟩,⟨⟨Z571,(R Z5562 u103 103),Z571,Z571⟩,⟨(R u93 Z1536 93),(R Z6482 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2602 113),Z7493,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4114⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5762 u100 100) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6779 u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u49 Z2895 49),(R Z7612 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5101 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1214 20),Z6120,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u60 Z2250 60),(R Z7158 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3413⟩,⟨⟨Z482,(R Z5287 u103 103),Z482,Z482⟩,⟨(R u60 Z1432 60),(R Z6336 u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2453,(R (R Z7399 u80 80) u88 88),Z2453,Z2453⟩,Z3645⟩,⟨⟨Z611,(R (R Z5609 u100 100) u103 103),Z611,Z611⟩,⟨(R u64 Z1624 64),Z6540,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2682 49),Z7514,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4176⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2030,(R Z6826 u88 88),Z2030,Z2030⟩,⟨(R Z2994 u124 124),(R (R Z7654 u52 52) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4927 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5956,Z1095,Z1095⟩,⟨Z2152,(R Z6872 u52 52),Z2152,Z2152⟩,⟨(R u60 Z3068 60),(R Z7706 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z5151 u100 100),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1348,Z6194,Z1348,Z1348⟩,⟨(R u45 Z2307 45),(R Z7229 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3472⟩,⟨⟨Z519,Z5494,Z519,Z519⟩,⟨(R u93 Z1490 93),Z6412,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R (R Z7432 u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩,⟨⟨Z724,(R Z5665 u100 100),Z724,Z724⟩,⟨(R Z1735 u38 38),(R Z6608 u52 52),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2817,Z7542,Z2817,Z2817⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4997,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R Z6006 u52 52),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2186,Z7029,Z2186,Z2186⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7757 u52 52),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R Z322 u8 8),Z5220,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1390,Z6252,Z1390,Z1390⟩,⟨(R u109 Z2328 109),Z7310,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3550⟩,⟨⟨Z557,(R (R Z5531 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 Z1507 29),(R Z6458 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2551 113),(R (R Z7468 u52 52) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3857⟩,⟨⟨Z784,(R Z5728 u103 103),Z784,Z784⟩,⟨Z1819,(R Z6668 u52 52),Z1819,Z1819⟩,⟨(R u64 Z2855 64),(R Z7575 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5050 u63 63) u127 127),Z88,Z88⟩,⟨(R Z1195 u88 88),Z6066,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2236,Z7091,Z2236,Z2236⟩,⟨Z3359,(R Z7804 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z5257 u63 63) u127 127),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1416,(R (R Z6302 u80 80) u88 88),Z1416,Z1416⟩,⟨Z2382,Z7360,Z2382,Z2382⟩,Z3594⟩,⟨⟨Z578,(R (R Z5580 u63 63) u127 127),Z578,Z578⟩,⟨(R u29 Z1556 29),Z6498,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2612 113),Z7499,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4124⟩,⟨⟨(R u20 Z894 20),(R Z5770 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u102 Z1969 102),Z6796,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2934 113),(R Z7620 u52 52),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R (R Z4646 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5114 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,Z6130,Z1278,Z1278⟩,⟨(R u60 Z2254 60),Z7174,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3427⟩,⟨⟨Z489,Z5298,Z489,Z489⟩,⟨Z1445,(R Z6355 u88 88),Z1445,Z1445⟩,⟨Z2466,(R Z7403 u80 80),Z2466,Z2466⟩,Z3656⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5615 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6550,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2749,Z7522,Z2749,Z2749⟩,Z4194⟩,⟨⟨(R u20 Z991 20),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z2053 u8 8) u38 38),Z6839,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨Z2999,(R (R Z7667 u52 52) u88 88),Z2999,Z2999⟩,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4956 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,Z5974,Z1111,Z1111⟩,⟨Z2160,Z6950,Z2160,Z2160⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7725,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1356,Z6202,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R Z7259 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3501⟩,⟨⟨Z534,(R (R Z5505 u63 63) u127 127),Z534,Z534⟩,⟨(R u93 Z1494 93),Z6420,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R Z7442 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨Z747,(R (R (R Z5686 u63 63) u103 103) u127 127),Z747,Z747⟩,⟨(R u102 Z1756 102),Z6618,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2836 u103 103),Z7547,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5007,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),Z6014,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2197,(R Z7069 u80 80),Z2197,Z2197⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7773,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u72 Z329 72),Z5233,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1396,Z6264,Z1396,Z1396⟩,⟨(R u45 Z2336 45),(R Z7314 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3564⟩,⟨⟨Z563,(R (R Z5541 u63 63) u127 127),Z563,Z563⟩,⟨(R u93 Z1528 93),(R Z6466 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),(R (R Z7477 u52 52) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3873⟩,⟨⟨Z793,Z5734,Z793,Z793⟩,⟨Z1825,Z6694,Z1825,Z1825⟩,⟨Z2869,Z7584,Z2869,Z2869⟩,(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5060,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R Z6078 u52 52),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2240,Z7104,Z2240,Z2240⟩,⟨Z3378,Z7815,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z434 65),Z5264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1421 20),(R Z6312 u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2393 45),(R Z7371 u52 52),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3620⟩,⟨⟨Z591,(R Z5590 u103 103),Z591,Z591⟩,⟨(R u93 Z1580 93),Z6508,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),(R Z7504 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4138⟩,⟨⟨(R Z932 u84 84),(R Z5775 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1974 102),Z6803,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u60 Z2958 60),(R (R Z7637 u52 52) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4666⟩⟩,⟨⟨⟨Z141,Z5127,Z141,Z141⟩,⟨(R u93 Z1293 93),Z6140,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2260,(R Z7191 u80 80),Z2260,Z2260⟩,Z3451⟩,⟨⟨Z497,(R (R Z5312 u63 63) u127 127),Z497,Z497⟩,⟨(R (R Z1463 u84 84) u124 124),Z6362,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7407 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3691⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1659,Z6576,Z1659,Z1659⟩,⟨(R u102 Z2774 102),Z7526,(R u102 Z2774 102),(R u102 Z2774 102)⟩,(R Z4224 u103 103)⟩,⟨⟨(R u20 Z997 20),(R (R Z5846 u63 63) u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u102 Z2070 102),Z6846,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7674 u52 52) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R (R Z4730 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4911 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u20 Z1013 20) u52 52),(R (R Z5856 u63 63) u127 127),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R u45 Z2089 45),(R Z6857 u52 52),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3055 60),Z7688,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z5141,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1328,Z6154,Z1328,Z1328⟩,⟨Z2281,Z7202,Z2281,Z2281⟩,Z3458⟩,⟨⟨Z504,(R (R Z5442 u63 63) u127 127),Z504,Z504⟩,⟨(R u29 Z1483 29),Z6382,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),(R (R Z7417 u52 52) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3713⟩,⟨⟨Z695,Z5645,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2780 102),Z7534,(R u102 Z2780 102),(R u102 Z2780 102)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4971 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1120,Z5986,Z1120,Z1120⟩,⟨Z2176,(R Z6973 u88 88),Z2176,Z2176⟩,⟨(R Z3205 u128 128),(R Z7742 u52 52),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R (R Z5182 u63 63) u127 127),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1368,Z6214,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R Z7294 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3527⟩,⟨⟨Z542,Z5519,Z542,Z542⟩,⟨(R u93 Z1499 93),Z6430,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z7454 u80 80),Z2522,Z2522⟩,Z3818⟩,⟨⟨(R Z773 u80 80),(R (R Z5707 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1789,(R Z6654 u52 52),Z1789,Z1789⟩,⟨(R u64 Z2842 64),(R Z7553 u52 52),(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5017 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z6030,Z1158,Z1158⟩,⟨Z2211,(R Z7083 u88 88),Z2211,Z2211⟩,⟨Z3333,(R Z7784 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u72 Z380 72),Z5240,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1409,Z6278,Z1409,Z1409⟩,⟨(R u109 Z2359 109),(R Z7332 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3572⟩,⟨⟨Z568,(R (R (R Z5550 u63 63) u100 100) u127 127),Z568,Z568⟩,⟨(R u93 Z1533 93),(R Z6478 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2587 49),Z7490,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3902⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5746 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1842 u52 52),Z6770,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7599 u52 52),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5069,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1206 20),(R Z6112 u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2247,(R Z7139 u52 52),Z2247,Z2247⟩,⟨Z3388,(R Z7835 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z475,(R Z5275 u100 100),Z475,Z475⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z6328 u52 52) u80 80),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2421 109),Z7390,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩,⟨⟨Z605,Z5603,Z605,Z605⟩,⟨(R u93 Z1593 93),Z6534,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z7509 u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,Z4168⟩,⟨⟨Z979,(R Z5784 u100 100),Z979,Z979⟩,⟨Z1987,(R Z6819 u88 88),Z1987,Z1987⟩,⟨Z2989,(R Z7649 u88 88),Z2989,Z2989⟩,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4920 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R (R Z5865 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,(R Z6863 u52 52),Z2136,Z2136⟩,⟨(R u60 Z3062 60),Z7695,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z247,(R (R Z5147 u63 63) u127 127),Z247,Z247⟩,⟨Z1335,(R Z6174 u80 80),Z1335,Z1335⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7209 u52 52),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3464⟩,⟨⟨Z512,(R Z5469 u100 100),Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z6404 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),(R (R Z7425 u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩,⟨⟨(R Z720 u80 80),Z5658,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1712,Z6596,Z1712,Z1712⟩,⟨(R Z2809 u63 63),Z7539,(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1139,Z5994,Z1139,Z1139⟩,⟨Z2183,(R Z7003 u52 52),Z2183,Z2183⟩,⟨Z3209,(R Z7748 u52 52),Z3209,Z3209⟩⟩,⟨⟨Z317,(R (R Z5192 u63 63) u127 127),Z317,Z317⟩,⟨Z1381,(R Z6246 u88 88),Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z7307,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3538⟩,⟨⟨Z546,(R Z5524 u103 103),Z546,Z546⟩,⟨(R u29 Z1503 29),(R Z6450 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R Z7459 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3825⟩,⟨⟨Z780,(R Z5715 u100 100),Z780,Z780⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6662 u52 52),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u64 Z2849 64),(R Z7567 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5036,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R Z6054 u88 88),Z1174,Z1174⟩,⟨Z2223,Z7087,Z2223,Z2223⟩,⟨Z3341,Z7794,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5248 u100 100),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1413,(R Z6298 u80 80),Z1413,Z1413⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7341 u88 88),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3589⟩,⟨⟨Z572,(R Z5564 u103 103),Z572,Z572⟩,⟨Z1553,(R Z6486 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2603 113),Z7494,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5763 u100 100) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1951 102),(R Z6784 u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2921 113),Z7615,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5105 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1219 20),(R Z6122 u88 88),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2251,(R Z7159 u52 52),Z2251,Z2251⟩,Z3417⟩,⟨⟨Z483,(R Z5290 u103 103),Z483,Z483⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6342 u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u64 Z2454 64),(R Z7400 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3647⟩,⟨⟨(R Z612 u80 80),(R Z5610 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u64 Z1625 64),Z6544,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2708 113),Z7515,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4182⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2035,Z6829,Z2035,Z2035⟩,⟨(R Z2995 u124 124),(R Z7655 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4929 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,Z5958,Z1099,Z1099⟩,⟨Z2156,Z6876,Z2156,Z2156⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7712 u52 52),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u72 Z275 72),(R Z5152 u100 100),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1353,Z6196,Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R (R Z7232 u52 52) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3495⟩,⟨⟨Z522,Z5497,Z522,Z522⟩,⟨(R u93 Z1491 93),Z6414,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),(R Z7434 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨Z729,(R Z5666 u100 100),Z729,Z729⟩,⟨Z1736,Z6610,Z1736,Z1736⟩,⟨Z2820,Z7543,Z2820,Z2820⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5001 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R Z6008 u52 52),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2187,Z7039,Z2187,Z2187⟩,⟨(R u64 Z3279 64),Z7769,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5221 u63 63) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1393,Z6256,Z1393,Z1393⟩,⟨(R u45 Z2330 45),Z7311,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3560⟩,⟨⟨Z559,Z5537,Z559,Z559⟩,⟨(R u29 Z1508 29),(R Z6460 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2552 113),(R Z7472 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩,⟨⟨Z787,(R (R (R Z5731 u63 63) u103 103) u127 127),Z787,Z787⟩,⟨Z1820,Z6678,Z1820,Z1820⟩,⟨Z2856,(R Z7576 u88 88),Z2856,Z2856⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5053 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),Z6068,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2237,Z7092,Z2237,Z2237⟩,⟨Z3372,(R Z7805 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z5258 u100 100),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u60 Z1417 60),(R (R Z6304 u80 80) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2383 45),(R Z7364 u52 52),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3613⟩,⟨⟨Z579,(R (R Z5583 u63 63) u127 127),Z579,Z579⟩,⟨(R u29 Z1564 29),Z6500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),(R Z7501 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4130⟩,⟨⟨Z908,(R Z5772 u100 100),Z908,Z908⟩,⟨(R u102 Z1971 102),Z6797,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2942,Z7625,Z2942,Z2942⟩,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5116,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z6134,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2256 60),Z7185,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3432⟩,⟨⟨Z491,(R (R Z5302 u63 63) u127 127),Z491,Z491⟩,⟨Z1451,(R Z6356 u88 88),Z1451,Z1451⟩,⟨(R Z2482 u128 128),(R Z7404 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3684⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6552,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2757 u38 38),Z7523,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z4212⟩,⟨⟨(R u20 Z992 20),Z5838,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z6842 u52 52),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u60 Z3009 60),(R Z7670 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R (R Z4718 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨Z2162,Z6951,Z2162,Z2162⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7735 u52 52),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z285 72),(R Z5170 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1357,Z6203,Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R Z7272 u52 52),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3503⟩,⟨⟨Z536,(R (R Z5508 u63 63) u127 127),Z536,Z536⟩,⟨(R u93 Z1495 93),Z6422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R Z7444 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨Z748,Z5693,Z748,Z748⟩,⟨(R Z1762 u100 100),(R Z6630 u52 52),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7548,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5011 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z6016,Z1148,Z1148⟩,⟨Z2198,(R (R Z7070 u80 80) u88 88),Z2198,Z2198⟩,⟨Z3317,Z7774,Z3317,Z3317⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5234 u63 63) u127 127),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1401,Z6266,Z1401,Z1401⟩,⟨(R u45 Z2339 45),Z7316,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3566⟩,⟨⟨Z564,(R (R Z5543 u100 100) u103 103),Z564,Z564⟩,⟨(R u93 Z1529 93),(R Z6468 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),(R Z7481 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩,⟨⟨(R Z798 u8 8),Z5736,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1827,Z6743,Z1827,Z1827⟩,⟨Z2872,(R Z7591 u52 52),Z2872,Z2872⟩,Z4528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5062,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,(R Z6080 u52 52),Z1200,Z1200⟩,⟨Z2241,Z7105,Z2241,Z2241⟩,⟨Z3382,(R Z7820 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z455,(R (R Z5267 u63 63) u127 127),Z455,Z455⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6316 u80 80),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2395 45),Z7375,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3632⟩,⟨⟨Z593,Z5593,Z593,Z593⟩,⟨(R u93 Z1581 93),(R Z6510 u52 52),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),(R Z7505 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4140⟩,⟨⟨(R Z933 u84 84),(R Z5777 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1975 102),Z6808,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u60 Z2959 60),(R Z7641 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4668⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5128 u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1307,Z6142,Z1307,Z1307⟩,⟨(R u60 Z2261 60),(R Z7192 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3452⟩,⟨⟨Z498,Z5418,Z498,Z498⟩,⟨(R (R Z1464 u84 84) u124 124),Z6366,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7408 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3696⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5633,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6578 u52 52),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2775,Z7528,Z2775,Z2775⟩,Z4232⟩,⟨⟨(R u20 Z1000 20),Z5848,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u102 (R u72 Z2071 72) 102),(R Z6850 u52 52),(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7675 u52 52) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4913 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1042,(R (R Z5859 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u109 Z2110 109),Z6858,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3056 60),Z7689,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u1 Z195 1),Z5142,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,Z6156,Z1329,Z1329⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7203 u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3460⟩,⟨⟨Z506,(R Z5444 u100 100),Z506,Z506⟩,⟨(R u93 Z1484 93),Z6386,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R Z7419 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩,⟨⟨Z696,(R (R Z5646 u63 63) u127 127),Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2787,Z7535,Z2787,Z2787⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4978 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,Z5988,Z1121,Z1121⟩,⟨Z2177,(R (R Z6976 u52 52) u88 88),Z2177,Z2177⟩,⟨(R Z3206 u128 128),Z7743,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u102 Z291 102),Z5185,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1369,Z6238,Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R Z7298 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨Z543,(R (R Z5520 u63 63) u127 127),Z543,Z543⟩,⟨Z1500,Z6434,Z1500,Z1500⟩,⟨(R u49 Z2528 49),(R (R Z7455 u52 52) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3821⟩,⟨⟨(R Z774 u80 80),(R (R Z5709 u100 100) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1791,(R Z6656 u52 52),Z1791,Z1791⟩,⟨Z2843,(R Z7554 u52 52),Z2843,Z2843⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5019 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z6036,Z1167,Z1167⟩,⟨Z2212,Z7084,Z2212,Z2212⟩,⟨Z3335,(R Z7785 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u72 Z383 72),Z5242,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1410,Z6280,Z1410,Z1410⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7334 u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3574⟩,⟨⟨Z569,(R Z5560 u103 103),Z569,Z569⟩,⟨(R u93 Z1534 93),(R Z6479 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2589 49),Z7491,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4070⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5749 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1871,Z6776,Z1871,Z1871⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7606 u52 52),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5071,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1208 20),Z6114,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u60 Z2248 60),(R Z7146 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3390,(R Z7840 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z478,(R (R (R Z5276 u63 63) u100 100) u127 127),Z478,Z478⟩,⟨(R u60 Z1429 60),(R Z6330 u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2435,Z7395,Z2435,Z2435⟩,Z3642⟩,⟨⟨Z606,Z5606,Z606,Z606⟩,⟨Z1606,Z6536,Z1606,Z1606⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z7512,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,Z4172⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5785 u63 63) u100 100) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1996,(R Z6820 u88 88),Z1996,Z1996⟩,⟨Z2991,(R Z7650 u88 88),Z2991,Z2991⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4922,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R (R Z5868 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2150,(R Z6869 u52 52),Z2150,Z2150⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7697,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z5149 u100 100) u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1344,Z6182,Z1344,Z1344⟩,⟨(R u45 Z2298 45),Z7212,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3465⟩,⟨⟨Z513,(R (R (R Z5472 u63 63) u100 100) u127 127),Z513,Z513⟩,⟨(R u93 Z1488 93),Z6406,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7428 u52 52) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3721⟩,⟨⟨(R Z721 u80 80),(R (R Z5662 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1727,Z6604,Z1727,Z1727⟩,⟨Z2810,(R Z7540 u52 52),Z2810,Z2810⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4990 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5996,Z1140,Z1140⟩,⟨Z2184,Z7004,Z2184,Z2184⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7754 u52 52),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z320,Z5208,Z320,Z320⟩,⟨Z1382,(R Z6248 u88 88),Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R Z7308 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3540⟩,⟨⟨Z550,Z5526,Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z6454 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R (R Z7462 u52 52) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩,⟨⟨Z781,(R (R (R Z5716 u63 63) u100 100) u127 127),Z781,Z781⟩,⟨(R Z1815 u100 100),(R Z6664 u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2850,(R Z7568 u88 88),Z2850,Z2850⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5041 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,Z6062,Z1186,Z1186⟩,⟨Z2224,Z7088,Z2224,Z2224⟩,⟨Z3351,(R Z7797 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5250 u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1414,(R Z6299 u80 80),Z1414,Z1414⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7356 u52 52),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3591⟩,⟨⟨Z574,Z5572,Z574,Z574⟩,⟨(R u29 Z1554 29),Z6494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2604 113),(R Z7495 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1962 102),(R Z6791 u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2928 113),(R Z7618 u52 52),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4630 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5111,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1225 u8 8),(R Z6124 u88 88),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u60 Z2252 60),Z7165,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3422⟩,⟨⟨Z485,(R (R (R Z5291 u63 63) u103 103) u127 127),Z485,Z485⟩,⟨Z1440,Z6350,Z1440,Z1440⟩,⟨(R u64 Z2455 64),(R Z7401 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3649⟩,⟨⟨(R Z613 u80 80),(R Z5611 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u64 Z1626 64),(R Z6546 u52 52),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2731,(R Z7516 u52 52),Z2731,Z2731⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z988,(R (R (R Z5831 u63 63) u103 103) u127 127),Z988,Z988⟩,⟨Z2036,Z6830,Z2036,Z2036⟩,⟨(R Z2996 u124 124),(R (R Z7661 u52 52) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4931,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z5964,Z1107,Z1107⟩,⟨Z2157,(R Z6944 u80 80),Z2157,Z2157⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7716,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z276 72),(R Z5153 u100 100),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1354,Z6198,Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z7245,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩,⟨⟨Z531,(R (R Z5498 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1492 93),Z6416,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z7435 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3737⟩,⟨⟨Z745,(R Z5668 u100 100),Z745,Z745⟩,⟨(R Z1737 u38 38),Z6614,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7544,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5002 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),Z6010,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2188,Z7054,Z2188,Z2188⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7770 u52 52),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R Z325 u8 8),Z5224,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1394,Z6258,Z1394,Z1394⟩,⟨(R u45 Z2333 45),Z7312,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3561⟩,⟨⟨Z560,Z5538,Z560,Z560⟩,⟨(R u29 Z1510 29),(R Z6462 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),(R (R Z7475 u52 52) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩,⟨⟨Z789,Z5732,Z789,Z789⟩,⟨Z1822,Z6682,Z1822,Z1822⟩,⟨(R u64 Z2860 64),Z7578,(R u64 Z2860 64),(R u64 Z2860 64)⟩,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5056 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z6070,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2238,Z7093,Z2238,Z2238⟩,⟨Z3373,(R Z7806 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z406,(R Z5260 u103 103),Z406,Z406⟩,⟨(R u20 Z1418 20),(R Z6306 u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2384 45),Z7368,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3614⟩,⟨⟨Z588,(R (R Z5586 u63 63) u127 127),Z588,Z588⟩,⟨(R u29 Z1565 29),Z6502,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),(R Z7502 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4132⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u102 Z1972 102),Z6798,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2946,(R Z7633 u88 88),Z2946,Z2946⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5117 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z6136,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2258 60),(R Z7188 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3433⟩,⟨⟨Z495,(R (R Z5306 u63 63) u127 127),Z495,Z495⟩,⟨(R (R Z1461 u84 84) u124 124),Z6358,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2483 u80 80),(R (R Z7405 u52 52) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3689⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5627 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6572,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2760 u38 38),Z7524,(R Z2760 u38 38),(R Z2760 u38 38)⟩,(R Z4215 u100 100)⟩,⟨⟨(R u20 Z994 20),Z5839,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z2055 u8 8),Z6843,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z3025 u63 63),(R Z7671 u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩,(R (R Z4719 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4961,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z5980,Z1116,Z1116⟩,⟨Z2164,(R Z6953 u52 52),Z2164,Z2164⟩,⟨Z3158,Z7736,Z3158,Z3158⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1358,Z6206,Z1358,Z1358⟩,⟨(R u109 Z2317 109),(R Z7280 u52 52),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩,⟨⟨Z538,Z5510,Z538,Z538⟩,⟨(R u93 Z1496 93),Z6424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),(R (R Z7447 u52 52) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨Z750,(R (R Z5697 u63 63) u127 127),Z750,Z750⟩,⟨Z1765,(R Z6632 u52 52),Z1765,Z1765⟩,⟨(R (R Z2838 u103 103) u127 127),Z7549,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5013 u100 100) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,Z6020,Z1151,Z1151⟩,⟨Z2199,(R Z7078 u80 80),Z2199,Z2199⟩,⟨Z3318,(R Z7776 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u72 Z332 72),Z5236,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1406,(R Z6270 u52 52),Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z7317,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3568⟩,⟨⟨Z565,(R Z5545 u100 100),Z565,Z565⟩,⟨(R u93 Z1530 93),(R (R Z6470 u52 52) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),(R Z7484 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3876⟩,⟨⟨(R Z799 u8 8),(R (R Z5737 u63 63) u127 127),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1829,Z6750,Z1829,Z1829⟩,⟨Z2878,Z7592,Z2878,Z2878⟩,Z4532⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5063 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1202 20),Z6082,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2242,(R Z7114 u88 88),Z2242,Z2242⟩,⟨Z3384,(R Z7821 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z459,(R (R Z5269 u100 100) u103 103),Z459,Z459⟩,⟨(R u60 Z1423 60),(R Z6318 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2397 45),(R Z7377 u52 52),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3633⟩,⟨⟨Z599,(R (R Z5597 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1582 93),(R Z6512 u52 52),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7506 u52 52) u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z4148⟩,⟨⟨Z934,(R (R (R Z5778 u63 63) u100 100) u127 127),Z934,Z934⟩,⟨(R u102 Z1976 102),Z6811,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u60 Z2962 60),(R Z7643 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5137 u63 63) u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1316,(R Z6146 u52 52),Z1316,Z1316⟩,⟨Z2269,(R (R Z7196 u52 52) u80 80),Z2269,Z2269⟩,Z3454⟩,⟨⟨Z499,(R Z5423 u103 103),Z499,Z499⟩,⟨(R (R Z1465 u84 84) u124 124),Z6368,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7409 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3707⟩,⟨⟨Z671,(R (R Z5637 u63 63) u127 127),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6580 u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2776 102),Z7531,(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z4234⟩,⟨⟨(R u20 Z1001 20),(R (R Z5849 u63 63) u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u102 (R u72 Z2072 72) 102),Z6851,(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨(R Z3049 u124 124),(R (R Z7676 u52 52) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4732 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20982 ok20982)
