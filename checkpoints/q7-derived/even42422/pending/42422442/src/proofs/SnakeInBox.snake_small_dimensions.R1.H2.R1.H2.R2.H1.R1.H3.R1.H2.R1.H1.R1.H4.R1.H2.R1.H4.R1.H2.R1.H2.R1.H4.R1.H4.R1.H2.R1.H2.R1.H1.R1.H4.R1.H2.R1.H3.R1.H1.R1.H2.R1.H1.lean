import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s36481 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3195173) (lf 107762206408726) (lf 155659)) (node (lf 25841275035655) (lf 1008913530995081268) (lf 1071971067906097184) (lf 25841275035655)) (node (lf 12684992669) (lf 7896071238244798824472) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8264952088618760306734) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828892453707914) (lf 3408215) (lf 114362497499206) (lf 918828892453707914)) (node (lf 26941189316623) (lf 138546921832515) (lf 26941189316623) (lf 26941189316623)) (node (lf 118210990497927) (lf 9297969746852769595420) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 9298077847537477845046) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309074) (lf 107214061027344) (lf 6789077437138304417806) (lf 7822230220957885309074)) (node (lf 31339638579237) (lf 819750793317302288) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449665551) (lf 7896017198347805163550) (lf 7449665551) (lf 7449665551)) (node (lf 7449944145) (lf 16845553686) (lf 7449944145) (lf 7449944145))) (node (node (lf 85837127663780156267462668) (lf 1134996726765027356) (lf 1107967979624333334) (lf 85837127663780156267462668)) (node (lf 1515577) (lf 9297861658262689251352) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1008911876090232872) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510681272) (lf 1071946881670430756) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 15972810784) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 954868685058244672) (lf 8707745998485074772004) (lf 31339370061863)) (node (lf 12953575599) (lf 9298113859841822457880) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 8265096203806836424750) (lf 1843297) (lf 1843297))) (node (node (lf 783713206178758790) (lf 3211625) (lf 135255768875116) (lf 783713206178758790)) (node (lf 131403519221927) (lf 83571339624464) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047094345) (lf 7896107269240841109532) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 7896125303430559924288) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 138549404860432) (lf 7674593210272011567118) (lf 87421443301511)) (node (lf 103916265447589) (lf 1135006070465789968) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 8265006123018195828766) (lf 5436448841) (lf 5436448841)) (node (lf 7852679251) (lf 16846028880) (lf 7852679251) (lf 7852679251))) (node (node (lf 855771350710796430) (lf 954849988058832926) (lf 8560181045397803286550) (lf 855771350710796430)) (node (lf 106115288719513) (lf 810731499300388888) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256201) (lf 117656200593448) (lf 6510256201) (lf 6510256201)) (node (lf 9335178535360133824700) (lf 1130533261996294212) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3309881) (lf 107763280150566) (lf 2617434119)) (node (lf 15772000427) (lf 1135017070347386952) (lf 8707746005082144538672) (lf 15772000427)) (node (lf 106115624304824) (lf 9297870667660967264284) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 7896071253637961613364) (lf 1876163) (lf 1876163))) (node (node (lf 5570224147) (lf 3309943) (lf 738667307118886924) (lf 5570224147)) (node (lf 3288719405) (lf 783713199668314128) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 9298167905236374257692) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 918844283602698312) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026202252887867526) (lf 864780748853870616) (lf 738671705165398036) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 105561572507664) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916691) (lf 9298113863140357341214) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 1130511268005314572) (lf 16443662517) (lf 16443662517))) (node (node (lf 35736342732825) (lf 112161125400616) (lf 1044926379994693664) (lf 35736342732825)) (node (lf 1564861) (lf 7895981166252251250712) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 8264961094718503436332) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 127552744914956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42332338626571) (lf 3227975) (lf 135251742343216) (lf 42332338626571)) (node (lf 130304007577771) (lf 1135023667417153620) (lf 9076897071433748742214) (lf 130304007577771)) (node (lf 97926681115941660810297348) (lf 7822194192156302082076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 954862085505450036) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235091) (lf 3473791) (lf 8560081960708442816524) (lf 117108257235091)) (node (lf 4362477585) (lf 109955994943504) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301381) (lf 8264916051025648255006) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413527748780) (lf 1135019264740130892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101165338640532) (lf 878288799225069596) (lf 8781397857995132813332) (lf 101165338640532)) (node (lf 101717107859607) (lf 1135024762163740688) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1008901980485435432) (lf 121510330671253) (lf 121510330671253)) (node (lf 113039213249465437307715638) (lf 1130531059751780372) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 29140078370853) (lf 810743601377476654) (lf 1062950674377408544) (lf 29140078370853)) (node (lf 4362575925) (lf 7822230218754297856024) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 7896125292435443646508) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 90169885884436) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 129752439291926) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 900819985864613942) (lf 1071986461069115424) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 7822320290746845429784) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 8264961095818015064110) (lf 794719) (lf 794719))) (node (node (lf 25840603766799) (lf 3293529) (lf 134153707094086) (lf 25840603766799)) (node (lf 61026049810471) (lf 83565568262160) (lf 61026049810471) (lf 61026049810471)) (node (lf 963880284776317062) (lf 7527091322972686172188) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 954863185017077814) (lf 7047274535) (lf 7047274535))) (node (node (lf 1237015) (lf 107215269134352) (lf 9076473702282449567758) (lf 1237015)) (node (lf 64325255864357) (lf 954858784151683088) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054862) (lf 7084369466302363254814) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449747505) (lf 16845668388) (lf 7449747505) (lf 7449747505))) (node (node (lf 990878240020267148) (lf 107212853723164) (lf 8560027923010472411158) (lf 990878240020267148)) (node (lf 35737953558569) (lf 6641539518842936737816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 963880277192015912) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072827) (lf 1130534359494672422) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3522863) (lf 96768029491236) (lf 2483200005)) (node (lf 57727649128485) (lf 1008911880586788928) (lf 8781713118765142343716) (lf 57727649128485)) (node (lf 12819226783) (lf 9298167903037351002136) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095056) (lf 963865986225324078) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26940249612303) (lf 3375473) (lf 639588115048153100) (lf 26940249612303)) (node (lf 131403384938639) (lf 810733698323546128) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 7822338307344378200092) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 7896161332227578953792) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118207768879239) (lf 10939777040) (lf 8781442890692871716878) (lf 118207768879239)) (node (lf 134702591025301) (lf 918834384642424848) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 7822320294045380313118) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 16846258284) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 1008895937332641822) (lf 9076843001849941131286) (lf 8191210140077751713934)) (node (lf 12953526453) (lf 918817891967893528) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054145634328) (lf 7084333445201925619756) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040509) (lf 1130534364192292972) (lf 1040509) (lf 1040509)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 129753513033766) (lf 11208351879)) (node (lf 1417261) (lf 954875276826345539) (lf 8781587024572645507120) (lf 1417261)) (node (lf 565315) (lf 810733698323644444) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 7822320306140008218676) (lf 1892547) (lf 1892547))) (node (node (lf 12013723795) (lf 3219847) (lf 936825693675978764) (lf 12013723795)) (node (lf 35737416622097) (lf 900806791724777488) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 864777994169024542) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 9298122893429356281928) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 18143619768341) (lf 918823944382414872) (lf 882786895388737556) (lf 18143619768341)) (node (lf 93694038668630720082395158) (lf 1008916274136809488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 9298167906335885885470) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 85221680873486) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293661) (lf 138551552344104) (lf 882802288551657504) (lf 53330676293661)) (node (lf 2056381) (lf 7084333434206809341976) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 7527136367765052981292) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 9529720846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217707533) (lf 3391821) (lf 127555697705016) (lf 42334217707533)) (node (lf 97318390243469) (lf 1135024762163740739) (lf 8781713156148537688168) (lf 97318390243469)) (node (lf 117111478853765) (lf 774704906270769180) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1008905281033994292) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657349) (lf 3244417) (lf 7231952416195958210572) (lf 86321931657349)) (node (lf 105564995961004) (lf 123151745089552) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 7084333437505344225310) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 1008922873220038740) (lf 909359) (lf 909359))) (node (node (lf 237595) (lf 810737553593761820) (lf 8707691946493453205524) (lf 237595)) (node (lf 135801968418983) (lf 138546921832464) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 900818886352863272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 137999715434528) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274414891845003001860) (lf 1135002774548742190) (lf 936856480001851424) (lf 88255274414891845003001860)) (node (lf 4094074909) (lf 810731504266543128) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 8265096202707324796972) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 108861583835156) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 11140382752) (lf 1204359)) (node (lf 819750800901554310) (lf 963877534855512118) (lf 8707655926492527198244) (lf 819750800901554310)) (node (lf 8523358271) (lf 900803496814116888) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 8265006131814288850990) (lf 8523604055) (lf 8523604055))) (node (node (lf 81604190059559036492267526) (lf 3490139) (lf 130855843250256) (lf 81604190059559036492267526)) (node (lf 91277957880799342247591950) (lf 819738698689216528) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1646665) (lf 7527136358968959959068) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1008906380545622070) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836387863) (lf 116559171977232) (lf 828740400520101902) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 95665967710224) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 7896026205547059920926) (lf 6510223437) (lf 6510223437)) (node (lf 893009) (lf 16845766704) (lf 893009) (lf 893009))) (node (node (lf 1302559) (lf 864780749256523806) (lf 7674638250666331865110) (lf 1302559)) (node (lf 35737953542169) (lf 7526983234382605828120) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 1008918473160097832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566573) (lf 1130511270958104632) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 114360215797796) (lf 11074117765)) (node (lf 10920940896786848227366) (lf 1135014321366990912) (lf 8707691956389057855526) (lf 10920940896786848227366)) (node (lf 4362543153) (lf 6346391615862070296604) (lf 4362543153) (lf 4362543153)) (node (lf 15101313232) (lf 7084369478396991160372) (lf 15101313232) (lf 15101313232))) (node (node (lf 44533509398541) (lf 3195253) (lf 6124985642184786214924) (lf 44533509398541)) (node (lf 8781442908838841073806) (lf 918820090991050768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 127557309112518) (lf 918820094346887196) (lf 127557309112518) (lf 127557309112518)) (node (lf 1925227) (lf 8265105220901695832128) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 702645109250031640) (lf 8781532962685419290638) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 1135007169977434128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 900806795349000222) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 16846323828) (lf 2007157) (lf 2007157))) (node (node (lf 53328528793629) (lf 86869874860062) (lf 828752495148040224) (lf 53328528793629)) (node (lf 516157) (lf 1134990677302902808) (lf 516157) (lf 516157)) (node (lf 778333) (lf 7084360466799689891884) (lf 778333) (lf 778333)) (node (lf 1040449) (lf 78074720927756) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 101166881374256) (lf 13356032135)) (node (lf 59926403915789) (lf 1135019269370642508) (lf 9076689898154307928120) (lf 59926403915789)) (node (lf 1614019) (lf 954848888546983964) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 7822338320538517733428) (lf 1925283) (lf 1925283))) (node (node (lf 29139004497941) (lf 3441021) (lf 1098955282677235724) (lf 29139004497941)) (node (lf 26941055115281) (lf 1008893184392282128) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827939109294114947084) (lf 1008893184392364062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1135017065716875336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410071) (lf 963853888912908312) (lf 1071938082556870676) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 1008918473160097808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704818709) (lf 864785690750451752) (lf 5704818709) (lf 5704818709)) (node (lf 139104664330421) (lf 1071934784895041550) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 53330676293649) (lf 810742501865848876) (lf 1062946276330831904) (lf 53330676293649)) (node (lf 2056383) (lf 7895990173451506008088) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 9298023798844391161900) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 101164599672846) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112711552835723) (lf 3539277) (lf 135252279214136) (lf 112711552835723)) (node (lf 130303739076749) (lf 117660831432790) (lf 130303739076749) (lf 130303739076749)) (node (lf 7822338331541218279556) (lf 8264925057125391384604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 9298023804341949300790) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235077) (lf 107212852920336) (lf 8707800028486463782924) (lf 117108257235077)) (node (lf 3691421747) (lf 864785690750451728) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 7895990176750040891422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1135024762298269782) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269907) (lf 878307490923020316) (lf 9076843000750429503508) (lf 1269907)) (node (lf 135802505322647) (lf 6420169582758764707864) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839151175) (lf 864791188308672552) (lf 5839151175) (lf 5839151175)) (node (lf 16577896681) (lf 138001057775648) (lf 16577896681) (lf 16577896681))) (node (node (lf 125906229436549) (lf 819754099167117364) (lf 1098986069003108384) (lf 125906229436549)) (node (lf 8389107741) (lf 7822239225953552613400) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 963864886713696300) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 130851816718356) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3440941) (lf 13288128544) (lf 1335435)) (node (lf 8486322024707295297670) (lf 900825483422752832) (lf 8781478931584518651940) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 9298077831044803428376) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 9298059828740921819182) (lf 8523603999) (lf 8523603999))) (node (node (lf 86871016292486) (lf 3162467) (lf 134155988795496) (lf 86871016292486)) (node (lf 97318524510351) (lf 954846689523597328) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047028807) (lf 9298023790048298139676) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 8265042170506912530496) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 117660831105040) (lf 1107963581577822222) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 918833285130780688) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436416017) (lf 7379562407478526738462) (lf 5436416017) (lf 5436416017)) (node (lf 860209) (lf 16845930564) (lf 860209) (lf 860209))) (node (node (lf 86441664369572614550798358) (lf 900827138461597726) (lf 7305739397988488773654) (lf 86441664369572614550798358)) (node (lf 11511056563710483300376) (lf 9297870665461944008728) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5839167513) (lf 1135023662652096552) (lf 5839167513) (lf 5839167513)) (node (lf 1139548161054703836) (lf 1130534360702631992) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 134151425392676) (lf 13221798021)) (node (lf 3154468875) (lf 918844280247222339) (lf 7231952435987167510576) (lf 3154468875)) (node (lf 106115691389105) (lf 7526983236581629083676) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 819754096684089396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 8781316788803793485836) (lf 82209907429036952849072140)) (node (lf 1450033) (lf 1134992876326060048) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 954848891365916700) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1008911878103760960) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145159) (lf 774708756306296856) (lf 8707908115977032499214) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 954868679756480528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 9298077834343338311710) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 85221546655756) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 35736342749201) (lf 98966985670696) (lf 1098968476816801824) (lf 35736342749201)) (node (lf 516139) (lf 7084324427007554584600) (lf 516139) (lf 516139)) (node (lf 778267) (lf 9297969755648862617644) (lf 778267) (lf 778267)) (node (lf 8389402689) (lf 91268860657676) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11476787339) (lf 3260741) (lf 127555160834096) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 963886874261880899) (lf 9076689904751377694788) (lf 90673421238059478307651596)) (node (lf 1613893) (lf 6715389547731715719196) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 918833288486420532) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 3359103) (lf 8781388846397831544844) (lf 83418980840614172431630340)) (node (lf 3288702993) (lf 95660598951952) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 7379472335485979164702) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930598572) (lf 9298122895628379537484) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10330428900450345598996) (lf 83571339976728) (lf 8781388850795878055956) (lf 10330428900450345598996)) (node (lf 135802102669491) (lf 1008922871206674448) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 1135001672419213352) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390102) (lf 792714906532446228) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368227) (lf 1135014320024813612) (lf 882806686598234144) (lf 1368227)) (node (lf 1400987) (lf 6715425574329711493144) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 8265042159511796252716) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 129751902421006) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112711552966797) (lf 3490127) (lf 129755526299716) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 123156242088032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1630279) (lf 7379508363183486566428) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 8265042165009354391606) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 10939072528) (lf 6051198666989325418510) (lf 117110136348821)) (node (lf 12282388627) (lf 1008900880973791248) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 6715425577628246376478) (lf 7449747527) (lf 7449747527)) (node (lf 7449976937) (lf 10403037198) (lf 7449976937) (lf 7449976937))) (node (node (lf 85835946946058649289785356) (lf 954848888547205148) (lf 891795194289324054) (lf 85835946946058649289785356)) (node (lf 9076653869361651925142) (lf 7526974227183351070744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 900825483422728232) (lf 7986667543) (lf 7986667543)) (node (lf 16510779624) (lf 138004547862560) (lf 16510779624) (lf 16510779624))) (node (node (lf 1026919682161262724) (lf 918833290969448500) (lf 1071965570347876384) (lf 1026919682161262724)) (node (lf 16980123837) (lf 819738703521300504) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 6715425586424339398702) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 90170020102166) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 108861718052886) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 98966986276916) (lf 1098992666072973344) (lf 56628003282983)) (node (lf 16980091053) (lf 8265006119719660945432) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9297969756748374245422) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 127556637229126) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 138551552360572) (lf 61026184060967) (lf 61026184060967)) (node (lf 127007083520135) (lf 810733703289798684) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449944167) (lf 918834387998048310) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230218758660702340) (lf 98966985670672) (lf 7305586271203111387150) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 864786790262095888) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407054918) (lf 8264952079822667284510) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449944113) (lf 1269792) (lf 7449944113) (lf 7449944113))) (node (node (lf 103914386137229) (lf 1134992876326379548) (lf 6125057705276382412822) (lf 103914386137229)) (node (lf 35737953558581) (lf 702645113209454616) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1135012667535654952) (lf 118211661586583) (lf 118211661586583)) (node (lf 16376463544) (lf 1130534359360454692) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1089541) (lf 3440943) (lf 16375513120) (lf 1089541)) (node (lf 57727649128487) (lf 954868679756505152) (lf 8560181053094384680996) (lf 57727649128487)) (node (lf 12953575583) (lf 954846692342661144) (lf 12953575583) (lf 12953575583)) (node (lf 794705) (lf 9298113871936450363438) (lf 794705) (lf 794705))) (node (node (lf 18143082831885) (lf 3260777) (lf 134156391448686) (lf 18143082831885)) (node (lf 105015240155279) (lf 711654505045000208) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614661) (lf 8265042150715703230492) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8265060184905422045248) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985504407) (lf 138546787147792) (lf 8781397854696597929998) (lf 100615985504407)) (node (lf 103916265447573) (lf 98964502642704) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 9298023791147809767454) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 15570526312) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 963859941058854942) (lf 9002902903167637831702) (lf 999886538786652302)) (node (lf 12953526455) (lf 819738698689347608) (lf 12953526455) (lf 12953526455)) (node (lf 6510256153) (lf 1135030259721961512) (lf 6510256153) (lf 6510256153)) (node (lf 8523800687) (lf 1130534361507938372) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 108862791794726) (lf 4764917767)) (node (lf 11745452171) (lf 109959619084355) (lf 9076689893756261417008) (lf 11745452171)) (node (lf 106115624304816) (lf 711654511487467548) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876131) (lf 8265006135112823734324) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3342711) (lf 747674506507845644) (lf 10134659219)) (node (lf 35737416622121) (lf 810734797835190288) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 1008892086894460956) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 8265096218100487585864) (lf 8389500973) (lf 8389500973))) (node (node (lf 7896026205551489900678) (lf 864774695835664408) (lf 747678904554356756) (lf 7896026205551489900678)) (node (lf 65424633258023) (lf 918844280247222288) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309215443) (lf 954849990877544478) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 936825696562053132) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528777241) (lf 116559171977256) (lf 1062940778772611104) (lf 53328528777241)) (node (lf 1548467) (lf 8264916047727113371672) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 9297978762848117375020) (lf 1810635) (lf 1810635)) (node (lf 3285391) (lf 129751768203276) (lf 3285391) (lf 3285391)))) (node (node (node (lf 24740152582149) (lf 3260743) (lf 107764488110136) (lf 24740152582149)) (node (lf 95119232770189) (lf 116556688949315) (lf 8707908152260916215888) (lf 95119232770189)) (node (lf 97926681115943859833552900) (lf 7895981168451274506268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 9298122882434240004148) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339626131) (lf 3506559) (lf 8707655913298387664908) (lf 99516339626131)) (node (lf 106114751783085) (lf 112155286634512) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 9297933719155262193694) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9298122900026426048596) (lf 1957999) (lf 1957999))) (node (node (lf 101165338640532) (lf 89620666974236) (lf 9076545763175022510100) (lf 101165338640532)) (node (lf 135802102669479) (lf 117656200593424) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 95665967710248) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 1130534358286712852) (lf 16577880279) (lf 16577880279))) (node (node (lf 24741763391493) (lf 864786796906020910) (lf 1071957873766367264) (lf 24741763391493)) (node (lf 4362575917) (lf 7896017195049270280216) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 8265060173910305767468) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 91269397528596) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 130851950936086) (lf 1335429)) (node (lf 100617059360903) (lf 918834384642531382) (lf 1099008059235991584) (lf 100617059360903)) (node (lf 4362592311) (lf 7896107267041817853976) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 9297978763947629002798) (lf 8523620447) (lf 8523620447))) (node (node (lf 2080514063) (lf 3359067) (lf 135253218738246) (lf 2080514063)) (node (lf 61026049777679) (lf 774702701744422928) (lf 61026049777679) (lf 61026049777679)) (node (lf 1035937878814244998) (lf 7896026204447548293148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 9298122883533751631926) (lf 7986798663) (lf 7986798663))) (node (node (lf 17044108140563) (lf 109955995164688) (lf 738668406630514702) (lf 17044108140563)) (node (lf 64325255864341) (lf 963865983540641808) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407022094) (lf 7379517371482252951582) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 893033) (lf 11141341222) (lf 893033) (lf 893033))) (node (node (lf 990895282651873428) (lf 89620801191966) (lf 9076536757075279380502) (lf 990895282651873428)) (node (lf 35737953558553) (lf 6715326495137909162008) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 1008916274136809512) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 1130511270421233712) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 101166076067876) (lf 4630683653)) (node (lf 57728185999397) (lf 1008913531800387648) (lf 6789194543922755797030) (lf 57728185999397)) (node (lf 864796144030826654) (lf 1008889887871205400) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 9298167915131978907694) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44533509398543) (lf 3457393) (lf 5534689831825006821388) (lf 44533509398543)) (node (lf 131404458745999) (lf 819740897712504848) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044949476249747652) (lf 7896125283639350624284) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 8265096213702441074752) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782161559) (lf 8456265744) (lf 9076590795872761413646) (lf 118209782161559)) (node (lf 103915996881045) (lf 954863182198259728) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 7896107270340352737310) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 15973179502) (lf 16577880243) (lf 16577880243))) (node (node (lf 18144022470681) (lf 1134996726899245086) (lf 9076897045045469675542) (lf 18144022470681)) (node (lf 12416622745) (lf 954846689523728408) (lf 12416622745) (lf 12416622745)) (node (lf 1549285556453179416) (lf 7379481350381815316524) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 8523849825) (lf 1130537662727225452) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 130853024677926) (lf 13355835527)) (node (lf 59926403964965) (lf 963882476215304259) (lf 8707908134668730171440) (lf 59926403964965)) (node (lf 581699) (lf 864776894657396764) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 7896107282434980642868) (lf 1892515) (lf 1892515))) (node (node (lf 14161207443) (lf 3375485) (lf 1044912086343483404) (lf 14161207443)) (node (lf 4362477615) (lf 918821190502694928) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947140) (lf 900806791724859422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 963880279876485192) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910037) (lf 918817891968114712) (lf 936830091722489876) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 1135017065582231568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933445) (lf 1008893186406088734) (lf 5704933445) (lf 5704933445)) (node (lf 16443547829) (lf 828747553117241358) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342700049) (lf 10939777064) (lf 891809487940616224) (lf 35736342700049)) (node (lf 1564851) (lf 7379481339386699038744) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 7822284272944942678060) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 90169483231246) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 3440973) (lf 129754720993336) (lf 42334217805837)) (node (lf 130304007577765) (lf 1135024766928781398) (lf 9003083094431732973676) (lf 130304007577765)) (node (lf 125908377247941) (lf 6641611578635998052380) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1135006070600597556) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339658901) (lf 89620398407696) (lf 7674674273965792755724) (lf 99516339658901)) (node (lf 12886352046) (lf 138546786926608) (lf 12886352046) (lf 12886352046)) (node (lf 130306960629901) (lf 7379481342685233922078) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 1135023662786642004) (lf 8523735087) (lf 8523735087))) (node (node (lf 253979) (lf 819740898585133084) (lf 8781478922788425629716) (lf 253979)) (node (lf 135801968418967) (lf 5829873772398985314328) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 954862082686615592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 96760244731931) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274414894044026257412) (lf 1135014320159031342) (lf 1044942872669356064) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 7084369463003828371480) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 9298113870836938735660) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 114359142055956) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 11811553312) (lf 1335431)) (node (lf 1035927981531652258) (lf 1135007172595253302) (lf 8781442902787499622436) (lf 1035927981531652258)) (node (lf 4228309039) (lf 7822338305145354944536) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 9298023799943902789678) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911371) (lf 3539291) (lf 135253889826896) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 864774695634010128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899528773) (lf 7822284264148849655836) (lf 4899528773) (lf 4899528773)) (node (lf 16577798375) (lf 1135007170112225334) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 116553870237712) (lf 936826793187606542) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 819754091852234768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663629) (lf 8264961087021922041886) (lf 663629) (lf 663629)) (node (lf 892977) (lf 12349300792) (lf 892977) (lf 892977))) (node (node (lf 18144022421519) (lf 864777994370547742) (lf 8707655918795945803798) (lf 18144022421519)) (node (lf 31339638497305) (lf 7822131139562495524888) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 1135019264605519912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 1130512370469748792) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 127554355527716) (lf 13221601413)) (node (lf 10920940896786848227364) (lf 105564056043584) (lf 8781478932684030279718) (lf 10920940896786848227364)) (node (lf 4362543137) (lf 6420178592157042720796) (lf 4362543137) (lf 4362543137)) (node (lf 15101296848) (lf 7379517383576880857140) (lf 15101296848) (lf 15101296848))) (node (node (lf 44533509529617) (lf 3277173) (lf 6493920523659648335884) (lf 44533509529617)) (node (lf 8781505959783715651726) (lf 954848888546885648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 127557309112516) (lf 7896161312436369653788) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976939) (lf 9298122889031309770816) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 734173610880778264) (lf 8781541969884674048014) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 100064014286864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027423944) (lf 7822338308443889827870) (lf 14027423944) (lf 14027423944)) (node (lf 68727329169461) (lf 16510050422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18144022437905) (lf 107212987940894) (lf 1044925280483049504) (lf 18144022437905)) (node (lf 499763) (lf 83571339755544) (lf 499763) (lf 499763)) (node (lf 761931) (lf 7527082324569524437036) (lf 761931) (lf 761931)) (node (lf 8523620417) (lf 82472767504396) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 107763951239216) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 112161125810252) (lf 8707800052675719594040) (lf 90671650296583557193433100)) (node (lf 1630403) (lf 1008892084880736284) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 7896125296833490157620) (lf 1990851) (lf 1990851))) (node (node (lf 46731190542357) (lf 3473789) (lf 6493992581253686394892) (lf 46731190542357)) (node (lf 3288703017) (lf 1134993975837704208) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114897932) (lf 1134993975837786142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 8265096220299510841420) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2214797333) (lf 1134996726496591896) (lf 1098959680723746836) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 1135019264605519888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852433429) (lf 918828887084204072) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 1130485979774369812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 864785697394393132) (lf 1071953475719790624) (lf 303139)) (node (lf 1466539) (lf 8264925054926368129048) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 864785694911365164) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 108861181181966) (lf 3375377) (lf 3375377)))) (node (node (node (lf 95118293049477) (lf 3359055) (lf 108864805060676) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 1135030262339436640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412634141899923931268) (lf 9297942725255005323292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 864791192469504054) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136316053) (lf 89620801110032) (lf 8707908114877520871436) (lf 117110136316053)) (node (lf 12282405043) (lf 900814488306286608) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 8264925058224903012382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040935598) (lf 1135030259856408672) (lf 16040935598) (lf 16040935598))) (node (node (lf 1269899) (lf 900805692213452828) (lf 8781713109969049321492) (lf 1269899)) (node (lf 135801968320663) (lf 6641530511643681980440) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667603) (lf 963870381587218472) (lf 7986667603) (lf 7986667603)) (node (lf 16577896633) (lf 107756703186971) (lf 16577896633) (lf 16577896633))) (node (node (lf 810742502000967812) (lf 864790095440904244) (lf 936857579513495584) (lf 810742502000967812)) (node (lf 12953559221) (lf 7896026202248525037592) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 9298167914032467279916) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 134150351650836) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3457325) (lf 13959299104) (lf 1597579)) (node (lf 26940786663461) (lf 900827140743299136) (lf 9002839860469435924516) (lf 26940786663461)) (node (lf 8523341871) (lf 918817895323631640) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 900815591442022446) (lf 15101321431) (lf 15101321431))) (node (node (lf 95667109314694) (lf 3195235) (lf 135255500439656) (lf 95667109314694)) (node (lf 131403519221931) (lf 963853888912556048) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436416069) (lf 864776898818342940) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 9298059838636526469184) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301523) (lf 123156241842192) (lf 6493992582353198022670) (lf 87421443301523)) (node (lf 101716973740181) (lf 954862082686615568) (lf 101716973740181) (lf 101716973740181)) (node (lf 794705) (lf 7527136360068471586846) (lf 794705) (lf 794705)) (node (lf 7047094321) (lf 13288824902) (lf 7047094321) (lf 7047094321))) (node (node (lf 86441664369572614550798350) (lf 918823944785068062) (lf 9076626829067826954262) (lf 86441664369572614550798350)) (node (lf 106115288719541) (lf 711652312464211992) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272585) (lf 116556688949288) (lf 6510272585) (lf 6510272585)) (node (lf 1139548161054703804) (lf 936856480001851419) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1105927) (lf 3506487) (lf 135250937036836) (lf 1105927)) (node (lf 7181033515) (lf 954873077803057219) (lf 8560118009296671146032) (lf 7181033515)) (node (lf 106115557171377) (lf 7822131141761518780444) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 7379562419573154644020) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090458612408334) (lf 3228023) (lf 6789077436038792790028) (lf 10035389090458612408334)) (node (lf 26941189365801) (lf 85770362912784) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053954476615417994) (lf 8265105201110486532124) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1135012667670364224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6715326495144419672198) (lf 783715955561054232) (lf 8781713106670514438158) (lf 6715326495144419672198)) (node (lf 1499191) (lf 963875879145439248) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 918821193858514974) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101521842143284) (lf 137998104789004) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 53328528793617) (lf 100066497314856) (lf 792724797103849504) (lf 53328528793617)) (node (lf 1007679) (lf 7379472332187444281368) (lf 1007679) (lf 1007679)) (node (lf 614427) (lf 810742499382820908) (lf 614427) (lf 614427)) (node (lf 794689) (lf 96766418878476) (lf 794689) (lf 794689)))) (node (node (node (lf 13624270987) (lf 3293509) (lf 129754184122416) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 1008922877850550356) (lf 8781713136357328388164) (lf 90673421238059478307602444)) (node (lf 46734412161093) (lf 7084324429206577840156) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 7896161325630509187124) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 9076536751577721241612) (lf 83418980840616371656237060)) (node (lf 35737416572945) (lf 98959536488464) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886871749) (lf 7527046288075924013086) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 963882478899740748) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 107212585287704) (lf 9076536755975767752724) (lf 101715094462613)) (node (lf 105015777091751) (lf 1135023662652096528) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 94566456066088) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 828747553519894548) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1400995) (lf 94568939765804) (lf 891813885987192864) (lf 1400995)) (node (lf 2056363) (lf 7084360455804573614104) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 9298059827641410191404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490065) (lf 130851414065166) (lf 3490065) (lf 3490065)))) (node (node (node (lf 774704907278172292) (lf 3539279) (lf 130855037943876) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 123153758814275) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839069255) (lf 7527082315773431414812) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 9298059833138968330294) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283269) (lf 13086556176) (lf 8781316789903305113614) (lf 117110136283269)) (node (lf 16308953267) (lf 1135001672419213328) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 7084360459103108497438) (lf 5436399631) (lf 5436399631)) (node (lf 909421) (lf 10403086356) (lf 909421) (lf 909421))) (node (node (lf 85837127537679366701088780) (lf 963859940924637212) (lf 1044917583901622294) (lf 85837127537679366701088780)) (node (lf 9076626847213796245654) (lf 7822122132363240767512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 918839882200645672) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306679992) (lf 130852286480416) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 1107994367903711264) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7379562404179991855128) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 7084360467899201519662) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 91269531746326) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1106053) (lf 3309861) (lf 114359276273686) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 98964502765620) (lf 1062977062656868384) (lf 88859811084653856798556166)) (node (lf 16980091037) (lf 9298023787849274884120) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 810743598894448686) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453707908) (lf 3211609) (lf 129755660517446) (lf 918828892453707908)) (node (lf 61026184060943) (lf 702645106632753168) (lf 61026184060943) (lf 61026184060943)) (node (lf 127008023044231) (lf 7084369465202851627036) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 8265096208204882935862) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230220957683957892) (lf 105564055535632) (lf 7674521152677973508110) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 900815587817930768) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322848423588385046542) (lf 9297969747952281223198) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 909393) (lf 2056224) (lf 909393) (lf 909393))) (node (node (lf 121506572181645) (lf 89620667678748) (lf 6493992586751244533782) (lf 121506572181645)) (node (lf 31339772813353) (lf 711652306692849688) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 105561572507688) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 1130533259983028262) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 16509747232) (lf 2483134469)) (node (lf 57728185999399) (lf 963875884313002048) (lf 8781541981979301953572) (lf 57728185999399)) (node (lf 12819292335) (lf 9298122867041077215256) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 954858786970566702) (lf 6510223393) (lf 6510223393))) (node (node (lf 26939175854093) (lf 3309929) (lf 135255903092846) (lf 26939175854093)) (node (lf 131403519221903) (lf 85764591550480) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 9298059818845317169180) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 9298077853035035983936) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 138551552344080) (lf 7674638246268285353998) (lf 118208171548823)) (node (lf 101716973625493) (lf 864791188308672528) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 864777998329970718) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662547) (lf 16846225512) (lf 16443662547) (lf 16443662547))) (node (node (lf 999903581552459926) (lf 963857187447791646) (lf 8781587010278994346006) (lf 999903581552459926)) (node (lf 12416639129) (lf 864774695634141208) (lf 12416639129) (lf 12416639129)) (node (lf 5704851481) (lf 123153758814248) (lf 5704851481) (lf 5704851481)) (node (lf 8523800639) (lf 1130534361642156102) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 114360350015526) (lf 4765048839)) (node (lf 15772016811) (lf 109964250038344) (lf 8560226095687728234544) (lf 15772016811)) (node (lf 106115624272048) (lf 774704900767809564) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925351) (lf 9298023803242437673012) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3449251) (lf 792710503452639244) (lf 12013707411)) (node (lf 26941189333009) (lf 819741997224149008) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535388872717) (lf 1134992876461064220) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 9298113886230101524552) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551422750854) (lf 900809545872900120) (lf 792714901499150356) (lf 7896026205551422750854)) (node (lf 65424633258007) (lf 954873077803057168) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134419) (lf 9298122870339612098590) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 1130534357749841932) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342732817) (lf 117660831105064) (lf 1071947978161569824) (lf 35736342732817)) (node (lf 1548459) (lf 9297933715856727310360) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 819749698637578284) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 130851279847436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 24740957921293) (lf 3293511) (lf 108863999754296) (lf 24740957921293)) (node (lf 130303739125901) (lf 116561319805012) (lf 8781695128555888640080) (lf 130303739125901)) (node (lf 117111747322053) (lf 8264916049926136627228) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 963869284760207412) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525670547) (lf 3539327) (lf 8781442889593360089100) (lf 117108525670547)) (node (lf 105564995961004) (lf 116553870016528) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 774706005782396958) (lf 114912724033677) (lf 114912724033677)) (node (lf 1040495) (lf 963886876946251860) (lf 1040495) (lf 1040495))) (node (node (lf 12349284502) (lf 774708756574732316) (lf 6789194534027151147028) (lf 12349284502)) (node (lf 135802102669463) (lf 1135030259721961488) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 819754091852234792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 1130538756333289492) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044227608610) (lf 918841538044854318) (lf 1107986671322202144) (lf 88255274414894044227608610)) (node (lf 4362575901) (lf 8264952076524132401176) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 9298077842039919706156) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 96766955749396) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 135249997512726) (lf 1597573)) (node (lf 127005875364007) (lf 954863182198366262) (lf 6789194542823244169252) (lf 127005875364007)) (node (lf 4362592303) (lf 8265042148516679974936) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 819750798149206062) (lf 6510338079) (lf 6510338079))) (node (node (lf 3154255887) (lf 3391835) (lf 127557308317776) (lf 3154255887)) (node (lf 91276186993368266130636814) (lf 783709901133381648) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8486466154191170060422) (lf 8264961085922410414108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 963870384271835190) (lf 7986798631) (lf 7986798631))) (node (node (lf 17044108140551) (lf 109964249595920) (lf 747675606019473422) (lf 17044108140551)) (node (lf 64324987297813) (lf 1008901980485435408) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879004368910) (lf 7527091324072197799966) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7315726417) (lf 16845684774) (lf 7315726417) (lf 7315726417))) (node (node (lf 990895282651873420) (lf 810737553727979550) (lf 7305658333195195957270) (lf 990895282651873420)) (node (lf 31339772715033) (lf 7084261376612771282968) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 1135017065582231592) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 1130533260654116912) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 107763145932836) (lf 4630814725)) (node (lf 57728186064937) (lf 1135012670153392192) (lf 7674638259462424887334) (lf 57728186064937)) (node (lf 1581121) (lf 1134990677437808664) (lf 1581121) (lf 1581121)) (node (lf 15101313244) (lf 1008901982499110958) (lf 15101313244) (lf 15101313244))) (node (node (lf 26940249612301) (lf 3482023) (lf 666609712812425228) (lf 26940249612301)) (node (lf 7010555477762724118670) (lf 864776894657298448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114362699792580) (lf 8265060165114212745244) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638241481) (lf 9298113881832055013440) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985488019) (lf 13087260688) (lf 7305739393590442262542) (lf 100615985488019)) (node (lf 134702322458773) (lf 963870381587218448) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223377) (lf 8265042151815214858270) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 16846274670) (lf 16309182643) (lf 16309182643))) (node (node (lf 18144022470673) (lf 1134993975838007326) (lf 747687700647411744) (lf 18144022470673)) (node (lf 12953526425) (lf 963853888912687128) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054145536024) (lf 8264925065921484406828) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 8523849793) (lf 1130537662861443182) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 134151559610406) (lf 11208417415)) (node (lf 26941055082509) (lf 963882483530252364) (lf 7674728341350577111096) (lf 26941055082509)) (node (lf 614467) (lf 900805692213231644) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 9298059832039456702516) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 1062926485121400844) (lf 7748434236364146507923)) (node (lf 3288719377) (lf 954849988058529808) (lf 3288719377) (lf 3288719377)) (node (lf 100344237589254090412032012) (lf 954849988058611742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 9298167929425630068808) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31338296188951) (lf 954852741401444376) (lf 1044916484389994516) (lf 31338296188951)) (node (lf 93696104730989123407855638) (lf 109959619084304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433491) (lf 1134993975972691998) (lf 7852433491) (lf 7852433491)) (node (lf 16443416757) (lf 828740405016592398) (lf 16443416757) (lf 16443416757))) (node (node (lf 53328528744465) (lf 13087260712) (lf 936845484885409824) (lf 53328528744465)) (node (lf 1564843) (lf 7527055291976643887128) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 7896071249239915102252) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 91268994875406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293049483) (lf 3457357) (lf 130854232637496) (lf 95118293049483)) (node (lf 103915728511117) (lf 117658683949142) (lf 103915728511117) (lf 103915728511117)) (node (lf 117111747289221) (lf 7379481341585722294300) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 7379562420672666271798) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525703317) (lf 83567380201488) (lf 8707691942095406694412) (lf 117108525703317)) (node (lf 12886352044) (lf 8456044560) (lf 12886352044) (lf 12886352044)) (node (lf 8707854109071898132676) (lf 7527055295275178770462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935654) (lf 9298167937122211463254) (lf 16040935654) (lf 16040935654))) (node (node (lf 1286299) (lf 864780749122306076) (lf 7674728321559367811092) (lf 1286299)) (node (lf 105015642742935) (lf 702645107438092312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 1008905279020367912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805995245751) (lf 96765278027808) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 95668451393582) (lf 1062957271447273504) (lf 99517413499013)) (node (lf 4094009373) (lf 7379517368183718068248) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 954857687458938924) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 127553281785876) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 12348489760) (lf 1597575)) (node (lf 1035923583015338118) (lf 1135007169977540662) (lf 7231952429390097743908) (lf 1035923583015338118)) (node (lf 4228309023) (lf 7896125281440327368728) (lf 4228309023) (lf 4228309023)) (node (lf 1040479) (lf 864786794422992942) (lf 1040479) (lf 1040479))) (node (node (lf 96217938911367) (lf 3318163) (lf 129757942218856) (lf 96217938911367)) (node (lf 91277957943850287122137102) (lf 900803493189845008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259987013) (lf 7896071240443822080028) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7527172407557188288576) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 117658683621392) (lf 1044913185855111182) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 864790088797028368) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448785) (lf 9297978755151535980574) (lf 5436448785) (lf 5436448785)) (node (lf 7315529777) (lf 16845832248) (lf 7315529777) (lf 7315529777))) (node (node (lf 86440483642843358226989070) (lf 878307491057238046) (lf 8781442895090918227990) (lf 86440483642843358226989070)) (node (lf 35737953443865) (lf 7895918115857467949080) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272597) (lf 112158642372648) (lf 6510272597) (lf 6510272597)) (node (lf 139104664527069) (lf 1130531062167699512) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 129753378816036) (lf 11074183301)) (node (lf 1400875) (lf 105561572532288) (lf 8781541983078813581350) (lf 1400875)) (node (lf 4362477601) (lf 7084261378811794538524) (lf 4362477601) (lf 4362477601)) (node (lf 942181) (lf 8264961099116549947444) (lf 942181) (lf 942181))) (node (node (lf 10035244966473436872716) (lf 3309941) (lf 7674512144379207122956) (lf 10035244966473436872716)) (node (lf 8781505959783715618958) (lf 963856087935844368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 630859) (lf 8265096193911231774748) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 963875881829974080) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 711652308504789016) (lf 9076689875064563744782) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 900825483422728208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034097868) (lf 7896125284738862252062) (lf 15034097868) (lf 15034097868)) (node (lf 13724936101522781798484) (lf 16846340214) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 35736342749209) (lf 94568939094056) (lf 1062939679260966944) (lf 35736342749209)) (node (lf 499755) (lf 6420241640352802766872) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 7822230229749414133804) (lf 1007709) (lf 1007709)) (node (lf 1024097) (lf 9395503116) (lf 1024097) (lf 1024097)))) (node (node (node (lf 11476770955) (lf 3178821) (lf 108863462883376) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 112158642372675) (lf 8781695115361749106744) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 1134992876326158364) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 8265060178308352278580) (lf 1990819) (lf 1990819))) (node (node (lf 46732801155093) (lf 3506557) (lf 6789140486433576091660) (lf 46732801155093)) (node (lf 35737416605713) (lf 86869874556944) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082885) (lf 86869874638878) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 954875279644983372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410069) (lf 1134990677303123992) (lf 6493992585651732906004) (lf 3825410069)) (node (lf 101717107957927) (lf 112158642372624) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 963864884028997672) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 137998641659924) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 954857689941966892) (lf 1098975073886666784) (lf 319523)) (node (lf 1466523) (lf 9297942723055982067736) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 7527172396562072010796) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 114358739402766) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112710479093893) (lf 3408207) (lf 114362363281476) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 1135030264486920288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670170696942895236) (lf 783712105525526556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 7527172402059630149686) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626117) (lf 86865915133968) (lf 8781713105571002810380) (lf 99516339626117)) (node (lf 12148170899) (lf 918828887084204048) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 9297942726354516951070) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902830) (lf 10403020812) (lf 16040902830) (lf 16040902830))) (node (node (lf 1286173) (lf 918820090991370268) (lf 792716001010778134) (lf 1286173)) (node (lf 7010591510958326464662) (lf 7084252369413516525592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667591) (lf 1008906378532012072) (lf 7986667591) (lf 7986667591)) (node (lf 16577798329) (lf 138001863180320) (lf 16577798329) (lf 16577798329))) (node (node (lf 1026919682631049378) (lf 900818892459933748) (lf 1044943972181000224) (lf 1026919682631049378)) (node (lf 12953559213) (lf 8264961083723387158552) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1008900882987483180) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 135249863294996) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335443) (lf 3506477) (lf 15570108448) (lf 1335443)) (node (lf 31338833174565) (lf 918839888039215168) (lf 9076626836764408348708) (lf 31338833174565)) (node (lf 8523341855) (lf 7896161310237346398232) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 8265060175009817395246) (lf 15101321375) (lf 15101321375))) (node (node (lf 95668115988618) (lf 3309923) (lf 130857722298476) (lf 95668115988618)) (node (lf 105015240155303) (lf 1008889885857349648) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 7527172387765978988572) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 900825487046672448) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834835) (lf 123151745310736) (lf 6494001589552452780046) (lf 100615582834835)) (node (lf 99517816152213) (lf 963869282075574288) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 7822284265248361283614) (lf 6510223377) (lf 6510223377)) (node (lf 13577299093589848621104) (lf 16845946950) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 86441664369572064459407374) (lf 918821190502998046) (lf 7305793441184017317910) (lf 86441664369572064459407374)) (node (lf 101717107974297) (lf 774702701744554008) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272537) (lf 1008923970718318632) (lf 6510272537) (lf 6510272537)) (node (lf 1139548161054572732) (lf 936856482887630916) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 96768163708966) (lf 2617368583)) (node (lf 11745468587) (lf 954873085252239432) (lf 8707691961886615994416) (lf 11745468587)) (node (lf 869299194305118384) (lf 7895918118056491204636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 7527136372163099492404) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090458612408332) (lf 3252619) (lf 8707538819708075819020) (lf 10035389090458612408332)) (node (lf 35737416622125) (lf 86864103194640) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 9298122869240100470812) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7822338331533634011208) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 810737553325326360) (lf 9076870019049658892302) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 1008911876090232848) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 7896161313535881281566) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 792710508485935116) (lf 16980549875) (lf 16980549875))) (node (node (lf 53330676293663) (lf 105564055535656) (lf 828753594659684384) (lf 53330676293663)) (node (lf 417835) (lf 7527046284777389129752) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 7379517379178834346028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1729451534465105984) (lf 101164465455116) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 7453250302387237781643) (lf 3162439) (lf 130853695766576) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 1135023665269669972) (lf 9003074065242245660740) (lf 97318390292645)) (node (lf 97926090784102505085681668) (lf 7379472334386467536924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 8265096207105371308084) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657363) (lf 3408255) (lf 6789149493632830849036) (lf 86321931657363)) (node (lf 4362477609) (lf 100059182333968) (lf 4362477609) (lf 4362477609)) (node (lf 112713566560397) (lf 7822194193255813709854) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 9298167931624653324364) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101165338640532) (lf 734173611149213724) (lf 8560036929110215540756) (lf 101165338640532)) (node (lf 105015777091735) (lf 116556688949264) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319253) (lf 864786790262095912) (lf 134704470319253) (lf 134704470319253)) (node (lf 13798700558169410289718) (lf 1130504671472320532) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1466531) (lf 94566456254508) (lf 936849882931986464) (lf 1466531)) (node (lf 9224227824150015983770) (lf 7379508360984463310872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 900814491930394668) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 82473304375316) (lf 3522833) (lf 3522833)))) (node (node (node (lf 918820095354028164) (lf 3391829) (lf 134153572876356) (lf 918820095354028164)) (node (lf 8707709976289488437388) (lf 123158389571680) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 98531217821732469624815622) (lf 7896017197248293535772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 900819989488533558) (lf 16443547813) (lf 16443547813))) (node (node (lf 6641530511650192507012) (lf 94568939094032) (lf 675618011578810382) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 94566456066064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747471) (lf 7379508364282998194206) (lf 7449747471) (lf 7449747471)) (node (lf 7449976881) (lf 16845537300) (lf 7449976881) (lf 7449976881))) (node (node (lf 85837127663781805736280084) (lf 963856087936163868) (lf 1062931982679539734) (lf 85837127663781805736280084)) (node (lf 9076653869361651826838) (lf 7895909108658213191704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 954868679756480552) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510779576) (lf 138004682096672) (lf 16510779576) (lf 16510779576))) (node (node (lf 1368103) (lf 963869287243235380) (lf 1044949469739221024) (lf 1368103)) (node (lf 12685058205) (lf 7527136356769936703512) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 7527082325669036064814) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 96767089967126) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1138821) (lf 3162407) (lf 127553416003606) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 864791188510081078) (lf 1071984262045827104) (lf 88859811120682653817520134)) (node (lf 9298023808193998979228) (lf 864774699795087384) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 7379517380278345973806) (lf 6510338135) (lf 6510338135))) (node (node (lf 1171471) (lf 3277145) (lf 130855172161606) (lf 1171471)) (node (lf 25841409253391) (lf 711652306021711888) (lf 25841409253391) (lf 25841409253391)) (node (lf 1035945575462789314) (lf 7379517370382741323804) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 9298113876334496874550) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957885309060) (lf 105557613084688) (lf 8781325797102559870990) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 918829986595848208) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920481182422974478) (lf 810734802801426462) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 909361) (lf 11007123492) (lf 909361) (lf 909361))) (node (node (lf 846763051944411276) (lf 85770363232284) (lf 7305649325995941199894) (lf 846763051944411276)) (node (lf 31339772813337) (lf 6420178589958019465240) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 954873077803057192) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 1071947981182058534) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 91270471270436) (lf 4630618117)) (node (lf 31339370061861) (lf 963875879145463872) (lf 9076689887159191650340) (lf 31339370061861)) (node (lf 12819292319) (lf 963853891597418520) (lf 12819292319) (lf 12819292319)) (node (lf 794657) (lf 9298122879135705120814) (lf 794657) (lf 794657))) (node (node (lf 44531361898509) (lf 3285391) (lf 5460875833932270125068) (lf 44531361898509)) (node (lf 96218744414351) (lf 783712100156669968) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035271) (lf 900805695837372444) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 918839885556187200) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615582834823) (lf 8456003600) (lf 8707655914397899292686) (lf 100615582834823)) (node (lf 134702591025317) (lf 900819985864507408) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 7527172388865490616350) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 15838961772) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459918) (lf 963877533244899358) (lf 9076734915458884042774) (lf 999903581552459918)) (node (lf 106115288703129) (lf 900803493189976088) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510157849) (lf 138546921832488) (lf 6510157849) (lf 6510157849)) (node (lf 115457101795695841518534718) (lf 1130537662458789992) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 127554489745446) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 954875282128011340) (lf 8707800048277673082928) (lf 8633859947400709554314)) (node (lf 106115490054320) (lf 783712100156768284) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990887) (lf 864790092957876276) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3187075) (lf 828739301008474124) (lf 14161191059)) (node (lf 3288719401) (lf 864777994168942608) (lf 3288719401) (lf 3288719401)) (node (lf 59928820162573) (lf 783713199668396062) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 954873080621727816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 900803493190197272) (lf 828743699054985236) (lf 1253401)) (node (lf 65424633159703) (lf 963880277192015888) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 963857190132301854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549813) (lf 698139315632504846) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528777233) (lf 138549404860456) (lf 828759092217905184) (lf 53328528777233)) (node (lf 1548443) (lf 774702707247513624) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 7379562415175108132908) (lf 1810587) (lf 1810587)) (node (lf 3318163) (lf 82472901722126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 3375437) (lf 114361557975096) (lf 42333143965709)) (node (lf 103915728511141) (lf 1135024764781297750) (lf 8781713142954398154832) (lf 103915728511141)) (node (lf 125907840344261) (lf 9297933718055750565916) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 9298167918430513791028) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283283) (lf 3178881) (lf 9002803818478277361676) (lf 117110136283283)) (node (lf 11879694508) (lf 117653515862032) (lf 11879694508) (lf 11879694508)) (node (lf 130306155323533) (lf 6641611579735509680158) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 9298167936022699835476) (lf 8523735087) (lf 8523735087))) (node (node (lf 12349284500) (lf 783715955829489692) (lf 8781442893991406600212) (lf 12349284500)) (node (lf 100617327796375) (lf 123153758814224) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 864790088797028392) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 1130504671606538262) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 954858784151855150) (lf 891820483057057824) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 9297969744653746339864) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 918828890439909420) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 101165002326036) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 11006148640) (lf 1138823)) (node (lf 127005875298439) (lf 963870386754863158) (lf 8560081973902582349860) (lf 127005875298439)) (node (lf 4362592287) (lf 9298059816646293913624) (lf 4362592287) (lf 4362592287)) (node (lf 778327) (lf 7896071250339426730030) (lf 778327) (lf 778327))) (node (node (lf 3154370575) (lf 3473755) (lf 129756331606096) (lf 3154370575)) (node (lf 91277957943850287122169894) (lf 810731499300257808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1035945575395639430) (lf 7379562406379015110684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 9298167919530025418806) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650343447) (lf 112155286855696) (lf 792711602964267022) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 1135002771930857488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 7822239229252087496734) (lf 1712209) (lf 1712209)) (node (lf 7315726385) (lf 11812429872) (lf 7315726385) (lf 7315726385))) (node (node (lf 8117414155484147122316) (lf 819744752982736926) (lf 7305703369191469744150) (lf 8117414155484147122316)) (node (lf 35737953542185) (lf 7379409281792660979736) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 109959619084328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 1130534360165761072) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 108862657576996) (lf 10000375941)) (node (lf 10920724719606218145828) (lf 1135012667535679552) (lf 7674674288259443916838) (lf 10920724719606218145828)) (node (lf 35737953509409) (lf 711654505716105244) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958095056) (lf 1135002772065714222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44532435656717) (lf 3178869) (lf 6051198665889813790732) (lf 44532435656717)) (node (lf 8781505959783715651750) (lf 900805692213133328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 127556839325892) (lf 9298077833243826683932) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108541542600) (lf 954868682575216704) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171532435) (lf 734172511369134104) (lf 8781478919489890746382) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 1008906378532012048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 9298059819944828796958) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 16375832692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 35736342749213) (lf 89620801896478) (lf 792723697592205344) (lf 35736342749213)) (node (lf 864792845495992472) (lf 1008889885857480728) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1549291054011318296) (lf 783720901618548780) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 1040481) (lf 1130538762373087342) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 135251071254566) (lf 13355901063)) (node (lf 59926672416781) (lf 1135019264605519939) (lf 8707746009480191049784) (lf 59926672416781)) (node (lf 680003) (lf 918820090991149084) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 900818889976905780) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3416479) (lf 1071933684510359564) (lf 1220629)) (node (lf 35737416605737) (lf 963857187447488528) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827885064449117683724) (lf 963857187447570462) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 1008916276150272072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214797335) (lf 954846689523949592) (lf 1062930883167911956) (lf 2214797335)) (node (lf 93696104703966975552176150) (lf 954875276826345488) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852433477) (lf 783720896249823272) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461493) (lf 1071934784021946382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 53330676293657) (lf 783720904101576748) (lf 1044931877552914464) (lf 53330676293657)) (node (lf 1564827) (lf 7822203197156533583896) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 8265006130714777223212) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 96766553096206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093899) (lf 3490125) (lf 134152767569976) (lf 112710479093899)) (node (lf 130304007577741) (lf 117656200593475) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412670172896167502018) (lf 7895990175650529263644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 8265006136212335362102) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516071190661) (lf 89620666875920) (lf 8781478918390379118604) (lf 99516071190661)) (node (lf 1466419) (lf 783720896249823248) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 7822203200455068467230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 1008923972731666518) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1302683) (lf 864776894858919964) (lf 8707800032884510294036) (lf 1302683)) (node (lf 135802505322663) (lf 6346382606463792283672) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 98964502642728) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 138000520839200) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229502117) (lf 107214061682734) (lf 1071964470836232224) (lf 125906229502117)) (node (lf 8389107757) (lf 7527091320773662916632) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 9298122878036193493036) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 129752305074196) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 13153894432) (lf 1204363)) (node (lf 1035927981061849222) (lf 100066497904694) (lf 8707691955289546227748) (lf 1035927981061849222)) (node (lf 8523341879) (lf 8265060162915189489688) (lf 8523341879) (lf 8523341879)) (node (lf 778271) (lf 7896107279136445759534) (lf 778271) (lf 778271))) (node (node (lf 783713206178758790) (lf 3514795) (lf 130857453863016) (lf 783713206178758790)) (node (lf 97318524510375) (lf 918817891967762448) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416071) (lf 8265006121918684200988) (lf 5436416071) (lf 5436416071)) (node (lf 15638257831) (lf 7822320312737077985344) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517438318590189256710) (lf 117653516083216) (lf 1071934784021987342) (lf 84023517438318590189256710)) (node (lf 93091568025198314593222676) (lf 900818886352863248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 663625) (lf 819742002056183838) (lf 663625) (lf 663625)) (node (lf 860241) (lf 13154607172) (lf 860241) (lf 860241))) (node (node (lf 86441664234464075638292494) (lf 900806791725080606) (lf 9076590800270807924758) (lf 86441664234464075638292494)) (node (lf 11511025036863824265240) (lf 8264852997332330070040) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5839167561) (lf 1008922871206674472) (lf 5839167561) (lf 5839167561)) (node (lf 139104664527037) (lf 1071957876786708536) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 130852890460196) (lf 13221666949)) (node (lf 3154485291) (lf 107215269642304) (lf 8781587019075087368230) (lf 3154485291)) (node (lf 96716463925156082222497824) (lf 7379409283991684235292) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942183) (lf 9297978767246163886132) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605750796) (lf 3162487) (lf 8707529812508821061644) (lf 10035389090457605750796)) (node (lf 8781505959233624260750) (lf 1008892084880637968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 9298113862040845713436) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 9298167925027583557696) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 89620398538776) (lf 8781587005880947834894) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 918839882200645648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034097864) (lf 8265060166213724373022) (lf 15034097864) (lf 15034097864)) (node (lf 13724936101522781667380) (lf 698136016963354636) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 53328528793625) (lf 95668450738216) (lf 1071946878649925664) (lf 53328528793625)) (node (lf 516147) (lf 6641602569237720039448) (lf 516147) (lf 516147)) (node (lf 778315) (lf 8264952087519248678956) (lf 778315) (lf 778315)) (node (lf 1024065) (lf 90169349013516) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13624254603) (lf 3195205) (lf 114361021104176) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 112163273293900) (lf 8781713129760258621496) (lf 90673421184014633310388236)) (node (lf 1728707) (lf 85770363011100) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 9298077846437966217268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801187861) (lf 3539325) (lf 8707601870102859120652) (lf 46732801187861)) (node (lf 4362477613) (lf 94560953106448) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323595) (lf 7084324430306089467934) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 8265105227498765598796) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3825475609) (lf 89620399243288) (lf 8707601874500905631764) (lf 3825475609)) (node (lf 101717107957911) (lf 963886874261880848) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 1008900880973791272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 1130494775867523092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1107982273275625504) (lf 1351843)) (node (lf 2056371) (lf 783709906502271000) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 7896107278036934131756) (lf 2056395) (lf 2056395)) (node (lf 3440913) (lf 127552879132686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552835717) (lf 3457359) (lf 127556503011396) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 123153758814243) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670172895966150788) (lf 7084360458003596869660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 7896107283534492270646) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670533) (lf 107212987154448) (lf 9076870017950147264524) (lf 117108525670533)) (node (lf 16308936883) (lf 963864884028997648) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 783713205037154334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 16845471756) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143888187405) (lf 954852741669879836) (lf 828744798566613014) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 7379400274593406222360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839052823) (lf 100064014286888) (lf 5839052823) (lf 5839052823)) (node (lf 16443580601) (lf 138004279394336) (lf 16443580601) (lf 16443580601))) (node (node (lf 1026915284114751620) (lf 900818886352986164) (lf 1062958370958917664) (lf 1026915284114751620)) (node (lf 12953559197) (lf 9297978751853001097240) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1135001672554086444) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 10066591766) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597587) (lf 3359023) (lf 15838576672) (lf 1597587)) (node (lf 57727112241189) (lf 918839882200670272) (lf 8560172045895129923620) (lf 57727112241189)) (node (lf 12953575607) (lf 8265096191712208519192) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 918829989951537198) (lf 14967038111) (lf 14967038111))) (node (node (lf 95668115988614) (lf 3178857) (lf 134156257230956) (lf 95668115988614)) (node (lf 97318524477583) (lf 1134990677302771728) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047028805) (lf 7822320292945868685340) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 7822338327135587500096) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879251) (lf 123158389325840) (lf 6789149494732342476814) (lf 118207768879251)) (node (lf 134702322573461) (lf 1008905279020367888) (lf 134702322573461) (lf 134702322573461)) (node (lf 663569) (lf 7896071241543333707806) (lf 663569) (lf 663569)) (node (lf 7986913395) (lf 13959913552) (lf 7986913395) (lf 7986913395))) (node (node (lf 105014031999119) (lf 954852741804097566) (lf 9076680872263355498518) (lf 105014031999119)) (node (lf 12416639157) (lf 783709901133512728) (lf 12416639157) (lf 12416639157)) (node (lf 5839069209) (lf 1135024762163740712) (lf 5839069209) (lf 5839069209)) (node (lf 1139548160517701820) (lf 1130531062973005892) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 101166210285606) (lf 4764852231)) (node (lf 11611234443) (lf 1135017065582231619) (lf 9002839867066505691184) (lf 11611234443)) (node (lf 869299194305118384) (lf 8264852999531353325596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 7822284277342989189172) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3277175) (lf 8781325796003048243212) (lf 1543675923)) (node (lf 26941189365777) (lf 774706000279355408) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551710789) (lf 963856090620674076) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 9298077857433082495048) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7896026205551489900690) (lf 819744752580083736) (lf 675621310113693716) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 1135012667535654928) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 8265096195010743402526) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 1130500272888872972) (lf 16443662549) (lf 16443662549))) (node (node (lf 18143888220177) (lf 107215269134376) (lf 936839987327189024) (lf 18143888220177)) (node (lf 94905178124558540946620442) (lf 7822194189957278826520) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 7527091331768779194412) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 114358605185036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155085) (lf 3211591) (lf 134152230699056) (lf 1155085)) (node (lf 97318390292621) (lf 1135023662652096579) (lf 9076843028238220197958) (lf 97318390292621)) (node (lf 97926681079912863791333380) (lf 7527046286976412385308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 9298113875234985246772) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190675) (lf 3441023) (lf 6789194529629104635916) (lf 99516071190675)) (node (lf 3288670225) (lf 105557411561488) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871693) (lf 7895981169550786134046) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1008918475173527628) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268885140) (lf 711654507528044572) (lf 8707610881700160389140) (lf 10268885140)) (node (lf 135802505339063) (lf 1008923970718318608) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 963865983540641832) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086115580952630) (lf 1130511268542185492) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1351717) (lf 107213927465004) (lf 1044936275599491104) (lf 1351717)) (node (lf 1548349) (lf 7527082313574408159256) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 7822338316140471222316) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 9932374036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 918828891447050372) (lf 3424597) (lf 135253084520516) (lf 918828891447050372)) (node (lf 1433647) (lf 138549404876924) (lf 1433647) (lf 1433647)) (node (lf 127008023060679) (lf 8264952078723155656732) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 7896125297933001785398) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822122132367603810436) (lf 95668450738192) (lf 6493929531958414721038) (lf 7822122132367603810436)) (node (lf 1482805) (lf 810743593928343568) (lf 1482805) (lf 1482805)) (node (lf 7449698375) (lf 7822230222052832739358) (lf 7449698375) (lf 7449698375)) (node (lf 909417) (lf 10403102742) (lf 909417) (lf 909417))) (node (node (lf 85837127663781805736280076) (lf 1008895937198424092) (lf 1071939182068498454) (lf 85837127663781805736280076)) (node (lf 9076653868811560468630) (lf 8264843990133075312664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 963875879145439272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135256306679992) (lf 792723697592205339) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 30239724216359) (lf 1008905283517022260) (lf 1062963868517138464) (lf 30239724216359)) (node (lf 16980091061) (lf 7822284261949826400280) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7822230230848925761582) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 101165136543766) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p36481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec32b53b78aa21182403c451100d122e1a393b4822f112c23e81170916218a1bec68b0afa11f21bdc37b07960df29dac1d510154ece004800502754ec6002813c90171a240208206890f114c24347e19016122e45387e08673012c245433586720f0c19a53af8be24eb630d862a9107014444153ab824a187c2c653a98c721d6444d88c91171050e0a187b90f66369a0a1cda30f5a369209fc143002204fa9d3d01d202a08ac80753a583ae00c40f94beb87260e141c78beaa7474e8c8a38151227d4e8e0aa814b22ed4e8606180fc8dc317c431546dd8dc218f436e539f91a6206e456881aa73b06240619294a737330c3d48cc0a7331a1c3545397846e0a4a2adc55b0bb54e5635a86ee86bf014c03d435986be0d641ee5393884a0dd29c8c0c302794e2628f9388a71f0e0c601538d90d2233c43a538b8f5e2e6a9c4c08d0dd244da9c3c42308814e160348caca707030c081538180a6026a9bfc053012d4df6029807ea6ef1ebc6035247978606cc6705245a48e492437c9244819705bc06585da834f05bc2df81a684331a8410c44d38842134a99ac4510be217cc23b48e58f6a3012319d33526ed18c631985bf0c61212e47283bf10a6212a9bdc34d26f3237c41bc8c5106d4dde9bb8b7f035a2e5a9bbc1b3037e30fa9bad37526ee07440dd8b8ca6ef4dd45cb81b918054dd60d981cd039634820d3c09b034d06360b6818ca6e710843774447888e07440e681c716e94dc630e862aa6df4dbc0e581b9038a2daa9b7d36f16ea06b45c6536f836606fc61a536d80a601f29b5c17302da01f29b4c53f0e5d22c646488b0a6cf014c04c536583b608fc0105363867e081a9b0c42108794d7e0098656a6bb112c022847ca6b7200c459c8a711654d6617983dca6af00dc07f535583b21a7432b53538dea227a8e7c011002e026243fc8c510fd47060d78abc88bf112422f485d918e21728d9d1cf26a6470410d91b2a6a708a411191aca39f46bc8e7821f2375079e0e981e6a6a3323c61b81b516ed4d3e54381af15254d3654d8a91022a2a1a9a4c78b26914d2e13083dca6931c942ed53478cbe127c35453458ea21e729a1c0c301fd4d0625a85e109990216092861f03510206040800701094cfe29281bb01714a4e213929289df17e423284eea67b05ac20a810f03314cee0b58419011e066a0d2c16f0349134e11e82e30565133e26785b309a54ce63c485fb0e8a1e8299bc7a91a954cd60e681c703762daa999cc290f5230aa998d32f1d721ea475b532f8f621e7e3db8ef2888f111c5bf81c51805111e0df81cb192d041e2ff879e820304040048106888b111c1e08444a65b00dc238532b802e004430f8098a6531ae425d44d980ae136403f448f809e123a95cc2e325711f9e46287e6891f114c2c3869f091d4c9e338846ea64b19840f3532383b208522afc1d90abd4c860ec86a30429157e1b082168ab315642af85daa63f076434b8214a63b01946ad531b85f60f7298cc5f909e54c5e1798376910f00dc081483d900220f23e1c7c3110e16aa41fc8a7107d08460ec8210916b14f42ed47c78f8e22d298ac67f007211ca989c8851003232440053118ade16aa987c38317414c36253930b8d2a4c12984c0c507b901760b9805c853b0a7414b83dca60f229c443448988a61222982c45309154c0e0ec9302a5f3114c97c5303842e1a5c980c6a3095d4bfe28292918f961fea43bd29110ed4bf635a86eca5f721cc46552f98d46122a97bc6a1042d4bd6061813aa5e714bc31552778bee49da978c40103154bbe07080f10041062e2fe818aa5db17e42b352eb8d3e4ba6229848ea5cf114c351848ea5af05b496b52e583b21a8c10c52e387ee110a970c3f908854b7e1d68bb2a5ab05b496a487391b621ca3efc8a70fbd4b762f984ee91d322f447452db8f121e7a96cc8c910ad220e35182168f971f2c43b4817919e205a3e4c7c911054b260b692c8a5af180496ac3f70319201642d889510094b4e2d592d190ae232444252798c0249e2967c82f118a1fb2964c60325914b3642b88c911414b2e0b7817301314b26202818ca58f20bc46288d0a58b08f415752c38c8e193437652c18c7618f437652bf8fe2235295ec41d1a1522ae3e588aaa5772d340d68d30a5730fd421e52b786fe4ad61e982b6a56701d40c652b183b607741ee47cf87da019493a80b90b661f7428487cf10f54abe11e8278a55b1e2420186d50f414aae0238098a5531f2c3ec80b88fd721443edc8cf0fd51f363e687daa54f02540d340cb81960692416c8cf10594a961788312a54701dc0f6827aa5431b0c12c529f85e64a7611e83fb07b94a6e0b485ef02f94a661fe80eb24dd4a5e0478ac8a52b06340c483fd02054a4e0b781230349201e33d84748deb231c40346f38de6191437a48998dd2445a04fc089221d027604e800f013d20a63e788288f831f0444c8638a52322b4470528f824e0592946c29311c220964568824a51703cc0b0481f91b6207a944c0c300414a1e0b781a6a50b14f42b448cd919e2332941c84f0feb236c3fa528191c61ff644b87fc91b3236c46c527f87860dda93ec3f3087949ee1fd8274a4f305b403c9277880206323f8c7cd0fe149d60b4806502fe49ce05c92718fd6233c3ea418b82da03b40c5526f82da062a276c4b709d949b635d83d90bb5) (ReplayFast.packedGroup 6 0x7e2a18c2f3084a0de2a17c5bf0b1950b631d9304a8570fec95753ef8ce607da9a9c22327de4d4c9a3462b8b9218aaa14c55108c1509e34b867310b64c8c0fc929f03ed509633f81f8a8472d1c54a8111159150861e68278a83f19fc0fb486384d207da3e1c8c10aee1f0c431483581d60ff4300926e89ef20d41a644f189e2170c27b518b8aee462a460c0431181223e39e86568ebb1c7c2c8875d111e2162a0ec3dd048f099435b8246a837206c422541985e60cbaa0bc6a1264550561228656a82715e43ae54118ac611daa07c6450dad091e02a8246a44f0fdc1f993a0a30f489c8c3540d8846110aa05c74d0ac950263489394a5a317242b3445d8b5e4b4422e540784920b9a9f1d3c30aea4f8aa02d2c30edd500e2fa8798a8030d5c0a053ff865215929fec42108814fee34d92e8a7f317c42b353f78be2176a9fac65f0d514fce45086a881cf039c066465d8cba1aa29f8d3f11a56043c73b53f18226044468553ef850208129f6c3c106fd4fae21481a0a7d30fdc93753e7884606829f2c02b0b21462e2ba918aa7c7218c98385aca78f172c31552278aee15e491353b9874a0dea9dbc61d0345201e2b18806a76b1a5c357539d8972017295bc425256d4ca633686ae89bb015c26e9328a6c720349e3527fa4fe10fa391c7830e461e029a5c67708e54d1630e9286a68317dc0c453258b9215a2959c2a10d3a4c8a953c1ad19454a86351848ca52b1a5424647618cea1d8293ac16d273949b60b6929491b70fb493a48cf8d124d8a1bec04306f9231e11293b4918b1e3493648bf87de4a82456c451276d229e22893b8913b074c99248978f124d1244ac511268105f60b4817c832b05ac0ca419b82d6066a449c60125651e4e3c2879283cb074c0f241eb83a607aa0f4c1d303d105fe0b4817e830305a40c0417982d205e20bdc16902f51176224845c88c71124231419d82d606720ccc16b0331065e0b5819684130754104447d889611f2102c1d50409224621492a68f4f1e1c3d34853893e4d2a3ffc8530ffd1fce42987f28fbb214c3ee4849912e212243cc89710f121be44b886e8f8b22543e24889912a2222436c8ad10d91f6645687d8905f23144174813918a204a423c8cf108d1efe46787be90d3233c434488b91b6222a419c8db1065223e45388be8007231c0014639913a18e22dec8930b79223644785bc9117222c2de4849912216f2423c88d0b790efe42483be908b211c1df47bf908a0efa001c7bf00051f163e28002a7c3193436c53d582da4f529efc69b090d4f1e02293c68673114c19c53698f164da2042c16f01094ca622a9328820f1e24083533b8c2e4cea996c45126594ae621092b8a64f1144993455f809a157a93bc16d24ed03360b880cc8e5f1e2c397424783b6091a109c1d9042512ee22a84ba830f05b40c3418982da06220c7c16d031d07ee0eb81fa83f3075c0fc41f583ae07d20fbc1d703ed11c6228847088ef114423b46bb8f1a1aea3cec7890f391e6e3c4879a8f331e243cc448d88a6123217ec1dd05f9151e22b854683e7075c0f941a382de068a0d4c16f035106860b781a08f431e243d0447388a211ca237c45108dd4bde02692f6910b1a7c44253c5809a4f12461c1db11854b9602892e4a62b114498a52ad8bfe4ab29dbc4e508e50856010864904294b3629e85889017046c010427d893e4b32103c68903aa4edc103427784ee0f1413e47e18b224b442d740bf8082075405f87e110154d2e015934aa7bb03f49edc01700f54f6634d9304a7af1ad436b529f884a4a7a9e7c4b909e50d561aa83dca59b00ac9a392cd26954d8e1129363276f4d4c35452f783b20dcc97b421783b2085c10a8355053904660ec811890fb233c43e534b8892197c9db47eb8fd610da460c44b11814b9e02892e68ac3031c2ed455b8ac2156a230c44908c123260ea820691871adc4614219809a07641b982189107076444148c18aee11f2441c36111050d8e02b85da82331a841b140bf817e052c08c48bd8b0a4d2a442c453009e161c24646bf8d7e1cd2430c5f90ad1215e34886ae909b199c2aa87389087236c42183be8003053c00040d9817e052c2a8802b01b1203e14d83dc822f11240aa81168fa3076444145ab8eba2134407456d8ed60dea2b5c56b0b8215b208bc551005616ac44288891192225442b88c108c218d43ae4091808a4f3a01fc76b0b1d000601f844b0aee064c23e811710c2000445e87d1012111d62288474a7ab17f40c453d38ba2172c2c453d187a60ab2191c32306360f729e7d3c3101a4d8e0ea936290cb19243258020901b2034432534b8b02176a461c29904c20164123436f825605921b4c36906de0f7244dc4a50d5d1d663d18758909b213446147979192226c31c47618dae1b6c3cb934a86fb1a2c225837d0afa21943b088951181216e0ec82168f8f1f1c42d48b7918e22da041c01701054d8e3469362a79b1ad436d436386c6085a9e5c7db0fed1d7e12283dc8eb7060c08246378ebe18dc3ad53c983aa1a341a38206a78f07543478206a78b1a5c2af53c388961a2c2ba847ca7830a8498f53b58d120cf49da93530cb509b6136825f07b9217e96c885e901b2254406465b8cb61aa29dfc6990ede4ef632686f68b231124333854f08c1163e2c785c90b214be602892f8a77714f42c653b98e46)) (q (ReplayFast.packedGroup 6 0x1b3c35e84c119b234c46658ceb298608dc37594c529461d1c6858d2b19fa18443ab884b29b205a446e8c37102e4b5c02f9526999734641fc842108820fe43ce94a319960fe466c94c50e8e0eb467e81f5171e04fc0f093f11ff118966938625234a34b2a6ccceb29861bac3d34ac984b6547418b46258c4a180ca6c8c368c4b130466c94cb1a320fe42f08d310f0e5314685841715922e3c1d68441084233ac11b952525b61e7435e87472a2e33f440a881d05e2210c43785bb0c4a1342564c1cd159154a62fd83f92951549e11b82c104b1549602f806b259230daa8bc44508820ae4210951704b1548e36385eb0f25548620292daaa3f10140c5551d905e2062a8ac817105a5452a8dc5312061546625a84d0aa2f08dc675551584b20ef418955138cea4f32a65c7b11a612f2e105939289832f2c69887b11796532c61b84c11a5a53660e38ac889832f2c69894cb186e34641fa94d91a5e17d4a5392db19d6530c37386d51a4e17b42fa879d0e621e1c0b48747298a528c3a28cfd1a1634ac69483e90c2214ec3ab80d70f4e23743ed887d108e06042608556a9b32f2c3d48d30a9972f2c68c8bcb29962e3c56481cd29b234b2a65d4cb1a5e54461fa94ed29bd532e1d692791a4e4bc469485e52a2233f439983eb2996234441783f502ce033c66594791a160bc41c28312aa230e9ca87c0eb02cd54361fa94eca997532c3c9550b8e8a541a424c84911a931b60dc81bd16912f2e5e581bd03722d245e581b9035e1edc5578b4b080231b2a80c5d109e52f2e5e59500aa13540c74d5507880617d43ce5501aa0e1004a805507a9f2540c6368e9aaa0b12d426555038f523a72a80cc8f035a2cd2a7fc0f30ad153ee2fb94faa9fb1b0426554fba4ee49bc017806d01ba0082a7cce9903762cd2a7bc8370ff153d634e8212819b150406654f3875a10f2a11c6172845313633c81f897972f2c62692bb29b2329aa78c3f529df0eb42204c4d9d9e06ec5a64bcb87ea31345e5844529aa53b4953d2a7037606c455752a7a54e2d22a76d2c90c0609bc96d54d58f5e5352a75c0eb06652f2e1d68bcaa94f0fd417194a6a9d314f42c554e783fe0d2a626cbcb29b231341fa935118db17d496d86d5234931361fa94790c3210740d68c87075a111495c82b918da313437381ff01120a5441387fd033a04543d48ca1194a53962fa94a2a9c712d428453c7a78e13caa70c0f30665522631f9488a9bf0eb422254d9a4f24696299863097970fd48d28bcb152a06b40dd8b77181a51fc2fb826f18224b6ca6c4bcba34a2f2ca6ecc0d03762a525e5d1a51796536e5bb81ad152953663d48c0e97970fd42fb8a951822110c2228421083e2f2c5f686e701120b341c0841d0752528c5ee8ba718160bc40ff81150eae0d3c14a94cf904a20e241dd4cf1075535e2fb85f50f523292a6ac7a91d99533e3fe9423811e06729a8c7a9169546960d981ab155e06dc5a4814726a217dc93c81b5166a4694299862ea34f4a4428451a58c36508ca6794d3027e2d1c5a68b270eae2d0c29986e50a26469c8d294058d325012a69c41f29a30e8c21e54cf969a2d0c17186f30a661b9404e8b050a264a5c89b535187ea10049a894cf038206bc5c754cf97f606ac68c54cd8c3a4a4aa65c6c11a4d211617881ff108a5326412828e90971e1c3ab82f11095531620f94c4a98f107c1fc94c587461102a61c41b083a33aaa60c69f090d15ee04786170f0e1bac284887510f61f2c42387ff11c206742bd87a6a97f017c0ef8272a97b185c08a847b25fe067243bc8770a0552eea4a8508a97303440be54b7a58e0c4aa5ac53d0ac952ce21e83cd04e952c62db84d090ef21dc3d354af81f249baa56c3a9088952ae3a3879ca9531d143ce484b90961e9aa53c421088552962fb93e8a947186c3165497a92e133aa50d4490995527ea4884cca93b0f9c2f2806b2937035c0c054998be218b2a4bd49103015256948819ca92720a443d47e58fca0562a48c86d0fdd523e25d85daa91b234c43684d08fcb1f6c3f2548b84e6090436b534b806e4d2aa44c64d0dad49f620f839b24f9521e01a81f2a90b0e8c22254838f961412a40c67303e951fe2fb92d4a8fb17dc0c6547b809e1222a3cc41f0742110299fc06901120afc0cd933f28ef1f643fd5475884a0d5415b4043a8ea01140218ffaa8eb410c02090028b5f15442d7930700562164a1452d382aa154401592d308c151ce546808f150d0e5ea208309072d0616017810502da06142ed5289808e4a22a38c0c505f951be4108292a8db0a4c4128844a8d700bc03f54698d224b0435754678a1222963e5888c8d53229434486a8a8cb0fdc22054639086205412c53bd8c8e4ef2a30c67d03e9226e338889aa8a319fca285447806a511aa2fc61f250d517600281f8a8b70f74393c72705f91d6e017875aa8b300d433e832d03f1515e33f803908ed1a0e34186a8a8ab0a7c1735453864e07e2a28c03908e9513e25188aca89b19c425488ac900f00dc40348ad806622b2a25c4d1289321b444654478ce6511619281f8a8830c24a205443809e4c2aa1dc6952875510633481e8a87f12dc35d483d85e60de21cbc83d072d50f65d887a91765085e0288216a877129c19c54398d2a1abaa13c04d284d50de12e83dca86b0ff40c348c980820cf446454338cfa) (q (ReplayFast.packedGroup 6 0x25c24d4c3a510b525fe0b6816f123625fc0d689a8ab831bb415b534fa6de4d3aadfc66d28714d3e9a78a84ab7b09aca9855bb808e4b2aa29c67d28a556e6152809cab6b0a7cada55b78c32066aadac17302de012405055b395a206ac55b414382863602990c0512641568600980150d225682ad8c4991e35568e35a869d079e0f5433695a326aa1d941bc55af82da05bc47888f7035e24227a4d2cb1e9156b614089b69e6f019c0458f36ab571a7497e55a98d2e4ca2579c3a502561dac1bc4aaf96862abc0358af2ab4f088478955a58e7a1cbaad1c1d92b4319b41ea85d50d6a195c3bb87750e5d567e39e879c91371a5444d4dd59baa3cac3838f0eab270e7c1994dd59baa1ad4acd95931e450cb601a832cab3b1a6c376559b8d221bb2acccf1b092a3c5a24ecf1f093a3c5aacbcf1b1e5613e478f442f887a10bc0bb8c4aab2b00dc9d055938e323c3aac8c17102da00d407f558f8d6a4d52ac6c45108a612ba1b0c361028a220c2c453ff82e205b42e385d501fe4ffc07e55898cee5622ac5c6450db55626271847290cb05c40b988649bab3c3c3898f2698bb2bcc62e80671ba9561e3a08332ab0b3c5c01c8f06ab0704440cb4343846e1e1c12c9463102a236440f87a706860a3a44bc5fb07fe225aa7cc1d129f1560619381f4aaff01ac0bf55718a221784035817f292255c2abec6770cea1592abdc61f0ed604dc2c6557983b60764156405b8bfa016c02985db07920632abbc5e3297155d6964802f2a9555660e481cf150904d6097813500410cb61969558aae7090c15955718bc25462ab7c2d1017955b6213861f026e0692ab5c5e3038e5582ab4c42702460682ab3c61f024a068aab2c61f024a069212dc4270266068212bc25b076a095aab0c3ed00ca05faa84caad03622b1aa7cc1c7037630d2a46c5fd0e8a5582636c5f70c5918962f5948d2a450d161a286252a1231b4a7c55218c065482aa5c6032a95558e3019561880a1e72aafc0eb066955561f182bd2aa9557633a86d92ab719343a955598cfa07eaaa6c6032a990ad61de831485630ad41e682b0a7ab03b49ea553387fa54caaaac23704b154261a286252aaa5422a9fc53b11155426a84953f0c61555e3d48e9aaaab1ec431281b91699554e3db8ed0aaa317dca51554f8bee4a62aa6c0eb2a97101493755498f6239f2a9fd53f234a551e20292c909ce041aaa2c6eb0525550e3d88ed0aa8321b43fd553faa7e323c0dc8aaeaa7f06b40d78b34a54f17d496d528d8dd64a343d3513b828a0592260c6a104250ece3998312868b0ecc31284c1068a4a9c1fb913aa5771af470b513b875a53bc719c4451b5710841734b478be614ca1a2c4c10c4a0ecc6d583452576329c1fb85f728fe2d34a778631234a108427386f3013a386c70b80890dd23b44361913a868b18941d983450f5254f45a38e32aa7b0fe4a3c4e33969606b46524b47883e4a5a1a2c625083a13041d98dab068a2c9c0d682d9190e0fdc2fb947f24de017c0758e3307ce1ea473d8e170d7a53bc2108e07046e1b9c04495270526207c40a43458dca0d12582c4e70c610d162608625076636ac1a28b470f52022c5828b4b2a7710849a8c3f929dd385e1fc92da9b130ae4a6f4b4789ee36240d68b470c364d426c4c4f70c3210746c488dd0fee1e9c0ce87550212375c70b8ca129af108494bc3f729dd375e30d8dd69b13362430d94d70c59362641684f71c2e32841fb85f724de033c0758e4b05e20f9c2108441070236240f0830e868b189430c841d0f0e13041d98dab02d60b0411b953b252e13dc1498b471042209c41281ad0ffa2384650819d0f4e0fdc2fb926f068a03ac3df83e71c954a5e3128089252d54ee11b82c10c3654ec04493518c5a17d49a8553b8c36186420e8293104e20943fe88e1033a1e9c08487551baf18b42e0858c9b572bcc0d68c5d07ee17dc6ee947929de36f42108dab01121b9c27b94a31bad13de30c841d0eae13daa9cc3f3074e1102a9bc049042154d611b808f052554ce0758186a9ab535476887b51d9d54c633c81f6aa5f0e1489754bb88321ba430b84b5011e52eaa49c29329261422a4ec3ed293a1ccc3f988d72a4554560479128a9b70ae422152818e5651c2570d3790f4d13de08a87a7250206721d9c62509ee06cc1d98ae09817549414943b38982189427b81b315e60b4c31284f70366536c1fb94c518162c9c1fb818d2a2a49bc067805f071a043c5dd83b3160a2c5ca96c42129bb0ea422043b3882a08dc0ff83b329b9545635e86c325b62d2aa6ec08f05190ece4108823102e20dca9383b30691302e0db81b30bee2d2227bd4db0c4a130427b94dc97770f9ca8a44f787ee53145f684150bee51fca51926f00be302c0678115174e2eeca9694a3181653145f682d309ee303c3d48c10aa2b0bc41c281e1061e547412d44f78f3a304439887470eae2f74178838507ce545427b552d8d7a1b0c96d8c0ea9b7536c312552b8cf207d28b4c0d522d1536ea6d81b303562abaa92c7fd104d545e1fb94c4a9b30fcca3c52c7a58e0c42a65d523257e0602a61c5f1294534b61de83108c4b34c43128d278f5234ba312c4c119b218941f68c3707ce33f430194cb1a320fe4a554ceb8cfa19e43d046258c4a34c2665c3ad27f9189631287af1a59189631294cb1a320fe408385ff0f3a) (ReplayFast.packedGroup 6 0x34c1f8817c9e3f0ffc079875106650f8e1f182d5086d3c5e2f495608d3317b434c4f1381f23c1e3a685689dff1004a7d4efb833651dc05d4ef98c2604440cc4ef585b2236a706c41725792f8625a85e50b7928462df85c90e9a53fa507c123084e0dd24d3c7470f3523261fc889d884653ba42ac5ef02fd213629380b8901b02e43e987d50fea21a4a58819a900318040c647df8daa041a34cc06702fd0d46018827103f50d3e1a883b7069d020e017818301061d6a330c0c50e4d13f601b941089f700b43358460893b230440688c889173f347e782231fad0d8635a959c805706ac0db8ab6804b00ac7918001093a1f7c78d84fd2b620d849cc88a1113e009437a8f1f0e0213ec7958ef90d3a1a640238f0b1e66122c77f436180563c8c793849d0c8a18ec6ea865f0cc23c5c783826b06c21b6a27ec7df1e3600ac791849900563c8c24e886509fa21343408001004a4fca27ec65f0cc25612012c49d0c8a18ec0158f231e4e4b6440084fd004a1b6a426cf1f0fbe3c6c6ea817302de13e427d8f2b1df20a9405047df893a1f7c34d8f2b079e1a7c79986a31e160f641ea804b009e3be415b8eff06fe0a2c1a386e51c191f7e24e869b1e561a8c78586450c761a040158f2300023c9c9658ef9051600f410288090dea200444f8025268e1b6c78b84e30fbd201600293048fbf1c0478f46b188ca12ca24ec49d0d623caa27ec4e309f91ac601586ff1e4513f678b84bd09ce0c2c0138ef4804b00ac7918dd500023c9c124826f04d63bd4783802511390d8627187171e3d036627186d6805700ac348849c80573cac015836109fa1ac43ba95bb1e263c2c78d85cf079e0f542ea8eff06ea162c19e857701b11ac627e8f2b00563c2c1b08f1b0b9e0f3c1ea85d502e605bc7998099008e3bfc1bf8593068e15f406c44fd9e560d8478d85011df100ae1b08f1b1e4e3754ada802b2b910d8679383610d2a3c9c78f86b11df213f497e8f2a83cf19ac01681e68f83391c3aec7a91c891ac602592ca88bf00549af41e788be20140f345af8952562224ed2fd1e4d0df61be8a8f01a62aa21bec0d701aa2a121b0c695094e4ca2185c65f08bd075625195888327128c2719314800300046ea4117873e0eac09f402380622842000cf2700460002015c69725660a8400a804d2b46084a011c0232b6a1a5c77c802b022e0cec3e8885b1e365684ae3411780561dd479980230eee3cbc38f85cf278a3bfc2ea858d2b521244ada811700a2568478d8f2b0f460df2015c0232b5256d477c85cf0baa00ac77f804d25ee4f0479581170b12129c27e8f1e822f3be434b92e927823cac2808f1a8057008c34b95b51df200ac19d81928057008c34b95b51df200ac08b81938fa2084cae68f1a822f075478381091e2605c41e3816d079e171c1ea83790ee23cbc198879d0612064c08280371e2e153c08b4193804656a42e385d50aca129425495ab2b2d00ae789815102120f1c1e785c707aa175477d816300560de43b88f2f0ad20ccc2a9830b17c100ae08485cf0baa1f4478d858b0aee2fca011c3cf0b8e0f542ea8f0b00563bfc0118efb0296064c78995d106ea058c10e833d2b7a036cac285670aa22fc20c9ceff1df6052c78585cf079e0f542ea87750b1a0dfc79983470af2057c5f9402380563bfc78585cf079e0f542ea81d52ba21dd42c6837f1e661a341a385790046283cad08f2b01b31b9474640238eea3ccc01180371e2e03641b0402b9e1600ac0c995d103ab00d4ade419382e205bc3ba944702b63ccc783868d03260cec0ea8f1727fe03640168005027a15bc1b0c7770eba3cba0eac17102da00dc1cf80fc8327173c2ea816f25ea04fc027858880570f1c2e383d50baa3bec01580db2ba23c1c3bb83371e5e15a42a9830d0f3a045e73087a91cbd036e01c95bc80573bec78b80d900561ddcae895bd000a1dc47898f0b02e20f3c1ea816f06ee3ccc0a2833f0d1a15bc08b402b81b23bec2a8802b08923c2c0ea866d1e5e199c2c8885510b222cc06d87751e661a3438f884d0e6a1f04186878f0d62572c78340db878e0f54ae8833304d6520206cc491092656fc78d40019e4e05c40b780db0002077c33c95bd04d600d4ac08005004607d417f95851e463bec797865f093e50a42a888590fbe4c1c45980d9109a3bfc38f8f3306ca04ec0a281472621000606d95c51e4656d477c800106c23bfc08c8f330af2173c2ea858d03b205c40b9816f1e06064c0a78b95134e057c01083a5006e4c0c3e895990689000606d95c51e463c1c330849d2b6a3be41b08eff00a23c6cad886871e06000413f9394893b1274ada8ef8893b0d8477f816d2bae09bcad78081005e00cc2738efb1e2e3c7c24e814b0c4616baaebcef501463c0aaeac26f2b87139c040436182e2173c2ea816f009a4bdc1b040db81b63c4cae18f2281b7077c33c95bd04d600d4018802303ea0bfcac28f131df63bd4791815510a6154442c87df01b605dc78155d39e463c2c1128f12aba33c1c785821d1e2556be0b681732b5d5716ae28f22ab9f1f1c42655cd8542571a9cacf1b0a023cac34e9394ab9709ac36c55c99df2571e2808f2aab8b3c2c10f8f06ab8708ac78355af84de01ea508c67904e207da4b8d5af02da05bc4b84a0f82e205cc5078a11004125c64b88995038a25824b8c1ad0372)))) (q (q (ReplayFast.packedGroup 6 0x443c14591d2ad434e040d0569f9e223c541168f24814f3f3c7dd80a720ad48ae0ff838d24555a7699796872d395a66b4c8e10ad3b0fec21e8e1107f610f4b4ccd81058a404ab43d6872d324cbc1d4839f1c220844a9b804d034234840448fc8ad335a1c1cf96992d0e4cbc1d48e111cde5a6e0ff9010ab0717f4ac15699ad0e4cbc1d48d80ad2f0e3480a51199f8e58bc1a09118ad2b1bec3c956938eaa1df2b48c7a91c595a3e3d48e90ad1b404410e900ead174044112901cad131e4483747e587e21f9494d568785d60fec2205685863a0f72b41c8330fd15a063d48da4acff02347ed434fa65e3adc1d4834eac871d543d3434fa65e3adc1fd834f083e11021a7d32f1d6e11141a78d491d1e10549978eb705720b8c715964f1de64a76044880b0dce590c3fd434fa65e3adc1fd9386869710a494e428d86960ef4146828f010e1e8c1a781a886970d241a581090f4606a40438294aceb1bacb3a55b58bfa56d2b3ec619267959ee26092e5042201342c75679811202eab3bc519017559d60468294aabf0bcc0f7929f0f16557ab16c0cf2c5959ce419881f250e06940438109051a0ef41a4566f8116185c77d566dacda0e541c58d74acdb2fd41c48baeacaf4d6c39c564fac9e3a3a605c6e71815594e1ff94aaac5b017c0bc560387965892af3c69f0cad557e179929f084a1e34abb4f1f8e9a03cc19a4ee780ca05a478f825303be0cbc19a82ef0e9a210c77387e91e2d3c7e0b48815103a210c3f882ef1e2e0ccc3a68ee68f3f1ec43cf8f1f2a9a1d1c6fa8cc300ca0ffc4d3879d0d7a17742ff96531dbe5556b0187ee9e3f1e7c1ff874707563c7c07586032abe063c13887a09e3f3c7c3cf8747255a3b7c1d596310f6e595c66180672aaa3a4494f936b1e7155563a392ad07fe1e742e382e12cda1faa8ffc5350d8a47fa78fc3ab0f6e579c1798ef30e8e0ffc78f942906660cc40678cc31c5a3ba41f282c90bd205f43f7881b134e1e7435e85ff1dbe019caaa8df504e209ac86255e7abce03acaa5879eabcf579c3cf874707fe3a446618e2d2cde37d403289a70f3a1af4b169652ace31af412c566f8592330c1f28747255a3b7c34c87db10a210dcb36c3891b4959ae28f9666acd3149c76b5667ab8e022c954566590d256ba406c5270bca2032b31c0011e72314c0338d90acc34f2c34c558983be0cc23f5c3e51dbe56243f551dd8a6a147c8ee47eb8fd61a62742cdc11e2e3a12b29c5ff0bf6594ab2fc06724e5597628f80b8acb7022c8545659879a09eab2bc7891de5595621b83e307ca3192b29c3e52bc61a6478b8de2aca30f9434c564f9b4607fc715564d9ac20224668564b909e1fd4ae345d18b82174427a564983ba5822b23c51f23995916264924cabcb1e3412083dc83df0fec0f7874b0661202e30c95e4824304844055643904a0a52affc0792bfd590661f808918e14aa695487faac7f02e4b1ec7cd103958ee04e910eac7310640cd563782e20bd494e563583fe3602b19c6a50e39584e04a9612ac6307b40778334ab43022420c95a0ac5f4444a9b91bcac5b5554b15c81b0fdd58a60f6936cac4f4dfc002937cab9f1c7cae75625a50e014caed5323809a4c8ab11c0e301ea00821a7c109069d588630b933cab6317ac36395b0ac3f006c04c561d90b60adab0dc40d081e33caac8c333066256441ee561985c2471a1ecc3d3078a0f64a0a561781320adab0ac51f0175584e0498020ac2312c427184aeac1f0bdc39755cfab9e4f92b06c331066600d40fb560b8d86378ab04c2f50041581e99d84191815581615f823707de17ac36380692a46207443795aeac0721b4ad7560190d21f52affc601031d57f61ee823504b157ee16d82d51aad57e615795ed056551ae937946b03195056958941507b957de0458efaabeb0b2416a8dacabe700c49f755f180620d7aaf3c40d2bcd57be0248118abdb012442d55eb831a49bc017937cabd307fc88655e788163822af2c0890335578e65a86991da557861ee92b10482195aaefc08d011633caaeecd910d32314aaedc1a5250e011c04d5283a50610daa1bc3fb063250daaecc03308ed575e00b8140ab9b0b6c1648d60ab97139c29a55c98a3e3a8c29a8067239a09bc86455c78116185c0cd55bb86320f72adac0f9031d56c603495af8a2a5462a91c6c72a4556ae03480b8ab470904a1f55a18c26066aaccc0892b2f043c0ca559384821aeaac4c40d081638b494f8e9090c700c4431539987fa4e62ac2c1150c260662ac1c3fb01f201e40c7558181e615aaabfc5ef2ac155de32b9559041a0ddaab8c27704f608f417555598eca1da432b552380d20962a7fc3fd24dd53ee034956ea97b1054a5e533f88324cfa9a9c68926a51276347849c80b705b402d54ed87da55c210bc6a3042d3cbe3a68f2e9e2717f4789402b836600aaa75c1c32aed52e60e89558a95f184cac1542987fa53aaa0fc40329d950461f494b8a8030324a0053ff87da4c1a4d3c3ff134d21561f88854a7e719f4ac053c187de548a9ccc5fd295d4e562119344912705b4449489182de2242330c3f703150d4633c8350863f0c7c33044fd8cf613f29afc039283d4a9e1fc92a6a5430144950531188465592696cd2d04a54c1e2f6957ea60717b43f5957ea5eb187431652bd831a55d403f4f2f85e603e4ac94f2b8bce) (ReplayFast.packedGroup 6 0x325ab96d55527fd5cae71096e71c420d3cb7980808e77108439bc3ff29b918d639d86350e6d5ca600280feae4f0ccc01a8330ae4b003c002807eae47186420e8198ab6f1074adb564bac9610da710d33107523882b90c0812dde431a710d3311c425c7e1f993fcae3b0e348bb571b9e621e4479457198a3e02f2b85c40b086d57eeafd970b1b9d5c5e05a947703295c563f387f8ae271b0c9cf57118a7a5c3e23292ecae1b37cc1688da2ae170b446c041f181ea07c419a570983b6076415754f7a9ee0d22b83c6191df55c1633c86d8ae071d5c3d3474185e61d2c3a095768ebf1e343af57018a7a5bfe2fc84650ac95bf6045851f25525be2b7dc6450db104ce099812d00411a7634e804d05595be620a95c6adef00bc0188334adeb0b7c16c8d568d3b0acc156869d10b55bce2ff9652addb0b9c22148b58bf222d2b75d01d2022087c8075591800a026a710d6eb2dda0ffc1a7959105ca1d1c71092c9218a5bbcb78c5ff0f3938861a78e212dda1d1c1ff929b134e13ae3ce84eb01015bbe9c28c6500ce378a94dd29b2ac55bb699896eb875238829c2c06527095b06197867d0665388671096e72d815ba620d808d0dd6185428a84b529254e7e1f78259273e1e4aafac76b0ef50efe1df880aa73757d49cd8e10ada73bccb698edeadcf1d1cab156e5846e581aad5c5152b555b8e067954a9817022460556dd8bd61b043c95337a66e3522605cc0b10150efe3fe83beadb70cc433c960cad97017c96b56c78ff21f9c0ac56c5a8520f2ca9c5643ab5e378aaccc80b2b323a42773c2372da538861a796db1dce0ffc710964318e2319415f879d0bfe020465680692d8d590e7108ee72db60ffc3ce85ff195a0d3c63280690f361af444b8cb518e20afc661841b101a30fc21196c4a7370b2415f8dce9c433884b218ee707fe5b6c1a788970f361e7435e85ff01024e6c6e78de32bea019cb63c2e92189590e1a78e21059a3b9c1ff96db112e1e6c3ce86bd0bba17fc9cd8de32c8637d2b62c2e7087d590e0338527069e225c6f4841b0dce203467088c91786034cb0787e90fde236443688ab2c852036044880cad8702048664e21869e36b40328ee707fe5b6c44b879b0f3a388435e85dd0bfe3c5caaa8e1ca7370fb403282bf046e5b2c997d62b04b13b9e773939a851b106c40f883305193b9e9978ee6ad230e2c21b4ee7869e3b9cb6e5589808e04ea773d69107e65b6c1a782cd1dce0bcc198833303be033cb628df32d760fb4b614ee7ad220b341f996db2dc608dcb638e8f08263b9c3c38ef29dcf01941f681691dce033c0bc87e90fde210c40d82ef2b12094ab71c34f2d225b146f956c3846e5b0c0bc56e18c3e06a2b6fc38d02b15b7675b8e112d8e373ab6dc7472d814dfe9bf800506bd5b06b609330adb3106c0469544adaf106caa256d588464a1ab63c065046e0b34b6356d387de4f049cf9522ada3187c09b81a8ad9f104c20d8e90ac0f1ba4b0356cd8a2a236ab65c3ed1e2e578ab64d5df2cb95b16b6282cd2d921ea466156c9846e0194b63d57f0fde206c45f56c59be61ea46fa56c3ac56094ab53c7f32d4d5b061a796bf85ce1112b48d6911c555af620c841b1a955aee6f9806519815ae666180651be95ade81f90270456411ab5ac5d30b8a159ab56c7ef1036095ab45c7f51015598e11b881b04a55736b459014ab23564415f82c51aad56466b082d11b591e7e28a879ea5370ca4aa547eb8fde1f643cfc08d01710d3e1a796ad2b9a1e7cac8929b0d7a1b54137966305720e043f58c971d46019c7da559187f6552c1949590ad6749c405e566d8bd25ad2ae6d6ad2026572617082df1b011fae3d8834f0f121faa94dc9a7069d4776b5990588f3f0d3cb5695cd2d6e1e7c94d834f0e8e4ab48ee55918c064b2413787a0a5375644b36929b1b0156463a3823d0f120fec1798425066256441359338a537300cae4929a8f3f1e7cae65697882a3beaae4cd810f120fec94f85c72d2e00023cfc34f0e8e4ab4b56954d0f3e325c15c83fb2b921e6ab5bd5cd2d5a0baab5ac0d302f91fae3f58cc2ac3309a419755cd869e1e24ae696191baa4a7ab4bc6bd0e8e1e82b0cd6192d5a1e7c1a79697255a3a8c6c082df0a4e14d48e656978e8e0d3ab0cd6972cda5862b4bd6ad1b02300cb4b8e6e9797049c5e555cdad5a5734809522b9cde48ac60155cdab9a36041628e10ad5b0ea4b5656b3a052087c81e56b188ee515c0198272ad5f192432786ecac871d1c4d386bd0e3a134435285b72c861dea3a7c3fb0e9e1b443cd56ad888a0d3c1fd844107965aaab17c1ff2c5d5aae1fd8747134e09ac198568fa9ea4172b0ac1ff2539583e033817a869f58541a78421266157a61f88698a5370e34737434f869e4cc28e1c3f125350d3e1d4834ea233150c3b187412c1d0d3e22296150846107c1a7968f238607f426095370422013488c933701125a428e1c34f2c2a107c211968f2d02470cadc95e8a3870d3cb0a84232d02470caf4d3372d220224af451c3869e585420f9681010e1ea471681ff2c5e471437d91c304d65a32b4cd69903315aa634b8780ad3b1054ae396998ff61f64af656878a3e3beab0ad687266157b604596148abf157caf681a0ad0f0ea495c932f2d0e5a741d49698ad4f235c3c956a5a0be1e4482d56a3834a011c94351d3a376)) (q (ReplayFast.packedGroup 6 0x2b841a94cbb9dae019c65d578398fe019c72a57098852192c32886ed2e115e0632586510dd95df6329801f05f95dbe00b800900f95da63d895af1d45593600b807cabbb0fa442a817901a230a2143c387061d050e1f1834f050e314c6b6964d1b4a33441f495b70fee1f6caee97692d02050abb4cc53069e35b41f48cd12c9a56dc3fb87db2bba0f8c1fa87df0f52368a426c2cd10995d761668c0aae071cc418a55e387d25d3caf14d918c225c0a421c6e709ed1fae06a8cb4850f0a1c1f188431b22330c71696810fd63b7ab40c4030fbd1fae75c82c907ca1faa6c8c2871b221ec47084d9187c6210c20187df050e0b343d8834f192e390c75183e90fd7019c3f5869890874cc4143cda52d02368cbae8d75069e35b417887871ac2106c62983e902d2108c1f183f511921f7c5d78d912bba03441c380670fd21fbc3f688430fb220bc18987310f3a16fcb958527051a0a1c05c575d88460f8c1fa94d12d02368c6b083e305720d3c6b68c5307d20fd43ef8d912bba019c3f5c5270fd552a62fd94a8aeb70ef4177975ca9e7108ca79573b8fa602f2b68c4b50a2a1422b64c6e50dd238b2b38c0d72e7515762ae8100ac370fd422143e387c6355aaefc40b08223a429eece431806431406893dd22890f8e1f18d810f623692367c5ff0d9d0c0603281690601536e04095fb218952be29a90c8a837035c8564259acd63bd405c83b90b661f4c3ea8873102e142437d8258a737022c690537f811652ba7b6c7450ef93dae398941a9b3b1da418243e398a60f8cbad8cd100ca0fb4b7a8d9d0772022c28f8ef5017217743ea8e171eb3205cb384d9d87c65bd4bbd8cd0983f17b4ad743e3aeb60f8c60f806507da3644aee85ed0d8a555260fc42107f2536c1a78d6d07f217fc3ce806507da367478b817901a223243a28c1e9b3b0fe42ff879d020e1af403283ed0fde1fb43ec881b105e09641de8731084223243a28baf1b2e147c068859901720c4c6ce8087070e5b446ba43e3aeb60f8c6d68f5919c202241668f6d18ca3dac174963a9edb0d3c6db8c6507d25bbc6f186990a4e49ca7b5c3f9069e36dc2ff879d26761fdc3ed974f0e8a37a2447c3f90f390f8e1f195df1eb233cc708840f18e201949cd966a8d9f1b3c3a1879887c7577c7ac8303a7360ba418196412c750c162ff81070f3a1b24367888e86074e6c7b68f6b046e0d3c03290c526fe443c0448d031a42586c182885107c60c0618083028b6b02240328237060a1f542da87050171577e7ac82d92ed23d641a795df1a06380411b8e691817106460555dfabbe3d6403283ed2eb60fe4bbe83b92ede096440e87cd2d915df6679977b80ca59aabbbc41d2cd55b6634a8656abbf3d64aef96bd0dd216d27accf591aad51be3a287988b6b08dc2da946ea8371af43cc45b580ca1f6c18285b52ac10c0e03283ed02d255840bc85b506053d66bbb834f1eb2437e72187b11cd13d66bbb939b2eb63cf486f8f592efe08dc0328381283655842da830510a20f8c6c0541baefe08dc1c087e90fb6207c42883e32db23ae28b2c4272da13cf679e90df99861ec464b4f3d9e7a3d6670887b11c593cf6032816905d24e6c11b977f2f0217fcbbe91651eb23cf418090dea2cb5dfc11b806502d20f9c78b956102f216c42da830511ba2144bbd916506070c1c181941b04a54596bbf83e31d721b9c3d387452d253d66032816907ce0d3c3f787db1036214412c82530d7a1e643a293db1eb2035c18383e31d553d668b28f5906014f6e01793db0eb55e06bbf823700ca05a41f380811e7a437c18086991d461ec476f430187ce0c02bbfc40d08363ae2bbec23700ca0f9c9cd85ff020e1e7435e8259103a1fc478b87452ef73ba43d88eaaaef3034406b8c1eaeef5d6c1fc977588465bb2983d5272c564c1abb9c6bd0d8a041c65656cfad9e382420b8e2caee308dc03283ed02d209641a1881d0b621fc4ab0576f8d7a1b140838e1caedb1af436281071ca95dae1fc8440860b0fb40b487db102e1efc0bc830504a55da661f8c712c825b92bb3c41510661fd41a4819503fa5d9604382acaec70e1c1c88e6eaec3431c8a393dd805e4f72bafc4130dce184442543018fd21fbc421881b06015d761bb81fd051d0c061de830104a522fe11b88beac6758cc3c1575bad02368abacc41d2b8d5d5e33981f8a6d30bec39f9368accf10741a78e671be6078416f975704ae1c44b335757883a18641a78e6707d2205440e87f50fe206640bc97558212033c0ae557f90261f5a3f2c6c32afd0a5606887e485230a541dc8290aea71dac095856d2642163aba8c7490f055d3e1f485e901ae05f2b86ce672e1a37ccb5d81e12e9b437c9d2920cab0b1054ac2574b98520344ba181788e531ca4ba4c6930edd5d1e06482fcaaff0194b56957eae8b00e4a1253bda77a0bf2ba1c7ed105e0c3aba0c82f0ff15a9e36196a6ae7f5cfc71a839317e95cfe1c6838517c95cf6b9e8e35071e39bab9ec3850712390ab9dd2cf06255ce646a87f12821516e0b79537042201340d480110b9a516ab9bc7a91cd15cd63a48656a53b38ac779841b25395a9e2f783f12d4e215294ed72b1c56593c779929d1a915cce13c82752e6300c4a19572b859a0b7c6b04e218032002c03e434f9c425cac964834f2ca617fcb7785350a3e4322b97cdcf00ca) (q (ReplayFast.packedGroup 6 0x368c71593330dce0e4c3ef8e8f253a593c178842315c249e47768edd0c3e149c943828d010e1f4c05d47df88360c041fa83a3270e4cdc30c80892d0d050e18088450fbe0fd4a5494df02860b7c1a781010fd645123efc30105c60fd442287df295236ac464814305be32b4af18e850fd21fbc3fa87d9017a149cbc58e1d101634da7bfd47710993a16af180670fd25e2c70e968b1a6d32b60a182df195a31c461f96410a4e106cb834dc18836202a6d5c3f529520d3c08087eb1fbd2dfe39896708fd71facbbc8b7e8fd703443f5484582860b7c18083f50f5233046e094d31d1e0e146d587a91d1e0e1416f83f5069e4ccc0688d61266e108c422823d0a3e3a1402f92af04e619e40fc80351fc93a16b5995dc908b03443d48e8f082e0e1417883e902d21e1c715964f0dce211457082351dda187c14687e9102205e4a5f822e9b831ea4660814305be0c041fa82e31c565314373929d1d1e593c21182f1070a11041d6933301a22b84776861f034a0a343f1c1090fc65b7a6d6d2912da136ae1d691c686031ec41804d979b561102500d4612a561e6a181c05f25910c06180834f0606437cb9b8d6d1cce280471a8d9708424a5c5f2973f1b5a340cb718d609b5b1084ab1878907ee05b4a06954b063e1b941ee829b2041365e173940d2f4128061a783f71b6e27fc50096f50746534c9c382e71a06107430c966b00d239547bf81092d310c0e18096f5069e0c0c6c082ed1b9e4cc40f08ce1aac651848d743038f525bd41a783f706061084a8b929719c237cc301952129524b24bd1851f002e406c27392bc9ac3105c30c8d57821e32d2670d29707ee05b41a783e719c21e2430195632a4252a439886bd1aae0784b9f8d6100be063c067831f062e0f746bac831046a206c12a4d61869e5cfc0f087cc9aaf1cc43c483e707ee05b46ba8baf1b2e0bc41c380d5062620c440d954b25920c7c02f95fc99c31ea41a78da303c25cfc3e6805f00d24b5c76e4cb5ad8e0662605c76b02791f3660582571032207440987cd04661c5cab74c0b8e161c44119957f2add0c0e1fb96f5069e0b9ca0694d32d9e4a74ab194610606355c6d68dc12c2a3382181c30309d707848d743039ac2334411b8c0a86035bd41a7830121be0d3c3d48e6707f236dc63f80652952397478b87ef0fb25c62180c3010f52050cb7a834f060643842758c972e7a0bb46e7972f1cde07841788cb51d561d142fd87990d7a54ac5dd90d3019e0204274856a996b0fa406b97431e2d13ae0a183f9295213ac6328dc11bd20bc41c285e92e9e59c43f7873110da1e6c3ce86bd0bfe5bbcb2144eb87f252a4210878902865bd41a781e107ce3a14bb98c8d196a0004178838509d64e1436785ff03ea1e7439883111062206c12a823507ba0c7cbb583ad16fe03547f044eb870a0bc41fc94a9196a5dcc1f381e11e7a095c5dd952b103203544178b7f06220eb439884eb21a93a161f3814303c20fe4a5496f5069e019479e86bd04ae206440e882f0fe205fc74285dd05e20e143ce8731062143860a1834f198237cc75b96bb1d1e0784178838521c20eb486393a5236143861f4974a8607050cb7a834f0606531c1768dcf2e5e536c0f086cf03ea46ba7bfc3f907463674182820d06f53cf61fc81070f360204a3090d70e22382629a903086070c043d48143069e330475b96bb0746531422283c3060616d4b3393368b6b283c14f95688607330461480d107265d82180c2e72dea0d3c3d4830121be38046db8c7f1cce0fe485986e708365db4bb88e3486035bd43d482e702861e1c1808f3d06060fe485994a92d9e3dfc1d690e1070a37046468e090b6a344a870c3f902860d3cb9081070bfe54ac3ce920d0e6207848714f7fa952050c1a7973f02023dfc8e343039b9e0c0c70850b387f2534a79ed6f505ce1ea418081430f0e3cf4b6790b3192e373c7088e6f02d20fa43738237108942ce0a1834f08460fe4464843f29525cfc0808f7fa1c254ac7bf879d0bfe5bbc04090b321a60c348734f7f8e621ddc87181e122aa483cbbc86ff18e20f9c7bf50e398ca37046f482f12ce13dfe0f082371efe4554422977919194386083879b2dde02043bb90e30e16438279ec34f084e5c3464b8dcf2e5e3cf41d293dcae1b0fe4a68430182861e1c1a78cc11be63adc715816907d208dc373841b06022114b8683a31d1d5ee61f08312af6f55d4b0957b584de0ba2ab9d2c92aea4af49be9572a96f52dcbd557b38ec6150c2c457b1846e0afcb7457af882a107474847bf846e0f9c3df540d87ee5032bd6c6eb2da15eae1f58792af53033c18957a7870e0c4abd2c007002e040abd0c34f1b6e340cbd08e00af47552caba8102af4308dcbae579f8ed61df2b05c6c12c15591e29a9646acc35984ae3559f8806567abcec38325055e6e958840314e55df653a977d2f33100c1ee57978cf21b5ab38c3e92ce25d3abcac0190026025abc9c0170022026abc8d3cb28215e3e1c3834caf1b0fd4a6242938526524c41085b90f7d4b3e9679410af17387420c8d36aec700bc07e414382863692396c1090226069430f8eee87c71cb42a282fc8287050cbb194a707c55d8e3d88d80ae67100c36a973325594e3ebb1938eaf130bec1bb578785e20c42bc2cd2109ee3ac276bc42525892b8620b8d910eae044c9bd4353882e) (ReplayFast.packedGroup 6 0x5e9a5e9c3e705e2518a564c3e7159106560ca93308faf1f5c0e281b9187d1f5e64b81ad1a4116de70881cb17a506560018195294e2f943d48e2b059a16dc1d687d68b6f529c71586e70702108c1d18e8f2c9e16dc5fa83ad185116de74782f10b6d2fd620d8ae11dda187c0d292870212021c1a494cf05212f960018195294e0fd4222844105721024211841f0f5235247478e2b2c9e06b430c80890dce330427b829124f23bb441388251dba1ff447085272cf606743d381090eaa0d042c78781223e50ec9174bc381d65864a99434d8e9a53820cac195075a0d3400184450f5235240d68cc107ee365a53dcc8d035a344a53bcd03035a31fa46fcc53035a3342449ccf3035a31c21a6c195075a224c0ca84232a724c4422083df0f5237cc7338e8f1dda105c17886110eae368c0f083850dca1e9c46e88df105a20dc18797550699239e11b975e912706541d09479088a0f0c2da82e6832b000c0ca87a90fad204668181b317c920365d781b319a11f5e61481b31a911cb667981b317a50a5668981b317e90656001819507ee4e1c14a87a90b6f0ea47334295800606541fb940d05ce4e1c1c0842307461ea453a8a7318523a3c17886e50a3e2b84776861f034a4a1c09782a52c264244449853484672ebc0df8c52845f2f940df8c7e832b1ea40ca41fd978606fc6324195985206fc660414398e206fc5e9410d991a06fc5fa410b8dba582c28f80b58a6a423a001c34f028639a46d282df0e5a352c0018eb907c2103c1c7964a80c31004aff400382861cb46a58da505be0a541fb8ce1016a5484b4086bd1dbe000c33094a7259251e47748e2d00be5ebc4064003ad023b7c29395210d7a558c30187890f1e0fdc0b68d4b1b4a0b7c1a78e6918560e4c001823d05c610841ee8e1d05de017c05e87d300c253447484061821e5d9a001cda51856149c2168d4b05be29dc53d8e2d2d7a022477d80bb0b6e16c43e987d50fea21a40ca84cb09a20434085802700c2000c47387bc816b338414a83f702861cb46a58da505be0d3c7348ef307d602d43309279294e51e47748edf1c5a3a44bd787330d82203417883852dba017c4688187105e5ea205ac34f028639a46d28c2b07263bcc670829507ee1cb46a582df1a5a077c05a8e2d047a0b8c21094d31d220bc408797670fa62044119822f0e2e07f4bb280ba816b0d3c7348da507260fdc6a596bd011202d46b6805f29a60e8c13587d72bfe063c76f85fd0d8245a477447d79cd236941c980cf28b200d43eb81f9022219ccafa8eee9a5b0d3c7348da518560e4c1fb8d4b05be34b411e82e30842534c1398e9100be01e4178810f1dbe5d9c293973a9a5b30ac6a58da51c5a5af46b683a31a5935b61a78e6907263a44acc82f1021e07fca7b4d2d9c5a02246d2834f1cd23bcc1f583f705be34b476f852701763bec3ea8613119a3bbcb6e87312f3d34b67348da518560e4caff80cf0fae04240888eef0ada4c8401f47d782b25c540ca40b581120d3c734839305be02d4b8b87d30fae0424088810f103e204c7778e91074615b40fe82310dfe0a42670cd6d052b050c3968d4b1b4a0b7c1a78e6919860fa414a8ce12d023b7c293869900ce1fbc3ec808b017133860a18cc3069e0a541fc8e691b4a37d40f096b905be52a479e8ee90d7a5ab478b42958286330c3968d4b1b4a0d3c7348ef30fc637d414a83ad07ea36941a78e69294e51e47168e910fcb02241c2962e852b050c1a78e691b4a330c77987e31bea0fd43968d4b18560e4c14a810f298a3a423f1c2df03c21f92396c1431b4a0b7c67087e31d0a1cb499847e3869e050c7348da50e5a3ae41f08ce105be330c69693308e5b33840a183f50e5a32b49c39279294e3b7c77986c10bd6149c71683810846369416f83ad074630ac74896cf03fe3dac02f818d030e16fc06781a52ce61f8a7b5c0bd2cca1f52396cce10286369416f834f1cd2330c1f4872d1a5b5a0476f88458a4e2112396c143084633841fa84410702330c779834f1cd2108c1d683a318563a44396829499c3050c6d282df069e39a46fa81e11a5a3dac1768ce126613dae6968d6d869e050c7348da51bea07841fb851f1ada54845008e01a592572c8184d6d869e050c7348da51bea078477986c3201e54ac80f4d2d869e050c7348da51bea078416f96b919861f947798d6d1d720bb41c787cd185634b4aef83a52e9934b666196b9069e39a46fa83e72caa4c0c4288edf102e20b42ff82571ed634b26b6cda505be37d41a78e6903c2330c3f28ef32d72232461587cd83c20b7c1c987cc860349e472a4143869e050c6b682df0602437cb9b83f51cce1e24b408e550a4e3f946818f7f02da558c86a8e01047a1084171929707ba42cc5f287271c6a03240878ffca1ab186420e82df0fbd3dfe1a78d031caa5e0c40594a71c01202e20e880b01123dfa7f2c34f2d0239541fa94a91cba17944648cad17ca31fcbc180d3017a49c40bd4cada83e50320a1c7b10602050cae49331195a3a16b40941f2c8d38760c7945904e536ae10f908c9a6f38446c083af2d1e48aa656c3012d023a8c29395c9192e0fa4422c69900ce5aca146c4171b21050e1808143294e5cac809414382860c041fa87a905c60a341d69387283e531494e428d8602050ca0f828c8fbf022477d428d86020b8c15c81430f52))))) (q (q (q (ReplayFast.packedGroup 6 0x17c93780cf07460ea47488bbb1cd106560658003198606b40df8d4b1856108ca7880cb0006330c0df8c2b035a352c21195391cd24c4477985ef07e237d4b5c82d90d8608bc1d6844508820f0c6d285b503c23a4412b82f117760e1440c881d019e035c417886f1dd20c44ad787311dbe1df43c1872910c104b630a808d2f59032e3d880ca821b08cc21497b7063e06841ee82430241032e0658195025a5484964826502da100c3c495632a96083c18f83dd021a39bc0368a29145655d40fe80dd00421b2c33a86032b3e195c14a84290dca4e6cbc2812904950a560868a2b032a032c09695210d96558c33a8a290c06567c32b92c904ca05b420187892a96083c18f83dd03fa55347218e6f05e201b4aba80dd0042384421586e702423604b9e82311d62092e24287670b1d08c620b87571b224de4a73420f819604b40ca92c900da04345148a2b2aea552c0fe80dd0042548436595630cea180c093c127074a567caac8657041e0dea0fec10d00064dd40658195025a5484964826502da100c3c495632a9607f418f83dd0852384437382cd283e1d1c69b41fd82da1e2421383dd05f20bcc0a1d4a92f4504b6086819501965a04751852708061e1c00184470fae325c0b480670bda04b47378417028610a4ab286150dca12d47588d9111ba21a442384d10a761af499c8eaa8287043400181950196111c3eb8c971c220b3437384032d023a8c03385ed025a39bc20b8527145228aca548eab02860614721874f07561d1c4d3879d0d7a1b2c2e085bf03fa364475881252232162caf3858c83fb23844559632830b0fa41544143882e1fa446c881f1b223ac4ab380872c6a0a42096d5692526021c2df860525b61af437295af271a5b42065c10d032a373c1188405030a4b2402f95fb2a96033c0968e6f019655347218bbb1b01032e0018195021a57ec6e782312ac610140c2954b019e4b2402f812d1cde050c18f95210cea180c0b6878926ea300c2db84290ebe1b9436d94a90e8e137cbd18e4301964e3c178861f15c23ac20a1c4170e6207f43a38e42825b065411892c900be558caa5832d021a373c20281852aea28a4515812d2a9a390c1f38143046654846e795fb05da36040f0939b2236147c9be84e7206108ceaa580dd2f6e55a20a1cdcf2bf63844174977f046e549c0a188151a42207c0449544825b06540018231021a28a45159375084e4b24ab18603080a05b43c494a90e8e5e8c00b8011025a0be495e96a103420f746ce82a706fd08c60868dcf2bf6065400184470fae325cb97816907da08c421495650c2a1b9428f8eb1046639bc20b8d9111ba205c416829507fe390c42582f10496095c0f08d80855317a4a4d424b87da1af4362824b1d4617fc3cc87310e8a0c5406b8eaa852b043400187d7088e08c421495651d620654afd972f0dca147c1198e6f082e364446e88690fb6373c64b83ed030a52a475585e903025da406b85ff2956390a119cdcf2ad208cc1e183ff1c860bb46c081e1074a283c15490e52be2484a119d2930b7e373c96d879d05da36043a38e432a56078486995c3206108c60868dcf192e0fb40b4972f00061f5c22395fb032a3844174977f046e050c7378231030a0f04ab28eb107fe239c7214231846e1b9c1a195270c222054758881f2ace021caa241858d7a1b140838ea282873844373977f024655a4ab69293010e3ac430295450de6209c8ca851f251a21e42be850a821b065400183f9021a51e411994a72d9e050ca8894a711260b3437383f928f229ec1d69351088a0f2cb5588df14ee07fc1c282f1030a0a5413785b901460a444118813106e08c4a7386a50eaa1e022dcd0dd29ea43ba14ad25729ea48c20c2c3ad26a20f2c22296ab079a0fe4a5496810f121af470b879b0b8216fc2e1816728b209ec0c2802f2c9908ce0ca810d2a760434117c3ad2d7d07f61f382f10f0e1b9c11b952703fa205440c85b911b2207c41787a7051e0cfc18941fd846e0bc41f3946d0146518a0a1c195119204360ca83f900062f940fe94a7021a558ca90941f259232b494d827108861cb420f82cd29521ddcbd1880d002208448ee410d800607f4a5381952d022f941fc87890f1e18cc0a1816f08461b9cbcd844304660a5408681ff075252a411781010fd620445cb86cb0da2098413783dd2efa305c3ce85bf2d46069410880c9277a458260bc16f0f120f7439e877328b61c9c32b916322c242c406487570d36163c65d4b97a2be53d48b9481188460fe435e870b1c2e1e6c2df87772d4608448ae4295800630a40ca41fdadea000c0ca8be5070207f4ab195212a964b2494d87310d7a033c02f8295172e491c4088ac910192e5e1fc842108864a6caa5956302da1e241d1831f07ba52a414c97a301860682564c1e115910a56964805f2a96033ca9086bd2ac61cc45f2929b07f21e1c5fa872d248e204420d8b97052a107cb764bf585ce50320fec003032a2f941fc863303fa108c2218bf50466305c614810d075252a41178a0102021fac0f08bbb014643e437282a522b130a61d18be4982f1af4bb986c5020e06fc60b4bf5800606541fc97750c652f961fc8787088a110415c84090846107c210872d0c660a54ab19521283e552c96487310d7a491c067805f172e1d1c4084b97846e0bc41f394632a4e05ac40c8b97105e) (ReplayFast.packedGroup 6 0x1ccc92e4d599ab2446e3d48d8ea1bf0fcc67984409ab343748708d591b471ea46cd4d598b4a50f25d8c7710cda437433886ad0d26363486f8d931762368a62accf32a712ec686e863d22362ec48708d9908b6165c6cf93112946334c2fb8d5918aa06b45754d59a3da1b1437d8d5923de529c377511b8b4a167c6cc8d9f21f317c4a5a50e18be243826d1d0dd1b4543be3628d58a1cf4d6c31a4da39b4643963d78da6a1c7528c3b750df8cda19c4356877121ba363486e90df1b4617cc8718d990b2e528c6cf50e38be643862b285c90c59437e2cd85a11b3e36642fc94b4a1bb0fe43cd50d58bee063a869c5f125091ca600380050e5142c68e19069a79606627f9d41127963be27f2c2f3073a53827dfc695090d3eee04791a69eff023cb03417d87d205f27b5c41d0339084e10982110c76517279ec5ed2c1d36a60da8da8821b100c0864819882a2062797c3f7270d3c7e1fe8f2e9ddf17c497a4ee987d253aa2bdc41d0af53ac63b585889d233a6c2d38c049d0b3a142d385a31b0d3a165d585a1174d39be1f6817e9ccf04ac01f4e2d88120f72715c3ab1e3d08560ec821498ff19c463f46078c1618343038d469c3b19ec23b4e118c16183456a4da9881e3be26cec04d272102ae0449638814b029c05280ab1f7d364621583dc816302c47d84d81809e12326b6c00f000a01ea53dc6a30cad29de8098a771f9113a62748a7a97cb2f947e44d61a0b2414c24a90549a6f0afc6e94d2d85920b546d74d139d3a16847574cf387960f041984ce1802e002403f40c7818e03fa668c21b208931c60eb8c7099870fec13a962904f1330630187a099775bdc9b64c9787e64d82646c05907b923fe1fe95b48057188401540e78a82039a455c8ff115531fe019847498e3076c13a4c538bc2177c74f4c3fa62a11bc996867b066930c630192c900a64af2614c66f0ce60cc260bc67108e9300e64d8ea700ce2d02543ccb90b462e0a4e7c5a31c49237ea2b8330805718cc01586210c662a1c0e18aa2805700ac0d88a84854f2b540db8aa0815f237c15380af01663eea46fc8df202523fe47f8223045a40fa47fd047044241a247ec06718610bd617a88ff057a23f217ac2d50592273a073c2f501cd2f9680980ab2035025e0038005012d2f0e1fd95e0972f59149294ac98cee11ba53dc6772bb129de0528fb4945701a40328c3886430c84add4a29945228ac815821f2d6d28ae51482252d6d28a68199069043a5ada507c6212972111c55681c31525237e80d80b11f6922ae81e9059044a4142449c1250b1506f6a7c9509039206f4551486f843a46ba415c06718b50b0e161882a90c30ff40b692b12c120f72425c28505024712415c84b105621846a8484b9b5235741688b028587212c161486b808e058a430c2bb057e2b7a161c2c315de0b3c56c484b85aa0b2416d8d4e906f003caeb46258d8e0fbc31242c3857a0b0c56b482b858a0aec5784823ae9e4f2cac2481d8022001408248198c2604540ce48138e7e5cd22fdc5fb28dd204603586c52d5a4ffa406d2190f4648723f5c06b0d8a4c1a3bdc6c517751d3e8d8948123bd1cb6ab195132a411cae0f082d322a91ca697781668b73171c95d80008b6f06ac0688d60851f1b9c30c816b05e2105c3c382c10f7e08dc46e87f710421e9c0cc8347051d15f6374912889bf19d4aad86d689a30784721445fa74a521c0c3430faa3a0c3a1d9c66d0cea1dea1a1c5fd03190cb637f911683435e540d08656862f011c09e431183fa5622154c6ff22f503a603980e9030d0a9e7df80ad20ad0a5639980d71fe5099611e95f8849750cc0fc86790f3508ce0039590841f001c002809883fb005c00880968343117c00d8096832b19ec3a9410d8da21d0c3cd410ba8c254ac3cc40b5a18a078405a40cb8e560bf205ad3a5235d000e00180cb14fa29e405a810b080a180cab195212aea552c96487310cea1af4067805f021a5a04365806d1dbe0654615954d031603747348ee9004217940d08eb907c256bc219886b024e20bc9528e908343042c05a8003019604340ca9511185506560e581b31d7232b46a5410d816a000c085954b2aea558c202816d0f12032c53c8a7d1bea0b640ca8c2b01ba068475c81b91a96043475c8df52a9a39a41f3954b2ac64b2402f80cf2a421af43988e2d2a4e20644178433062e07846d241a1819637d405a810b00060b640ca8c2b2a9a39a4964805f2a96033ca9086bd080a51e47488bbb1b490656964805f2a96033ca9086bd2ac61cc420281cb03663ae46a5938707024a6c6d28ac91cd1042e05a80cb0006330c0d681bf038a352c61588c91d7102d699880cb1de6065408580b5294e38b46d283f728f23a44b6781a124f23b7c36085eb075a4a5ca6f83cb178639a40ff83eb05e25eac1c288cb11a220cc41783492eaa0c4a05ac0cb1de6000c0ca810b24f23b7c29394a71c5a0b341fb8c2b0366352ca0693871b4a0e0421192791dbe1b0471683f707460ea474896cf1cd207fc1f582f1016a06340c385bf0bfa033cb398ee910560eca05ac26f0169042e0ca80cb1de637d416c86c30216198477485e7034207f411b94d71c5906861d681a083fb3bccb6996cb273d06863308ee90e621cccb628e688217032c7798df50d860b640ca83f7000630ac0d98d4b270e369408592d70c02)) (q (ReplayFast.packedGroup 6 0x1e343c585c50f12174c0eb85551e6a1a4c32b85652e36153c53045559e623c64079871f0aaa3bf4a2396928aab3cc49f2855510b222ccb8d873483273c6407994591dfa1ddc3b88f151e6a15d496940f38c661f5c34086930d2e5d142489451032617341e883d70ba61be4a2380f306ee162478e8f351e0a3c54786857502ae0cfc5f947d783261f5a380cf2d0e0e3c4237cc5c50ba63c1a319cf250326126478e402b8c6600acad98a9c888f111c5078a9d167a070455b41939da63c64340869b1e5a12447668f250e023c84340869b1e5a4d7c33f8ecd1e4a0f6c1e48193115a1be413c4ed3893e3c94766c1d70ce63b3253dc78d0f16114c53d40d98f1a1e2438d870f1e4203647944ecd8f1a1e2c22996d89d871be47964e958dca386a72ec78d0f123972748c78d2b391be63c687890df23ca472ec26b2e091f5e78c84931e3900f601e9352837b06f43eb8ad1167a06bc55b4de99bd23e2a72ac7670b111a063c6878b03ae114433f86568cbb114c3c6878b03ae197432b86810d364fd46f4c7031f451a263818fa88cbb19e433e865d0d121c3c7c2465d8e1e19747d54de3a8a214bca2b4dd98cf6434a6e5c0ff2a7204126c5c6c50d862d4a0c3c3f7030d35660e286988e9f023cb72408381061d3a401c3ff0bea52aa3f2c61d084606920f5c0290cd207aa3e3c3272e61127610e849c8b0b1614a60479983c61d3e34986ae8cb312dc2794635937626f41c189b88a6309a4af945298d1e4d720f2c7a91b09078e0f1874f0ce219b4339863d0cb21dd43b886930a621e640f286350f8e14a43768ecc8f8f1bec37690368c6b1bec37690a28a5300b42a7830921ce51020f2c7710eea196433986710e9e020c0f1866d0a621e64831902d20fa1c4c184905303ca200c41f88b30c6a16941cc87b11ade269c6d341e58a5207923ccd06b213e40d483c854f061200b431a935b03d114c63d4845b8f6e36120f1c0830ce219b433986ad0eea1dc40f1845b1ab24224917876b044e0874b52879122ba59ec826445b8ee21dd435686730cda19c40f196891ab1078e33687750a62078c22d80830e9e19c433986ad0eea1dc43f28c051d22169475690e11d6d078e22d81e30f321ec46fb47998f8e0b743ba90510eea116c3d887988f8f1dd4336874f08b60bb43d885310f330e3c1c48e6b20de3a4a298d2c11d9913460a78ffe83c70b743a786730492134429882ed0ce219b432c877120b6078c0f086c520a6417c23187c70c6914c616e82ed205113463b887750ce21d3c16e84d1086614a48e4854f23a91346268852984920bb2268d23f0a9e48e222dc0830e9e19c433686730d5a1dd43b89521134e17ec08686cf0f3217d426882dd0a5214c43dd845b071e45a222dce5508b61b1417692408a6314c43dd8e5c8a630e3c0f092170d8a1eec76945298a521eec6f445298a521eec6f145298a520e3c3dd8db68a53116c2908531249913462688dcb0b42373a268c2d309a238fc7558e9f19260784313881089a313443628e3d1d460784294951a89a3134422d85a11d45134691085a109a1020e3a7866d0ce61ab43b890e31b163a6c6bc9521134e17ec086879b0d9e323c71d8e971b8e3a5406b81e100d61b148ab808321ad362e871866d0d5a1dc46ec8d8d0f3217d43dd8d8a9bb31dc43ba86ad0ce619b433890e322b21eec1c795430bf604343cc85f51d8637648b4c1e122d145663d89158a2d3486c2a79214a2b33b444d38e4ea1c71d3c35687b72a0541be17981eea09717cca514c55a0c6153c8374bb196ca1ebc5b44885a5ee05923a7c6a50d261dc43ba863f0d5a19cc33686711762438c3a7904b0fca05944428c548fcb059444292f7246208743f2504b8d261dd435686730ce22ec435287710cda438c31f874f21ba4b04766904b22b2054437d91ef25ee40228acc6e51859412e83d90370926087484392f920953b3683586fb20d93156831849320c91f96821849320811d3e86e8b4b05be1d3c8ac92131bb639340f09211241a1b141c98ebf181e315476687af1da11d3e86e8b4b21be39343a78c0f072640541a281bf1e5e32923a7d0dd21be39345a5874f1bb60fd41719169270e531470c8d2f0fca39ea3a7d0dd169609241738421252e329486e90df1c9a0784124920f02ca1b1497b8ebf18aa3b340e3968d0e9d48c68168493205d4226844922f043a5a22917c791207142263c8907d209a124c9509088a4574e1c22283f505cd487630d94e8a4270fcc679843ea41f059497b91efa06a41ac10e9048a3db055c80f50e3976219c433686730d5a1dd43b890e31ab1469e3da91958f522d9a871c6930eea18f43b886730cda438c5d851738f6a000a8b4d3870689457e2fc8564a1c7438c38996a522bb1e4437d906f2072428c10e82a12099446e0018a9ca1c71e4437d86f12145368e294852d1685356684f9079206a41ac3da802d043a412497b900902a21f84249908525421dac3e847e18a9e1f825d8c6710cda19cc356863f0eea1dc43498bb11b46446c8718c551ab14556008972898ab17cca6f82e721c23154a51862d084245542e5929709ea4f6c0b350e39b4617cc1fa90e3088145661fa94b2a1c7107c8715155a98a1dba88dd11b1761368e6d1911b8f521ed46d24da39ab2446c6d187a91b29368e8708c551b46116c3d48d6f0d82) (q (ReplayFast.packedGroup 6 0xe6c343c41f06e91a0621194dc88af01fc22ac003123d1146b6888730fd10f1eb469014865b173c316407f80fe11442fa832d078e4b6c35e800111f50cb603f86810c62228c00d801508a21a1c04c85f50f12193c324845508ae176c376892d0c360cb43d88908865b246449686e50d0e23dc196864f0c82114c95380f30db61dc42698901011e44cc2ba913c8d0f17d43c4845508ae214a03fc4510f1218c4343852f0bea0054006801b121a18b430e8099119e01fc03e941f13b226543d888c0932b26544df808b05be3f3a4ecc4512ac60cb43bb8444919f006c00a80990c9e192437685f50f1219044e288cf0dca1b6c95388c0938b3f140518fda921b243432786490dda1b9481049998116445a486c6310d0e14bc22885f50f12193c3248015001a115422b801b121a4dac03f89990bb60b8416686ed0c3a28dc4f7809909a5243600a890d259605b40b78a5713663cdc4c4490d8bea1e2400a845508ae006c2ed92c914ae18744c48099121a26ca4ccc5f50f120cb4229800d08aa115c00d936b00fe01f42ed941f2ac6186c8e58a710ee215d48eb46878d0e0cb24b8d2f5068915ee25a85150af5256e0518fc2924b1c4c862490d80ce596a228c6310c9e192437686810c8211445228a830a5e1edc36b8a370c621a04522892d0a5e295c360800d0036427437489ef294e01fc4ef80691f851146318864f0c921bb43408641002a11443d487b10dca2904518852f0dae294449289c905be427483d905d09921b147e289d905c64e04b3f89ea919f1b9437488c109a627ba459c61b0b110cb6340832d2b1a22cc50d485382de214a460c92d146e115422b89710372176c30e89b291671ec4522485d8ea61e0a196c8b32b1a1a041968a4510ba187431685f50f522902196c681272a26641a2808b222a5abc19648b38d02563448648a38a5e2432450c61b0b15227e211945e911f0e9c64b485d802a587a42cc61d18d9214e30e85da907f10a4ab247d78f5e256a37cc7bb0df11f0e249849920ed1c363808a750f5229f2380c7af0f6a2a0a37cc7af146d1bd652d87af14c91a2652686c114d51a06340849308a2126483b84910d0f190432486ae8d07127c841468188a61244320864908a241cc24f86af210519760338a568cb7139c137807e8baf10a40d2459180ce527a2aac0cf238514a61f9844286b71fcc5f0435586b60d5227cc6b50d6e0aca217c63b2b150cfe06a80d118a10c9e6b58c4901a62e82185c4e909fa063a13ec6232225089611291790af247ea112c5770aea4602103c2072292153c8a942078aa615448f841938ce2215a079c5f5111d036607980d91e4103ce0c9827d01e6128c10340f383265d1407984e30e9a515a103c33f0616081c0c9974501e60c9ca2c868126be19fc228878d07b61e2c1e485cd0f12174c3a6945709ca09e472a842f044a3c349aa8ec2885f10bc27c85290f52367a294c5990b2a059c5d744f99b4216546d2442f9b361ea46cc427d81e6064c13e9744867f064c19f945109523c9219fc1932e8a1d34079430b83265d1407983271e2909f63a69450840f064cba280f30e9a378a079c1932e8a4d7c079867f0cc617142e985691bc6515c03083ab075209f2079c19301e612a43c140f38f06064c34080f31d9a3c541eb83d10d261a5c1bb85cd0ba616247868f351e3a0cfc2ba8e76840b3e942ba8fae81b30364102820681b3064c340867f1e2203643848f250d223cb2102c20503261a0476686911e3a13e4796427d888e3c12102c70d1e49064e0c982051e4a3b3478e422d9b321eac6cd42058e16064c78e8ecd1e4a1e34ace8205040f3974794420583ae08141038a7b0cf23ca2103c6f904463c32102cde901e6075c10282070d1219e453d865c840f197c07986831f1d081607988a125b2081c7c680231e7e009c18584bd0409081e45092d901e61c0c7d480231e8a009c42985910aa908163c687892f2d064e079878b0f1208b42eb8687032619f4a2c96b50ea60c9c217865f268e09f444f8f5d0dea21744608f530cb63d9497b8f57008a081c1028529067609fc2b793bf0dfe3d8a32dc4790f1a1e2c2e685d30eaa15d43808589138a36847ab93550dca3d8a217c1930cfa1e2c3c494592d6a1d4c19383c901e608b47af8f9102aa0bfc2eb86870b8a3dd4937842f1f42196c451883f08660e62217cf751f220f241e880231cba3d042178f8a83273c642e985c50aca08b40c9847901e61f0c2a78f308baf08b40c9847901e617142e98f9f0bae15947d3854f0f8712bc6c345d783261e2c3c4867d28b25ad43a983270fad08b60c98f251e3208b43c587891e2a175c33e9459064e5ad43a945d7832611e425780f30f1617142e985650bae1af433c8f310df2153c1118a3d1e1a563c3818f2c8baf174c2e28565032611e425780f31e623ca43c4854f0f223b12116c687032611e425780f30bae17141c08225045a5a7c78c8f0d0df239743e1867d28b2218cb5a8efd09ea3bdc2a884c91d791f0e78c83811e62153c3e18f0125ee1dfa3ebd6b51f3e3d842a88f771f2a0f242e683d10b8a1104316862708663aaa3e1c1510f851cd66c68d870e6635a2380c045119d1be67948e5d1e21198e01a94448c671bec85045559f5a51647b14193832639743c6959b0e01064e7948f190cc6064c7988f190ce6) (ReplayFast.packedGroup 6 0x2c0ed80130caa0064964886113720e44184893721a24f543a9409f90de38cc3258643001619540ee801900f605b404f8f71087a26dc4de82e5084a212c2028e5d9cee271a4dbc16d1cb910f68e382d5137a107c21e409f8016006403d816d10de38cc325864303b6004c32a81dd03ae3b344de82d51da63dbc8d789b71dee027c212884b10c2060c4dc830722893bde00581db00260064213812310c224dc1c889b8936f07640ee83752726109c04fc9b72f2a027c4c54ed38016006403d82ed1d9b107ca32486f9c6609340ec800b03ae00641688ebd00f605b443782ed083e0fdc958968d1ee121be4378de89d7b07640eb90c1218608748634e33874638cc4de82d5100139de3d689ca9c670e8c168880185da404a126c6510c86075c02f8e331cee01a475e8da910024b241fb82e50db20932761c7b30f5a29ca75ec4250ca2192c0ec81db0026006475e80992b813af673b80691c665c241768da907ee200273bce331369302e1ba89c198160dda031c06303ae407c128900e849b27048da824d23a12706128824f235d018e7198063138239dc03286510c86004c75e86d91d863d249584e7780ca39dc328864303b6077475e83dd1d861b644e386c3203d3b0e1ff840507f225a46d2839112d93af6328864303ae1e247b486d904a23de273bc16f02da022c4ae49c180d238cc1e0880180be36a440089c080c738cc0318da8872f1d1408240639c6639dc0a3806303ae0cec1cb900e9d5727e43998a469d2b0f041ba4e7780be54cc321865525924f543a9865103ae46e412886d9241538ce6d98e329cbb107c1fb92b09c6738cc80a8f051e060bb420f8e5788764ac2719c2df202537a60ec81d7236246f410d91c69b6707640eb968c90df07640eb886f237536a64da806512c5369649780651271368e178978e8163170c35d40a78a26538a052c0a7014a02c47ea4d8b80d2019c6344af59b162bd43608afa8e1b0acc38682ac9b331f0c8394d97801e001403e4d8da9321d4a6b5c7850bce211a6b4c42926891146228869899a3183c28c850b88f6142a006c429001915ee0b5857a98a30fdc2fb947d17e649ba624c545025e16325f9c7e514e24e525e1c065265e55aa5d7c5692b2a1592448c61d11212a0e02f9276801b18749a2800d034929f67dd933a88b7116c3d487b11b05116e22d8da694f726ac3db899094eb000c48d4a7180a600bc0064a6ba50e0f040c64a658c8a0e7c17986470c761be2530c5f50c3a1014937947d2aea4d140d280530019295e201959f021a4b6c365865694a308f496283c104e92906025848893b31ad434d865693934d242ac87529367186c9664995a64a52624c4c03309d211dc33d87a0801b00349444729801a1ca2496c00d17852426006964890c3003443048f7801a588a409c00d1025049e0068126826700340994121801a0482182c00d06091d06006874091e30034b09484b801a50521ecc00d07b11f5e006955e8e1b0034ac74701801a3bfa37cc00d2aed1bd60069558826b003409a4689801a4bba32ec00d26c9195e0068656804300340104653a60a191425d464fa032124c80b4649a82e0de4108464189c64d2a280c5010d861b046d945019cae1b146dc445784363c3222ac6e90dca38a2229c6e91d290cfe1f8806b29950c9e01c935f28565092132c1e30d5d095e0f08256829340547f381491ffd097e19f8326842b00249d842059bda168c5e341a7a026407403fc2232021007e1ce9430801b115c00686f8803717142e6862e802b021c3eb400d925a003403f84550dea1c02006ca410e1a00341718264801b01fc22a8909001a01fc22a88f100fe11544ec80150f5e26ca00ac2cd00fe1154296870d083202240cd87fb0fb202e438089890f5e5a0432e400d801a140403f84550f5e23da006c70d075a5abc10a884b07ea005400d842329e623240d3870d24f2193c32086d700fe115498884232d5e0854425816d07ea1924229801f002a0034329929925aa07e4b50825f02461dbc4e482fd23de0f74344820514a21b9c4ca4a5194ae1b0454140bb85be02ea280d6af0e1a006c00a809900fe115428d845324f214d488992010a0247ca50dc41f14a10e861cd9316842b1c34b578649042a1084171823d074257e210ac01f002a003400d82149097108417192c48faf212c8e942658e1a0fd4a6996af0c921084132470d80fe115450d870d0deb54a43eb85a30de926263d7898894b70fb4b364a51873620f2526c41d1df129161688efa9483232450d4a3da19e46dc12892088e1b0eb403f870d07f228de6cb8444877f05ac3c3841d077d28c69a883ad1c6524b603f84550f5e24b250dc07f0e19283e8188cd120ad27be10d8229208d27ae06c8272886310c48f043a187424ae24f2d2831b5127360e394ec939327343d589c893bf022c48647eb87da1faa4ecc60b0c1a26ca4dfd2a90335258636294ec91ef24b40dd89b291e323dc47881bb12c123de0d888f6887b0fdc21e499593ca1b044f54143880a050a47bc1c711ed247e2918da29233100c96d490d8bc6071c46d49098f5e27ba3efc4190fbd24063a69580859f0784167920c91f701ac85648cf8a265462460c2c723b91a061f98680831f10140c7485387e6214a199c3ff0665228e21195389127187c449485385e60e6c19946ed85e6)))) (q (q (ReplayFast.packedGroup 6 0x272a430c063100324843d489288d0f002c00e85f10bee04121cbc1d9002600740ee841f13820e5a144c289127d18d6045965c8ad7248448a88ef0bde3fcc20e8928872f07640ee868686e31d5c6d142f58f6229fa172ca2d0f5228ca031c5f50026006403184052a42523417292f50c6206342738099257a507ca6f863505ea24441b88a2085eb10142fa94a303b2004c00c8099257a5e04a0f82b129be0bd41b887b112510dc60ec9781056206e41b887b113d90dc616491d285eb24145128a33143a21bc4f142e580c6523400e97a2813f05ac30b886080c70b94005801d00c603f41b8809f05ea0e5c4a680d1035615aa2dbc3930b6d15ae0508911215a019403389d52d02291a1cbc3e9072e028406b81910f12004c00c88eb035a5d3c3f487f5013215ac04584031b4a429a1cbc1ab2cda16643f487f5072d15ae0ed81dd0116571c7a38e2c872f17d4a5189152eb229b204fc5f50e8a15a404f862a85eb018c49785f5100225dc2cc94a312f5027e17a809e86e3018c2fa94a30c5a200430e8933133e16644d142f58bf61d14271856a8143002c00c807b2d02388204fc6510c8652a42fd84030db5018e2fa92f500c61e240ed81dd0c5a173c4a08397074a54f417a80a1084a258c1ee89050806027a050ca330ca2192c009801913c61bdc05086eb011e44ba17ac9411276250420782e507c217d497a8063072e0e94a9e89390026528c325862d25d218142e7878903b6077400c91db0aee15d48bb819923ca1fd41b8884f07ba10dc04c8403057255e417a49398bea528c4b443978bea528c97a8397075a24e44b4ca250f6229b249cc5f529464bd41cb83ad0c9619543b7801d002605144a080130bea528c32592e9127208924b2d18b230d25062fa92f505ca528c4a0895d001600741e094a90f3a267c08280d712ca0e940b34965935e268c32581d90caa075c4c783970ede1d5c3bb915b22e2458c10f898a80c70e041728063128225944c8838f131525962fa841f29460e5a4a0d3510c6b26443d889ae80c725044b185f50f12076c0ee862d26a2173c1ee840300c50e5e325800b0026007432a81450ede05847b6810480c7002c00c807b03b2075cb4689bd072e23e44da80630c69258e9a8893892830e04005801d078252a40828166927324e449dc1af037223ba49cc96d035a2412437c5e50af50efe095856c85cb0b941c085f50016528c3188a03077e17ec3a290e10b5e1e0a1dfc5f50c5a18744c6816b0f0e18c4287860513fa27ec29d83bf080a54840c686bd00be139c4fc85e510c312d4a2543bf90c2002c009801d020a05840a2953d077d21864c6800b0026007449e813d02065e8c9d181ab12d10b96172893d29ca27f4400859913f520062fa800b003a1d14a4680fd1329101e2fa92f485cb17d417292f513190b962fa864b0026007432a8191294627f41728a03074a0eb44f8876f028a27cc3ab8115230206e448142e585ca52a44fd816b032218c43c4864b03b6004c0ee801913fa14ec309859713ea14bc9748099120627e404585e5096a3d347a5912d108e0f742bb87f7081206721dfc7b113e50b961fc89f30f62280a144c2891002101c4f98969127a0704172801d001603f40098a03228e034c4fd93a3077e0502203c801051225a449e82e5003a002c07e840703b6004c0ee886107ba108c09d898d021e06ac8bb4861927a17347ae80d313f63dc40e1949913fd0a26172828910c221bc49c896d0882004c00e84230276257408791769273218449c486f90c221bc4b689398f622612437c86105121104211895d036623ba430c28905ca0074005880101fa101c0ed81dd01a23d741ee8861037e06ac0e088f308462412430c28901a20074005880101fa0b948a342898512255a1dfd4a929863b0a144c2890f622502144c92f07d20bc4172801d002621842048423084204ec4ab89330c3224ec0ec88eb2f2a06b41df80ab01121ff488f910111c60a241a387a690c3101c9588789126d0b9600e8801080e004c172813b10de108c958878912c624e44304963803a002c07e8963127a055c7aa49638f1224e61c3893690df21bc1c38383128121be49e838b13e50b9600e800b100203f420381d903b60774437893907ba0b9449e8969071627cc211898d021e06ac89f42e5803a002c07e8387070624bc4a0842312660b9447581ad227d0b961c383831282108c4998421067a23ac0d682e492733d5c19e8f5290df21bc1c38383125e250406b894d2a5224de4ab87a912a521be400886182aa24f2203c16d1002101c43081d903ae5742430c01d001605b407e893712c626e44dd80d1070e3d6a203c3cf02de101a400c00b003a07740eb8331065e1d3407f443d8a5e18c2203c1d9002600740ee8c0a861305b43c4840525610b96bca81d903ae46f48d6910d22860c1c4c6808913c109364e8893901a2259204fc24d013e0b944da83a313a60b6c40042e5936a002c00c8ebd00f60b947b88de9136e0bb2172cdb31369027e12681db03ba075c719886f013e3cec8608f39218e0b944de841f136e0f744b183f907e6271c4dc83092d4d0b961268e33013e431c79c8f3b10de192c321865503ba10b416a90c505ca1094425843d072e0ffc72e4397885a075c860800b003a26e42038309060e43441cb90ac887b075c8608f3b0c86) (q (ReplayFast.packedGroup 6 0x1b0404f4977880a33020a0c009000a05020c1c18327b51d061cf8740926f147449b433f8bda0cfa1a5c16f06951d3e160874e87b718341ed496d81b2509a1dfc3a5077d25a630f8c4886130c2453043a1883e0e824b3c3e51ab107ae18681ea92bb18647b543d9879a0f624adc6cd2b45253606c8f829293036478441278026049a1dbc3b72eb51be621286f891cf0f9c4734741884a1d024a2c3ef2a45250606c9436927b106cb3a47d7873e1f5a1edc1bb267d0c8606c8320869b0eac1a643d987b60f62494c7af1b3515062a08566920338ac9af890092431e24bcc491b80c60b9448d806308461084499892913565e5449e892092531ea44d79795125224f60449116926727a43d489ec923723e4328864b26e523e603182e4802b00548e991170506443237bd02b043640fa103c40f2f3a5612031c063040e23e448d420780c61ebc49440a18e8e4ab2031c0a100c624ca050c8f914e9018e47c80a1061229d42108941040e23e403180a1061229d421097950ca2192c37792c900be076437b82f501121fec88691170fb20a0c05c850f04f9081e47c806314ea06ec37b40a180c60fe447c8789014210849588207127a25fa103c0a10f12081c005801900f60fe421092b11e7216e46d4420788420b8c10340a191f229d403180a10def1ebc4d740a180c62504328864b0dde24f4bca82f501121fdc88b87db0dee55ac05090a900ce1ebc529968113b525063d789ec927b071c0dd895c926f0afc046890c92671eec3d78a32925f0fa434c49158a4e2446b2f9650920710941bf48f990060072479c9af035a2612031c16f0f12018a475c2f501124aa237bc9670dce261236fc08f0dd2144c89b46d7a086087c84146c7874a5d4a0edc1db03ba3dec7be83dc865b171c1964687843e3c32142c28b050a48b2327c06502f115ae1fe90d4831f180c0c74547803a1ea43da8a7889b34474895834721fd0e5e375808f09ed0bd630681bb01550a560d8974e849b088c819420783b607741fa8dd507b9018e21183f92561007634382f50c861954031824d0ea6002c00e8103040e24f44a689530e660e5c2f993e9052a24ba1cbc9530ca2190c36b89490d82427a103c68705ea081c126800b003a040c00c839702de187421195db0c5a5c242e292b1087612760a981571fcd0e5e1448013003a0e5c1d1813a872f004c00e839702760a22126c2070d0e018ca4c861d049a10f449b86510c861b5cbc08801036626ac4d7899b0dca0c1e360909c849b1a1c00e80132986526430e813d040e002c12680fd051223ac49781ad12650a260a9814f1fb9093617a86310c8651fc45690e103b652642e785cd03ba0fdc1ee84212986192c32a89b70ede004c103861d068a006404c92e911e611143bb8d6103b2075c91887c313de410cad68fd2840f0074343800b05ea09341fb80fd093a018c32886430caa0a2430e8d8d293218b42f993350dbe151c103893d125e253406b86c6840f081c4fd897701a21b1a144c2f50d0e0a241d1839685131274005801905ea09341fb807b003a1a1c07e801303ae04ec144843b274624f44758da5218242b418390c685130074009868702760bd424e800b003209341fb807b051215ac04c8a7685130bd4222801d0d0e002c07e80630c86076432a81d70c36528ca618d8d0b824cd42c687752366081c4e1424d893a0bd434381d90016076c009801d03ba075c00c94c509b203f403d824d0b8216fc2e285c707ba108c210813b2f2a193c2c6828908721dd48d98a7711f10a269d182888c9f0bd40ed824d0b8e07742e283dd08461084bca80630caa190c2df8d8d093a002c00c84d900f65314325856b0ede1df421c8a76849b1274005801909b201ec00e868701fa194432180630db20bd4a62864b03b6004c32a81dd03ae528c31681410ede17342e783dd25d25e04210891122a228f412644d985ea18c4a62849d0d0e192c0ed8013003a19540ee801902da17dca3f84d9294651ac27285cd0c3a1dbc0a0843d07ba4ba4bc084211222193c8bf93f11289127617a868700c6076c009801d03ba0fd4a62890302da17dca5184d9028217341ee80130c964ba432894a70dee19543b7927903b2075c48a91a50872124448891c5236e45fc8fc849d23c52446112845492070bd41fa94c500c6192c0ed865503ba075c31888ef0be610f4a51862d0ede17342e783dd120631c427382729207192c32188f388721abc3c048ef8ca2190c0ed81d71c421b5c13d456b8d0e018c48188eb0ad623ca363d14f22a61ccc75586c713a9218637291508a8f018c321800b0caa1d4c23b820714b913662fb94a302da1a1c005801d0caa5264317810324da151c93783c9080213642ed46878d0e0eb417ac06305cb0b943db82f48d0f2504477886100c6244434381669223004c00c92f501325e04488895b0f5226ac04586e512c706b488b495b8026006404c81d903ae26bc04581ad2216443410e9110928321840318013003a17dc97a862d294617344a0895b075a26dc89d495b94f606e4172494191de24fc248863111de051c31081d903ae5bacb4684a9202a1ddc8079023202e00b43f0493f8c96190c0ec81d70d5e5baa49dc5f3278d23be03188ef138d24e620781b92b8d2456328864324f2100436b8c70922326043d48984920b256c7ec48ef8f52) (ReplayFast.packedGroup 6 0x133c4a5c5f50c59133e26787b1099e1edc54049078bee100493b874124dd23d648389b10f62133e267892b11ea101c267890f8f52248a47ac4cf120e23d2267c4cf0c61141e2fa862e899f241c287852f0a0e17d44a592a70d7a101c4ce89b10f0e185426781691395133e4b586150892112c22692d500be1b9448784ce92d7241c97a895e9297241c225844d146a287c4c987870c2a1b942818875129617b442c896e929721a4224844d130213340b4805f259225ba283c449089611342838a2f146a252c50f4507889e112c2268507133a293c52a86f10f0a185437289750a0605a42f788a48a0f1124225844d12d64e5428380870bda019c266886710e221cc3f985050c1e18545378a81262257a40df895892d71124225844d135a26c44a5c5eb0d821b9430a84cb121f4e3428145078de2141c37289868a0f1124225844d0de24e544c180870bd61b04283938d0995241e318852f0a1e26ec483894b125617d40b58449121e28d452a861707764a9c4e086bd10ea272c4348987099e017c96a4591889211344b385ed0b2124c6225844d0c2e4bfc0cd490f921e241c225844d0a1e185c498494b881e243c483844b089a185c318850f126324ac04592ff2b8d243e483890f146a06e4495490f937617d448386170f1e10f4318862d14aa143c30d89c1125621d443d81b3035a022c43487ff12d5241e4838619083a26ec2fa878f08961134318850f0a5e243c045850510f61ffcadb819d2946252a483c631137624c430c878f089211342878907254e27044db86bd10ea179443484ca920f1ec448349d78a4e1332498c4bd0c321e1c4dd85f502d6112c22689d70116141443a887b10d226043ff85ed0bca56dc0d981b913da528c49849ed9286288ca8f896e93d3512426649cb889e11342f68067289526ee4dd89ca93c7113c22587570afd27863ff8198939718c44e5844b089a143c49186170116141443d87ff2b6e2a024edc9b90a05272e4e581b3124527663d48986939726ec4e549d78a26147c48749bb8c6210f4287861713761e140b589d58892113c22685eb1116219ca7e49d38be64bca4e5c9551502272c318852f149e17b42f2898314be274633087b1145d272e3c3861702d6113c225844d111a1f2c318850f0a0a022c49149c78bba18b24e1c44f089a22343e589c188961134281850501161b9449549bda90622324b5c93114d2260c4aa881907ee51e450a493188924a9c1fc86bd099e017ca3f897d12622064a3c896a9297293c525890f103204440dc8a0b129654f450f49bb8f5229524dcc50f0c6126de4919529122526d630f94e8935f0fcc9ac49ab8ca206a24d1c34f16c9267e03380ab01120b34954433385e60cca443c4d50ac2221a4cdd4112d06368a4c0c44d089e211a42fc4050c0655ca27dcc990f52326a022c04509264f0c42f84fa92af00bcb2680fe92a7138c564494d8c1618346a14945870e0bc45bf493f80d208dc15f963f128924ce2028c3092370ea4a94810091f315e42ba91988687008407e810300da0d0a47bc0352ead23ce200818c91e308f415b48ef87964ad2453c57523f1204e8cc857523352006400881316ee035c604481381a2035464f480198f22f740698e488faf0c34ae741e9861a07a2182c71f282507a6b2b81e88017002c1824741801629c2394c00b13b11c060058a56801b002c00646f980162fca37ac00b14c91bc60058c508ddf002c3944689801623da32bc00b102504ce00581328243002c090465580161d02328c00b11e1192e00587d68c87002c37c454780161bd209ac00b02690cbe005868885cb002c38042278016229a031c00b0cad00860058020808301049e44013966e2ac40d78aca8017018c00988f91336002c22288f8844308841139026840f17dc9d641dd8846586a0edd035212a087c82441d98e8a5c020ebc08f034308dcb6b401d87c2081a00cc79d0bfe1b6a009c01314f21ea453940138f6a004a005c06305ca0074031800b14e6004e3d78a7e8017004c00e880100c6192c0058655003206844c081bf035a254c4d5931108464e54a668a671426075c17182a513ae01ec0328a7f0ede1d5c37290f683af53c417341a1803a018c4e388010ca2192c32181d90caa0fdc53f81d713d21bbc37381db083e108c50981a1135607fc044912283b7018c4f48a7f138e266c4a641d7803a018c1fb85f7138e192c32181d903ae0064171946b087a1abc4cd8a2880270074031801900260fdc2fb81db05c6271ca35843d127d076e53f86510c9627a437786e71236076a009c01d00c62604400800b0032271c49f801313ae01ec173806508423ce479d8e571d79004e00e880100c61944325801300320fd417188ef13d214bc378809b2711007647c801d07e6151a00ec80100c61944325864303b219540ee81d70f521ed4001899b0882107c2118421142e26bc49981a10112007419789cb03fe447c886838d11e603ac4ab499b875200724a6c6510c9607640eb86ef0dce25349588f971f0e08747c0494d929a3e6410e8f889003018c400499188522482484c7b316d10c161fc83048f4317fc3d0436d83da24221b3c36d06ce0f724c7cce12f450c4632686da833f011c0cf8310931b19fc331419f8136067c646498b8b961724277962d2e1d26160f1975092ff17ac25a85bc92f7))) (q (ReplayFast.packedGroup 6 0x1fb440d882f056a09521b1c2e30752325a0e4c67b08dd015e26687af00ae13341b181c3039206c451a89b112b22324290444b8e9a214a1b1c4cd0f5e1334290844b00ae13342f183f92a5211a43f787ed0fe621b443f844d14c6113c52a85ff2ca61e74502873106c5113e02b84cd0a4626f4495444d80ae13342f18169089e11343c3860b0b7911a62259529099a22042258057099a5d3c2348a05134e0ea4b2987470bfe29549ff89dd021a1b2c2ca877d07a229ba234c7af0999112e22588ed09990bee17d95a488971eec26644498ece1df21e8c7670ec6018a1e4c3f529a50eee37484192a690d8e02b8449089e035c2ab40f787561df202bc3bb00ae132a037c57924b1015e44687af00ae1ed45408a630b4616842ca8959148629bc07b806e826b139426740f78902146c3048a630bbe0eec224844f089a552c96480dd00be016c48784cf0a6a219c7ce8f9b111501bea90844908964b24274806e80eb4ecc2c7406f8c4e479a02dc06f00ea008202bc7b500ae523454040578f6a523402b89ad13a225540db89ad083a242c491405780ae29a42ce89d112a9015e02b8a3f0b4e25540c583c12ac9015e30f93990a7a17f40b6805b250a49bc2b381890e920f041e484691392069402b813480b7187c29e80e501ee0d8c02d8135004212044da43638c3e14f42fe816d03464a1c535813507a20d8a489c61f113e108c964954b0e820692487c449112a2952485c51d137523b63d78a34911b1ebc4c348818f5e298a2c8d40d08460fdc0b69521195a230c17383dd018a1942290c7b51501133e20286031312063c01b84fd08ee19dc4bb44cd8776132a199c39f0665132e001891c87770eec29084cf09960eec48744cb8b2e290a1ddc52109960eec0b485e9099a165c3088787130222042c88521099e265c3f2810913c6166450494cd128d133626586110f0e14841dd85e902d226043fb888d0fd216442678191083a279c2668345128e5614ba78a0929b227da266c4cb0b2e14821ddc4cb126a132c2c88521099e1bc44a184cd0be623b426589b90a42133c0b5859712e20eec48544cd91da132c4dc8521099e244c26689170b2e28e248bc4cb0b221484267891702d624d437889438b2e265a49ac521099e165c4b94917899618443c389b913a913362c88449089a293c4c1947f0de2017c4d684cd02d622344334913899618443c389b90b2214842a484cf0892113c22685f5254e1af4564859712e228e47b994a091db132c29085e70bca133c2cb8631147e25ccaa38a3889971e1c2c885210996244c4be88ed122e17942f38a4b14d224c6aa38630922f132c2c886f1134a05ac4dc89c292271e1c4dc8521089611340b485e90c2a260443a89348b2314842658591099e28642cb8a26911b113c22687870c22222a290c88d0b22148451a488d8a42244c48b89870c62143c0b485f1089e112c22694992a524bd43028a8113621e142f7888d0f961414045892a922f148453149138a42244c5318661099e25642cf8a4292271484487c4cb14dd14862908591121e288c4b78591291a27a2487c521121e1874378949912f1243e4878521099e244c4cb89a112be198448b4913899e244c318850f128617dc1fb8661252e53144988a3a928714844bc952913b124d63728502922718c4287890f0a4223b4267841d0896113437285030f52244c4a7952912a9244e43d87ff1df2167c1a2490f8a42132c4be8a59291a1ea453448ed8996184430c897d0de22692290c521128618c428788ed099e244c51d89a1121e17d49a8953d126310844ba490f91da243c3184913aa52243e48787a91359243e20e850f121e06b449848ed8c3a1e1c265863129324bd42878a590be6244c30889db149114864a184cb099e14844a88a3a8a43132c26795292932187449a88ed03561482476c6310a1e264c47685ef1245264e20e81ad11da17bc4dd48ed82d2132c26788ed126b26944cb89178b3e24d2476c7870996113c2268619083a211c3fb9759122e3be447649438b22288c2658591144e18442678a19089611347778993083a1ea451787450dca145c281887b0f961ffc47089e7051a1e9c4a18a070eaa0e943be49e98f5228ba4f3c1ab1df126f6224844d00ce17b426643bb889e112c22689310116185c1dd89bc93b717b44ed49d993b2260a4edc449089e11340b4806713d1271e38591f6817f0d1c05f48d3896e018a290c9590f522552265c61b18da16444ed8a350c36412c4ed89c714aa261c265894b1501132e0b484cf14861484224844f089a1e1436083f10996219c43694c31116234c53186172dba26c439986811409276e30d89c713b605a43d4862d0bea260a4edc6e50c2a1e1c225844d130221d44ed49b78c364eea197c32f004211b42b347518ea24ab22c8c9b70b221ec452a89cb8be64bd24dbc4cf1396242c28f89b69397272c3d8892a939714ac4dbc7b1136e06e44d849c1890e122431d800508e525464a885a50b3e29624a8c94f0b2e25424ddc931135926de4d8840f1261267634f8338801b100493b806d24de01cc006496b88e211bc002942c9263022c49845918f621edc540896b0b2217dca468a630b2e528c5374975889a28344f3808f297a528c52c496b899e290a47ac653000e11ca2c8c7b1099e261c52185210b2224aa267c8f50c3a) (q (ReplayFast.packedGroup 6 0x1e0a395c5fd04ce1084a7882c48c5f365c9b344c1911a17f4133887f02ea0b1403f83ad2572020431786dd098243340d6872a911b0b142fe85bd04ce21fc30e83f10bde05d403f83ad25ea1a04a4c92b90be618bc0b380cf03021fcc46b83f1111e2232133c87f04ce242a487c06519bd242e03f86f3013a250c22a89630e55099e2de89cb0bfa16f4318850f10fe01fc13387a90bde38a476d8d470d82243a133c2670589223e3d4888f2db921fe2fe890b08420b1494b887e92170b142fe890b075a21fc1fb9279146d242e2de82c50bfa01fc485887f00fe1984aa78c6d0c0a250c44684550f52223c73283eb2da24becb6e490b8c3a1bc42118c6f195653bca4c953907ea32cc63e890b18c525660d696608bfb1edc2fe49558a4e177a447ce650e663b92074c40101d11f16171888e80af1f1402b4951875a4ae24a7c7af197d16ee2dd946c928f5d1427a494381160234678492ba79655aa133c3ad2455097612e826707b9242e3998ee68c5f18bc034806718c518be6f08065195516f68b9807e8a5714b4b3444c18d821b0c6f042c580fe16f416282e105b20b347598def294e389a162c5bd126a01fc26085bd184a24ac48582c50c5e3514778841d0c3210f4764852b2bed18be612892b0be618743789395197a021c28f862f294e14bc6f78ec91dea59dc2d985b10fa621cc28486e51de124ae0e5892b1d650b162de82c5126b3acc265c7b11de10b1603f84c10b7a309449584cb1286389c1628d9e899716f476c807f0996351449a8e27128716f476c94a71bde1b74362901e926b3bc46e087fb0f9604b2265c5bd1db2130403f86f1272a32f404385ed0996529cb668dee899716f476c84c10de232f471384cb0fd637ba265c4c1272a108c2de83f509961102495c1bf036632f43788d448b7b1edc2de492380ce20ea48ec78b2635245e3d88d468c7310442078d46801b17dc006405780ae18e23cbc0570f2d1f1602b87c49043015c9d445bd8b7a2082487c067035a177a410c7a9184d16f62de85fd0982208443f890f00fe247439581bf0f52022c28f891707ea0b8ca698da11d1a0b7cb4e491d8be606fc30e9395010e529c317850f122f17bc3d48ef51be1243e43f807f037e242e37984552041208643f888d104201fa476c6c12b5d22363d48eda911703440698e5a9103179c39997aa90ff1ea465f4853882a043c06990b0907749cc42a4821837e17bcaf480670d8255522dec5bd0bfa1304a3f805f07ee01fc41084210e56110c15c94c503661ea4b7e8e8c904301fc39581b3013a1bcc22a89988f7f4aa4adb472b8f52351a305c2df1afd17f63d48eb48bbf022405c87d30faa1fd443494b1015516f642c84c08a4317bca0844e98f5e3ad2260c3b7098113363d78df08997389c1d18e8b2a6e5a6c6cf44c1800601fa241c7af184d12063d78ef0889b06ec0e68b94876f1ebc3da8ef083bb1ebc6a3407f96c6120403f84070899075ea9b8211009a4f9a03fc3b7089a2b3c0ee807f03ae120c5af81b12a1a2ad2241c1dd03ae0b8c5858ae709061134a9e8b2d03fe2d8c37396810bea0eb44018701163a469435583850de61e04260923283af2bdc22683f909062b3c0b581dd057201fc9a894c5081210845968b631616075c3c3823716be06c455a954d2592548458e805f0d7a2f4a0ebc44d09062d8c3c3935108422c2c567841502d6077415c8803163a0bc43df882103ad11362268b6089072b3c0ee807f153606d40d581b716762ad45af947f294a0fdc02f80cf089a2d84a0f8af7254e1af40ee82b91006531458e8b2d17762b9a227ca1b1b3a0e82226c7a916c507760ee83b796761ec45b14341885235a40d2811b823619420eed4df03ba2a6ca56834115ee2c7454d84cb0de22b3c1fb94d308862cb409f8421021e2b9c22f8b0b03c20aec8c24341a95a2c745b184cb03ba1bc45678619083a0fdca698445294e2cb41c08b0b021e0bc457381ff10760d220eed4df03ba0d0455a8a9b163a034457b84cb00fe06ac56787e50c3a5264222810107462b9c0a081f30e550d0603f8ab5153606ac56784230a51077655a807f153606ac0ee8ace856b185c241407f89962d8c3d48b610bea0ad4201879d25b61ec459d84072a52200c5678341156a51fca52807304de529ca6294df088a040c226813f0eee00448ba917b15ce084403f434196c61ea45b084cb056a200c58e87b1167654a45ab974f0fd21fd4227834105c62c2a1a0cb630f522d8426582b50f622cec2038acf2a522d5c4018b1d2e9e1fa43fa972311b2186420e85f508061e7439886e70f4e0edc59682f1068259c21dbcb630f522d8426582b50f622cec2038acf083a54a45ab8803163a5d3c3f488d90c321b9c3d387550fea113c57382b9103e17d4201879d0e6254f41d1841f15360edc1c99670889f2d8c3d48b6109961ec459d8407159e186485994df089d0ad65b18af7056a1ec459d42b596c61ea45b084cb0bea200c58e84cd156a0ad41698ae6899b1ea45b084cb10062c742038acf254e1af41fc947f294a017c06794c5165a0a3c585842108862b9c15c8bba899712045b144838dd2023c99d9291014d12063d78b5e889f113c5964469890612ba227d33d1535113685994df165a043c54d42b587f20fa4a948e170f3a2d5c35e8ae70e62035cba781e10fde) (ReplayFast.packedGroup 6 0x3a63dd89f4802f1eec00b87dd13e9005e3dd89f5002e44643a389dd0ece03dc3d78eaf0b46301a00bc51d0c4214d43dd8c530c4e005c3d78ea7180626f430484b50fd21fbc439886d2b5e225437d84591a26140c23c84ac802f1eec28e86210a6a27d431389a10c061c0400b87af1d5e349404580e9023e163c23f897881d3552c964911312064d9a00bc9f52a421b2c30189a102da1e2430f80e9002d27d63d787b51d7527ce29e940a93e317042df87671caa1de423f8485261527b6045808d19d127a61fd92a293cf0b2c56c49e3a7664d0a4eec6d1134d276e34f86930961276629e8589009e4eea4eac4110816345a4e8c7af1a75270e29e957a937b3abc723974f193526ee74b8c8f2e9e38ea4c8c23d132126d63d78b5c936300dc0af49ad86fa2acc54c80d1163526ae55e8ad9056a2b8a4d2c40124dd047e094811f1349005e00b97a2934b235496449a18c061d9c380499985fa191c42d49979cce4be41df49938b8250ba369c6d30d9a018a4a3cc4d128d2626bab9745095d261e06c968493071aac35680629303169c2d18ec692fb10a44d5472f8ec61b422a1c5430e5d005e00b8545291d007e095801e92f3168474e495f8252257a46ac06d11a925de17c892092eb1ebc56a43a7874e1cdc3a389a729be09ac679434983fe0d224b9c7af188525be3d78d2492c71ec456a495f823e00824a1c7af054d24f63d789358f6a3532288c51116a9245e3d787b516d124263d787b51859061e21196a30802026cb1280070686061a479c8f30f722422479cb410f562cfa074c0e92ace04942c789692756012c2e0802100a623ca487c7af1935182e3d78b408a5714ac2c881c30c0f1ebc55045918f5e2aea295c1c7039a13663d78b828997099ca53807f089a0604265894f0c0e0774b4086210a561cac4cf860a8997060413388c92a521ebc77285a3184d1136226818104ce0c46a6f941f14610156a35805507ba0c7ca3889770c7e0c42226c1810c06099c96a859100fe54a4b738e172f46132c67084e70c62000c296844d2035132e2c8826703020fe4a62813f0c064b5470b96e706a2552ca9489032f46558c03f94a704de07f422287770ee6132c10891dd199e357c6b9808909b1240e00880050205235e3d78ee48c171ebc714459184ce0604464818104ce0c2eaba860327d21e24a9496e70b225e8c06193e684cf01fc133890f0616182c64a81ad1a3d0c2e133890f00fe0c2c0dc8916861701fc481818104ce243c46b8d1f03663004a8f8ea92592017caba84050bea558c3a195210c623ad449886bd279a0c2c287937d0f0e3a842f2808b0dca027c2a591309207099c0c0890f11ae01fc93c89030372072c44e8b949207099c0c0927911ae243c03f8d1f0366300444ed51f05ca133c2fa8701234a11a6355846890ff1f6c0c24639841a240a181c08b137d0b162fd8f6d0d92151a133c2c504ce0604181890f2d0218e403f82e110fe227403287b12cd6351a487c181080e235a44ec7b11be11fc6297846509590c0e48782c59d6a0c0c64a826711ae060403f9681058a373403284072eee347a181c26711ae060403f8eb510b25a0468f82c5083a0c0a133c18111ae099c03f89350fe222742038638913b200c44e87b1197e59842038d46926b099c487c18111ae216431c807f05c21ec46a38303860659aa3eec40329510c26214830884cf01fc75082671a3e3ad43cfc08b0c2e5d643728dac84cf099c03f8ea111ae06042148309192a17b403385f51006390449787ef10da56bc35e86c525b6100c6e642679c1e01fc1338ea111ae3ad437386152f62023409696e91b9a21ec1da87dd08a21e7c5418c9491af01fc274800291ab01cc010489d87ca0f8463e488d85fa33840c7487f8f6232fa3f8c7b11db51dee37493968e930e7ca18472b8f5e3b6a368c6d10d96018a274c7bb09d1190e37480a682374e5408d87e489831a843b742c585b213020c0c18105720b14a6f85bc8c1707140dc8c3c8b7b060403f82e10c15132e16682df1abd13061708dcc84cf0b341708e0e8303099c0c085bd1bde0b1403f84c1197a01942658eb31de2190c6a281ad2eed190e3218e2700ca5334745861d08424bd4a4c95390be63b8c6cf8e631db2035c3bd464387da05a411b86431a8a06b4bae46438dce106c11b878708464e54a6680871d1651b417895391cc5132e0c084ca8983060413385bd1bde0b1403f954f1cc6130437883f71de235143218ccb1c4d190e20e816b0f0e0f9c11b86e7011251b417894791d1516f616284c107ea332c0c0807f058a130477883f51c4e1b9c2de8cbd0bfa35140d680891b821feca3c88251b3e3a2c0ff82908bfb0fd444e45bd830201fc162826709823bc471386e707ea1bc493c8d451db2022430c80a710f620a4a3c8d9f127a07fc74544c1830224d2240c3e902fd099e0c084811dd9060644685fd04ce21fc2de84c10e5606022b1c63f27c106062f9842107e217bc0ba82c50c620eb4a6f94ef0c5a14bca9c83c3078a17242e5888f0e6251842b1805f1ada139c0b28167019e030c0c18181028a1d2439f87f30c86235c322943f0f261abc1508a290d8635522b1c73107e217bc162807f1286158c2b384f5019e1af43c988d50fe2470c0c081ad121d158e2b181669287557427a890b900e059a447c77d0f32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac30f49358b0e073c3d78511127e0f6ca948935039e1ebc2889529127e1fac543493faa52005c10245878f5e144400b81cf143e244c2c349359226168c6a1461f9736244c5c145118f5e28cc00b87af039e18842888917144a24d430f8a350fd624fc5fa8cc4946b45cc6fb4a2587b61ed46fb493f944a24fa519c7b51dc10a16032828491fb168c559428583c242ba141c06911f90a061408285224a0a0c8904a2f8d821b145e24a2d8d821b146714a2787965b6a4c0c98118221684611419f833e1622288c5250a21289604396d494471fac6724a219b162aec0358afc943f2aec3f58afc94371b943748bd693eb1b9467b4281a49248dc140913692ff0234a3946278a86189a185c8c9061524560e289148e2b1e144bf470f8e2a1c3a24ec49d1435261e1f489f486570cac4c341a1858206824d7c41f135d246e1d6891a86e3105c1b84a1d81d24cc24eac40f13a9132e00b84ca85f71d9417d46f5884a1bd210cd2b9047a10841718dd507ea08624e4c67b1391049e086812691d706ec475437182260dc24cac5f11329282e1f68bc284bf051c12f4a0783563fca208c40d0822103c67b40cb8ed6032a0e7c7bb039d28165da93ff16e1263e3da8e12839f03a43b6872f039e227e3d78e14839f243c0e7889f0fd61ebc6e9489f88064ddca5485a30faf1ebc757476381a638fa0e7c7d70ec6073c3b687b30f7230b23ebd4b90ec51e6eb29879599c2040a3b1c0e90ec61db696484050c06594ca548017131d1d8e9bb81c3121d1cbe3d78ea68e471b046fb41fb9a6e3852018c1fb006a00c40c7403d931e4b2200bc017294e00f2313cb11011e2b522dbc5b715d50df63918b10807b005c1be9311007a189c2c39681122d1b1e363967a86fb0df401e80172a52245a1bec03d122e005c01e83f50c4e1884b4085350a36161c4da842312261a041be84411236452a391d33b15a9161e32e87af0b0d1b463b697888cbb1ebc588458795aa0ad45aa427d83fe448a120c7af0a8508661908272833f08642c540b1a766365c05840a589ca09da01ec017294e005c052803d0889032665385a1197100f600b83f501920904052803d0eee1e743cd85c10b7e264c3658589288609f44c1403d802e0fd40648241075a0ea40868789014a534c3bc873d007a0274bc9823302de108c393819f2bca24842c78063090a197201ec0c9002e0fd4b4086210a6a147405294d32cf60434a94862708860f34b58803c84831d8c12045438116023467b428b825e163213ec5430796110a064c017014a0324222424b8c425352064c01707ea0294a6986270c4259ec2c386f30a6a14dc4ad8443079603243ba87770a86260a064c1a7045902c6b26813a814b005c1fa86270c42029406495292d021bcc04e85350a3a092c058827d0d561c04145879b0e5e1df2145c5c30e7a1e54ac9898284fb1bcc05896810a6a0434a9493270d5e1a5490091e923e6124c229424b8a3a1bcc1d183ad2cf646fc13e920105161ebc4e789fa84831d9c3b9824a8193188437986d10b0e14d429b824108ca1aac06446d1802e1bcc1fa86270c421b444ad822d0b0e14dc39187d7298a59ec1e347d784d609a433e86731306129c25483d12f664f4c2df84f48cfb1e0433e87828e47005c052809d0c4e0eb44848a0b1f91161e052809d0c4e161a368c0a5140d161e28e8a0487c731541f1821d2082153c82643e3a072153c81642658ece0992125c6d10f350906b80895b0cad08b63da90e4814b005c21183f5014a1102058c10d0f021c8c3b383d10da21c0412080b0825f510c2c440a5802e4c44211861f02de02941fa86270c420e8c1d4889f034a04bc50f8491045a1e24a949681021a246c06590250466067c29a851d049611dc3938586845b005c50f8423113e0ea498880a50c4e08b430f81a5025e188411980fd2e2214d450e422d802e0ea498880a502020e8c50f84910c3e108c0d2889f02de0fd431395db046608fc1f1822d0eee1dd4bab90250b121294a1d86230b0f47a48a590310fae480a116c3a9074659ec48485872dd6168c1164587a8a626242c38778943f189c3108537143b147480d4a1b9fbe055480a4a198b7e172c27a4a178c76503a509c63f141f191c357491fa872163a381c703248900f68fe91e9237e473401e91128e071c3c931870324cd1c3e37e870f24c914e60b89308830f522c13b40a5802e061ca9496812ac6180c26795210e7a1c0436580a51306032623f84ae814b005c0c383f51426534ca6f95630e7a2684a90810d2d025b9ca94891302da029411e84210e1a24841f182fd265603242c640a5923e188429c967b014a31345078e84942b1ebc6b14a13830e543400b4a0b8b460234505485d8e462172126d1dd13de09348134a0d9f82088c7dc4a0b9c461eac7124187a4f2061a504c7b51d25061e00b818707523cbc1b18a078c4e188428e8535013a28120c3d279030d19f633e83d0830f005c31386210a3a14d4a538a05013a5e4c30f9311030d281688987b50f5e02347174a03a0ae4114111908c93ff0f443c0409783fa025c08149fd841604e42b643e38ba60f8c1ee49fb97ae2e1c3cf8bcc81970f4406595e4814b01cc04b80a493f31ebc5d949f7a58e5eaa4fac2f101a25e9a4bccea50f563a9a304c49f20e9005e00b80f78f76182a00bc0172d02) (ReplayFast.packedGroup 6 0x26aa01ed2a701e619d436d86b5100654a401e879b020209845e68c1b16f22f7c60986e701ae4542130c8032a5204040408a2f04c22ed45e38b6f176e2efc37380d72171098638c82c10fd608dc7bf8954807b54a440180f3254e19d40fa803d020202041308bbd16f22f7c6098ba9152e035c1424261a54e10bc07986750db61ad435b8743057200f404088032a52267c1308b8317d20a9c5d9499f945e04045b78bb728362efa3a1c421216657e2130c03d145e4a9c35e82610e8625562038b6a84c31af413087438bda2552130c79f1509063e3df818f0e8609845dc8bfd17921fac5ba8859133d09861308a3d0f622f1a38cc6c516e21c645024a3d947e1d0c51e87eb0f622e0a51fc74310b228f415a897e8e871d0c5fe8bb90d8a2a4c0348a43147e2dd2521c74315262ff41848b8d0f3e301a3a1c2610e861ec45e386c50f6228bc5c18aa1147f17b4b964743aa4210bcab187430e7a0f64202948d0612200c2fa87892a96528cbd18539084a1ec44bf8bc717d2309c5fc82d700391c663f785ed00d628fa0c7c18f17fa09863d88c1a834f2904521418f8f7e100c2fa92db0d961c640b6880329521c0442c959f099e46944c1897f034e09bc130818f149e100ca548789095e1a6c34f8781075e25dca3a820f0205069e0d391a4949f0ad451e41a7880652a426785f52b3e100c96d86cb13061c045249301034d25fe5c687b1173525de11e842512ed1c663df85f50e3218b4379861d013a28f4374897f222d1c663df84032952200c08085f52b3e1c0496d86cb0f3a19d411e91a513061c641358a492dd64e9c10683ae8e335ac45278a5314aa1c642a8914c94ab15448a24a53a3921c648f54a4f97fe1ec46114a4b96ea2ffc06b8bda94932ecc3d88ba494871a6c97c82b0947b2f243d88bd6933f0ad45c647bf8f7e446a4aaca4327fd1efe51287bf133e28944aa86dd0f7e1b043d48a490bee0fdc3788b9b29465314613813f147a2fe2524c081219a28be517806900ce2dba517ca8500d62a2a4aac9550f7e267e3d48c1a92ab1efc2f586c10f522554a3f86f100be529c4268b9a92ab2554a538b9b17ae2a845c19395059a149c03380871075255636085eb294e21345508067170521365eb8aa1059a25523dfcc2d18322a7c3df86dd178a28bc034884d0f3e2e62426c6f12d851efe54f8c2d1832529c5ea87bf17321bc49ca86811702021c5f38067109a49c449747bf859a149c30c8089133e1efc5c0805f28fd291e9ff806b14871fbc51fc86d119d28f608a917c944f235493b4a25943a301c3db8c2c943b1ea43d88c0493fb32bc3618c5e83d319a40f449eb8226044468649cd8a5a2c1a4b7cce12e4a04f249ac93518f60354654493581a2034c7284921965201946df48d783e224842ce85a309d254a446b492183e216741db48fb87e653121a4c2f10691238e08981111a11222e15d9662907b289c4d347fd8ffa238c14643b187621a623dcc11302222b12209c88b18fa0354659434988260d223b6c24312dd1d261fd823d13d60d2a099c2f3084e05bc490823f07f6579409946f58a72040a199c74706650d261c68348807b108401e425785a6095a099c39f0e8e07bcb938547026620f2275d5752706552a0f8c7bb039e13ac39741318ed610940b683fd073e1bd417991190e9227f43af806302621954b6081f100420cc4121832a89d7073c27587af183513ae3d781cf0f6a24d4770420585a613aa0e7c51b040a073c30fc7bb26ed073e10281cf002e24242c381910f5e1b1455089cd0c3d161e3d78bc6840b18841028a1d002e14d451a876d0c42020422390c900d223ea102c1cf002e188429a87b9122654a40408a25039a161c3d78204944b28e43d78abb038625823dcc621002e1b7448b81cd23fe23f23d9c7b31ba61ee46fb47b38f661eac6e8458780d24322292c2d303c248420e7c587039e188400b87af15422f1c29289090f76301c21083f90e6e28045f48bb303c23822446c2d104ad161e2c381b7039a25d22c3c5870a56161c00b81cf084224f4a948737144a25d403487af1a0e1f3466a4587802e188444685250b0e287451a80690f360204a57479b880a180c96495752a9652a43cd4a358f5e1eec6e94587911a005c0e78421146a54a439b8a3b0f5e1b142c385a31b35161e29285870b46398251dc7af0b4637b251ac88d0a4a005c47e8a35147653ec1164a3b8c1a1f4c3fa933d14131ebc5044a35802e23f4292876b074608b4a7d87d50fb623349ff877d0e624f04a8b851091fb18843d78a34911b223407b48fb91f6288403587b3155923ee57887b315f9223600b8a39039e245c1fc8789084228ec47d816d2a42558cb73842f0e861cf44259471111923ee1fc95290102110439b891b11fa26b447d4a3ba98e245a51cc7af15f900f6a948737007928962d18cdc92df10949ac4943954601ac55f4811955601a462c452b8f7625ba288c7af19890a9e0f08810839f073c2958943054e244c48442a7928614443d782a69287073c2958511039a250c4898916928714440e689428a5714ac28849cf96e6071c54742a7854e06ec5cd45118a22073c51295290f5e273c5eb4a258a2224fe3d787b51c5d161e03482d129f658f412b45118f5e161c60d8511039e24d6a9485a31da9161e28887af039e161c49f83db126a)) (q (ReplayFast.packedGroup 6 0x1eac531968111ae29a23d5c7bb0f66282c3d5830b14ce1ebc5294a698f5e2fa2533c7af1645298e48b87af22e639aa3d5c7b30f561ecc3dd8bf514151eae48b87ab126e273e3d78c828387273c0e181cd1551096e024825a8f5736e43d58dba94171ebc72349db8a5a3bd23d9ca631146298c3dd87b30f5e2d040e382cd01d2225c4d38eaf0d7a282c6e989798b2a132a479c9db0edd1ece451890f0756553441a8a5511e625e43d98a672c0a3aea533d54d0f6620d4bd8897894cb03a42ff8a5c94c7298c34096530bfe2962531c68101d129861468e7094bf0afc5054a5787f6295a52ed65301d1296646b861e847f08fc9ce4a0b846e282a3b2c76526d1295e1d5874d069a3f943c1877d05ee5d2252ac0eb2a6601cc036812102b9294e6dd89371905293e0d5852091a7103c46945f98832508a197c5f9065d291e17881ff2b0a0454a7b49e584ae58ac0bf48d3836a2792278c4f1263211ac4694a3d947a40e224ad087212e125483d4a4387864fb251fc009000a051251ed099043e4132517d03520d608ac84a4609945e18248464a2f8936128483b4a05a11a126484049dd806e11ca4d5c04f0279267e2ff8e16907b41b40aa8ff0905305049d047fdaf2259f23dfc04d02c90be618f941c81c30f0c74a40cd85f20384066479ba04a1e8c8f1474387520fe439b874710790536836814d20151c8620e81150eae4dec1464675811e51b21b7c3a506dd199e1d281648a1b14f45d7450b872645aa162d4c911c10a4628b850a84770e9436782c48473023c37488192a4a4e5a018c4050c0633ac018420387960f4c17b870c840312d44bf40c1896a1e1c2f681690a76211c46e88750f4e15d42864057858e1ba428984b50d8217ac3c2816b0c2e1064053949310ea21ec1da8239047621a446688470ffe20a446795052dba067414880270cce1c8406082010406015a284c7f3030910d694888188863142421a84308a134744219923c8893521c0b34213811e190a06fc0df01de00820fed1190e8e0eac22489dc802b005488d87fd03fa084c4cf8c1a8427084c0fe867529ca1c9c28f87a9272a021c3788b810dca12d430a80670a1221d4a6186810fb630840c28be68e4f1ea454f46758de2539455094c329461a045c18c2d184617745f480670d8219d2109c72703fa1d0c30d87a91296084a3a1c9ab0e4f55440fe4719811a022c5c343cd8dca13da0fec1fd079a30643d48c1b079b0f340fe81810e321c9c3d48eef04251c9e0fe8181079a1c643d486f10e4d1c6638c8eef13551c66a3f83f70e32017c5508c2d0bd61b04a628bf90116233caa08818879b07f41e687430f521a0437881810c221e1c54f8c2117022f9c29d816900ce0d6e1ad81848e8707f41e687430ec31ea4109474383fa0f343d4872787ee53140c08a9f17322fdc35ac6e5011613da1e6c1fd079a1bc43408c2d0bd61b045508c2317061ad45f443cd83020f344d546b580ce19d639997ab257e06121e6d47f0e32017c5508c2d1846149c3c283518bd61b044aa42ef8c1e519a109ca9f173206b45c041fd880e084c54b8b91035a2de4a9494a52aea101c5c88c15152e03cc1fc87470f365314bd19383283e529c5f781fd179a045404482cd21fd084ea9492a70d7a101c07983f906a226ac3a394c5020219d4a5386b51296144c04e86f30dca0bbc9708445079a0e043bb89fb0f7e1d0c02f827304262714a39848a85df173c2fa8701254e1b2ca5383f9298a03cc20389ab0f1209bc13589fb05de1c9c8d242ef870210e43b082ef138a01fc548823115191c9e35587810d4228a235acb93153206b45bd4675880e0fe4a62813f06a203cc3a381010e7a26ac9538675085e1b6c0408a2f0ede1adc35a894b0b9e1c9c17386e5217e43dc2bc87be8e4f10843af87270022473cb0e49fb95122db40d68b8493572a845c181ad17350d4695386bd080e03cc1fc947f294a113402f87470f3653141a88903283e529c22283810eee18c4108850f13561d0c5c98bcf072e2fc23a1c7870bca14ec3a1809f170d1d0e375853b0bca1e1c04f874293572a845eb92df059a47724cfd4e5133d1d0e5c38b8b17121d0c5c247bf96fa2f445f18bad0f7e30724cfc7a91831255629d809e909b07b401047fda236005442689550ff925fe307953e8ffb4d3c93b805f12fe2ff45c68a93180e186404587a90dca1ff4053948d2a4221d45ff86bd10d21794467497f92fe06e43d88aa0909b446c426895592aa101c60287b11859213642689558f1e2892426c0150ffa1e6c9a747fd980a2e640dc8a9e8f7f0b1c06b91668e870bc411847198de22e6a20bc4170c2a140c14687a708f2099c3aa8588834f0b6c0d343898e320e24987471997460e3c5ec42a78be215a2142c7fd2b0909863ff8714834f0e2421b418f878a090ca354097834e121a01ec5ed0d8a291a00ad11b0f7e063c00a803d294e200ca948097179a306c5bc8a9717be304cba787e90fea37042038b90812f54a44018015007a529c95386bd07f217d4a6294a3080e0984142809717050a1600a88032a520fe4a6285f52946101c130803d294e02744fd86e7011a1bcc88b4261827e04044d6934d227d025e5cd85ed00ce213200ad2a7007a51fc137844525364b8420f82710de25294a5380f32a521ddc04b890304221bccb75801513f6) (q (ReplayFast.packedGroup 6 0x165403f89ff0ece1e04ad48695077e163c0848a6d2e461054599424b82fa1644a9489b5049625e451c424b82fa531c0be88c912ea54a44da82950fd21fd4708824b06fa2afc535424b82fa232404e86f307f209244ba9529075a0bfc31082e71402092c03f89ff0d8e14dc28d90310502078450a424b8b2a1cda0bec917075a05f41fb929729be3cbca3c8421127a282449f81bb280e23f42658a47045905f61d6891705fe14440e394df02fa1084a53844111fa08b41e181e1049616d45048385089246c2125c24b0a2105f62888917075a24fc0be938707ea24dc47e453fadf22822125c917075a05f495c88fd0b7624f20bec93d0c1a178c48b81c7127e02ac3fb87db125e05f4ab584812e9e28cc06788fd00be228c265859b04961194b8785d10a7e1b3436989830f021a7c257482b90563722560d6f9127239ca55fc78702fd2ad64cc83dc956315e47fc4a9f83c2403a4c0c3831301222e2f1956100ca222c3f74a9b8c4655ba54cc3a50a8e1e0254bc39716512a460478b0e951b0ba4161910e951702346774a87859a0b6416f8d4e950b022c4edc0b928ee065a408d27309011cde5848b2b148e2b922f0c2d90376178403495af2c0218d22ddc08b13b510de39b88108527023411b82bf0b760a4a1c7c3e1071e0b6c21b498187c25c2a474d3a5290e062245dc7af1845152e3d7898082ff0fb42f0806b02fe1fbc43687f302d2152a2d3c6bd29da28d20ecc7af0b4e168c74e81d91d5d152e2a58be0885723a445d42f988560be23dac7b50f5e39aa541c5950fad2a0610992910bf1291e1c28419148d088e8c29183044646223b1ca4b0ec629fe06880d5192529f6443938a94f71ebc6b74a6594ca282a507d74f1da9217642e8a0f0ea522561fd834c8a97152c44a4921924233da21ac435052129e6084949484630bc411848eb836223aa06fc39d01bd214e0d58852948b0a247ef42918c1e0a424c8c61714f907ee69681fa84bb036412e497783664dfa48ac2e112290476207811c82e305c44bb48d782de26420e7c2ff039d08fe038823e910f051c46b44e189c2221a0f4c1b3148900a601481e894eb1ba463a4a73a51e0082538ce6103c2366a12bc6c500d2095a4ffc3f900161b3c08386c90d5627fa408c811191129be01b816694db18340d890690529227e024889e94c70eb40b24a1f87ce078450f422984524232515c08b16a9288e3618ee0943f0e14bc3456789ca159a4fac6e913e9047620e84191c29033608e80cc93a30acc10683d8859f0e3c1674561820a05c42b045d18ba24bb2495ca2116a908c61c28230924338549888e2881df03bc0b3488391064f1425741d1838e074464d46b7aca6171cb7989a70e8e1e243be878303c610bc36d864d0d6e26bc3b748eb92565682391c7231bcd23961d583ff0f12037c199401f8ed6007a141c2831456336a44fc7d110b61a5c258476d85a2236a06fc2f31796037c0b9c1730ed91f0e42d82b08ebf54cc41a8ce12e4a051227cc4f90db51cde033892081431d7c39b82ff0142529c30f475f91ae299439b82ff294e028239dc41d082a2fe239bc73705fe028407483f32a591cde17f80a10e8e1cecb79956311ae1eec5fe8bb912c22dd218bd1cf062d1cae16c8d5a8e330b741698af08ddb1b0446746839b321f0c34145238b82540225ec75f0ca911fe260878084c311fcb0841dd84c217e2050c0a103ba24244d3874707520fcc39b8445079633ccb9395bc876f18fc31d876e83fb1c64a3941dd81420fcca62877b0482073c376856f027e24f448b808902221bcc04e86e9220d02860e781fd0c3e077405088d683bb073c0ee81fd8b3a1eec47241dd84825b9cb7988d70f762dd45fe87eb1771073e0db877b03ba073c0dd807e839f132c120877b036e07740e781fd076e55343d78df10f5e1fac65f41fd897a235c5e083db00fd073e0db83b72de61caa0dbc77b036e07f429181bb036212f40e785912a9a06ec48b45238a4625d43d781c71885148e25e889f039d07f60db824103fa005c291891707b623f2291c4bd039e55343d78523139a288416688ea939b1ebc50f41fd836e09043bd893d097a073c44f81fd0f5e288c621489faa9a24f20dbc89f036e27340dd81b114d620d4b798510939b06dc44f8241002e27345358a6d14c62742536d54d14671ebc5194a6b8f5e2d52531c60d01561fdc3ed956b0f5e379a4e8c7af1961273600b860d106a5bcc48b80ab11fa1fdc3ed956b0a231ed428841b7836e227a451c7b50f5e3baa0dbc1b704811d3e15f9396836f1d3c0db81bb0c0d1d3e00b88a3122e1d3c47e48a3ade607c244fc77b13a25bcc49e47aba5ca067a02bc08f00ad0906531877b048224fcb7388a284831eac3bd889f139a1ebc12083a71c5d090612089cd8f1e24fa32ec52313990906535865d0a5a09042f187af1dea36ba535ca6b0f5e31d2535d6e70f5e38ba529cb0f2a522c2244fc7bb113d263e1f289589147228c0d881bb154d228e61981c715811eae5318a53127e1bb6b7988d68c931924376477b8f761eac3bd88a31bf623244c748a39146227a4c7c7b51c051dee3d587bb14c6263c340877a931f1a04b79898e94c71ebc7024a538f5e2f5a3bdc8d717910b06160877a8f671eec50547ab8f56294c3d987bb0bfa282a4edc5e3038e276a529c7b30c42) (ReplayFast.packedGroup 6 0x73693c82c305d2071e04e86f30dca44a44f68ac70de62c0c372951480db05f40d8806d1a462cfc7098ea501120b340e392f127aa1b7417496271ba21b1489341c79d4a21bc756406da5925484bda806d158e33a437382cd0de602740e1c9ed225101b6964951f2a960374a9082472f6a1af4ab1805f2aea10143c482ff02da070c39e86f3036e02744f683a514e601b416186e52251070e3c38b39166e14ec2f286310a1e027a0dbd4711b2105f60be81b707ee49e40e18b691bee35347178419057e51e411c8e92838724c40b941bb95fa2b545888239166506de0be9279168207ec6928e1501120ba40bfc09d0de615f20bec17f02fa0c440bf41b1802e000c59e417d8cc202743078d4d1c5e3b840be8eea82ff3aeca8f809d0c1e349470a8eaf1d4e05f631386f302d61ba429d85e5096a190c7a888a482e7005c0018b66824312d428140f7847a0fec3a4836d04e503a609193b881bf5d3c74f40c987f60e740b980df05e650645e5884c816b2a2c56640a195460234619408595a6023467a405d81162a42018c08f154d005e018801701d20174b7387b280bb1eec0188085002e14ac3bd842901d21e245058a6514ba1d1c4d38a590b7e170c1d580a1021a235c11e96372c620bdc4be86510e1a0484137805c8143005c487803114ca1cbc05081c701d2282c2d389a68143005c30540858f7600c4042801714161884074852d112e1f5c05a8a650e5e5b9c4878067037602841d589a70e8e0ffc29a8961219228d465d826f021a09c41018330816b16540e74085802e03da00fc16b03b9005e0428017003e5bcc05a868114f902d600b8085074e005c3a18084803f146c00b8085134e5bcc00f81bb014202d43e283a911ca0fcc210843f05725b9c35e87af019231a42f08cb08193032403381bb007a5bf46e240c99bce28ac48640b5810a007c0dd80a1002e00c40db83a707521ada00fc085003e005cb738591036202843e28742803f021400b96e70b2206c405096f314d600c412083a72dce273200bc085002e1a0449e4017810a007c48b81bb0142005c52b80c90995007e04289170376028447e80b50842240494b88a30a223c5c3f487f502fa060400f853e82fb021448b81bb01422404064c595114502d604289170376028401881cf048223ac1ed8511106a28ca042c03102fa02d4042968102fe221c4648a68816b02d40be808502fe147418580b501921fbc3ec808502fa05fc46480310386273c53d87af1b760194ab7417f80621ebc683417d816a06ec0be84cb0b2a0214a9480310f5e39820bec0852a5200c40be808507f205fc21080b500620eb494b843f0572273c3d7852d13be36ea0bfc0852a5200c4117817d8f5e39842d18be8819300c44e7956b0f5e36ea05ac03114cd02163da8031819203a40188a35002e1f7427487bb150500c606487bb0062187c52c80e90b3a076413340318f5e1eec0648d8501921eec3d78b410a5a0924074862105fe0784042952100623802042c1e101921eec3d78b410a5a02d429583e701d2243c0e885e300ca3bd44f2888b010e1af470a85fb08522a0c0428266816b03243dd87af16820bfc12480e9016a00c46c282ed0376081205ac0c90f761ebc5a081bb121e01945a082d904920bfc17680b51b090326064817f02fa221cb409529147505fe06485a3045a1ebc06481cd05fe05fc0be8249006254a4538900e81930324125826103e216542414261849605fc0be95210016165422682810d560982140c0c902fa54a42a5417f82fa54a40bf8281110e5a0451d4281845a032426c81c7049625e42c3424b82fa54a406488ba82ff08b412581cd02fa092ca94828105fe0324080817f0b4624a20bfc3f902fd092e1f3822d02fa54a406484d900ca55ac3f787ed103620bc4fc82d10496035c45d428181a20354140422d82fa54a406489b50b46181a0bfc2ff04920784500914082fb05f41fb8917019224240e6888705fe08b493c845f153e23f20bec0c9121214440be893d084608b477487ed0fce03442f18917039a0e4c0ac86230b3a04240c084cb2dc223f4043876c82fb032448485111dd21fbc3ec87e90fea245c0e682f5127e529c47e8065153608b2064c17d062205fc0be80c90376071c4648972819305f4a9d80c88497078444682530d7a0ef4b8190dc819305fc0be824b2a52232414080c90f5e31d46218cb107b616542658c688193092c3d7817d2a520a041d680c90b2a27fc4a742818f5e32e2125c17f02fa10b4a9488c905020a5412587af06fa25e4672437dae9e1fa43fa82f512f236ba125c94d04960df449787e90fea02ac3d78d4286fb1ebc76a4295852a0df42ca87af12421fac69d437daad61fa43fa82f50f5e19742f185431de90a56ab587e90fea253412580ab14be1b14699428182fa2324a9483ad07f25a0400581070d9e1b2414082950b2a13341e8878105ce1a5421f858f0812042453687af19c90a563d78dec850305f41fc81070d7a54a41d6817f14be092c2ca85a10f5e386c4ff8e2884971ebc712417f82fa0fe41d688c912ea05fc0d894df0882092c2c8417f82fa0c440bf424b8842507c173417f82fa54a44da88c91c220eb42c8824b257228e41408a6b010201ac310851b0a6a3d0c0bf428182fa0fe446489750b2254a44da82950fd21fd41d6800b020e)))) (q (q (ReplayFast.packedGroup 6 0x3740b3417f884a082c9e88bca82e70f74a388999258623ba074c6c31775022604494d700d902260b987b1036101b603680e92a9e022457f818b0de20fdc3308ce71bfe38140b586130a7605fc70194ef083e37e408a87570116257412084f6831703a4aa7806d011237ec3d88e0482ff03a4203806d01d2553c044951f1bfe14ec964805f1c0a1e1c67386312a4224c428786bd03ba37f2044c0890f5205fa075c0eb158505fe074817f29be0ae4636860507ee53bc20f947f00be198437880892a9e01b46838e611c72189c29d81151032007c3fb8e59102e49e445f8dba82ff03a42fb92f502fe0224074954f00da062c0dd81b70f5a0e5c718418b831605fc04480e900da1eb4aa78db12c0a073471e41bb874a063407441b78f5a33ea0c5c17f011203a4aa7806d0f5a2c520bfc0e90bee553c0368e4725ea03a4036954f16460814683408981d2553c03680890de20fdca77841f062239ac68283971c6d022607485f725ea05fc07485f72a9e01b40c5840124ee06ec93781b71a0a022472241b7880217dc0b687892b3e548412381b68317062c16182e90f62071a0ddc3a5031b4a3c172418b82fe03a4aa7806d1a0e0814723417f81d2553c0368b211646547c20392c90f0e2c6c5619521126218c402f853b0d7a07ec58c40eb872e2c4a044c0e924ee017c164840d0c2602240dc89b9137d03a600b81cf00da03a407583ad1e5e062cb73817f22e6469a0bfc0171a923a3c5b2817f1de5062e00b8b1f1c6a340c734817f8112210a075c0eb03160eac41a953314aa4a642df81bb049605fc0c687312c0650a20c6c2c90f5a06320bfc017106a05fc75c41bb802e20d4aa68b651dba37ccbd88ef2831701b40dd40eb82fa005c03680e9037603ac2b78ad1167a2cbc08a818b15f20af400b8af90f1e0ba436188350ebe1b748c9418b802e2b4408a861307fa49e45a8818b16b214ec00f40ebaa9a079a074d517002e01b4075929301d216fc3aa92991c86103412d40eb802e01b40dd80eb0666079c125834f04c206e43d68d4a84c3005c03681bb01d60ccc0f3824b2532177441a8d211d7215ec751424b802e2cf43d68b6683cf005c6a489a303ce092a12dc017163e39a4308808d0dd61e9c47088250f961d3c09683011b6d092e00b8eb72a9a390a0f3c1b916c906ee00b8003163d049e36186c11bbd01b60368859024d063600b8edf1dce37d2074d2930b7e0e94ab48123084e03a41bc825b07864e040c64127802e049c00191a6824f01b442c817d024d05fe75197b11b9d015696484050c0605b402a4127824e17dc97a806c824f005c0368b6516ce23243d88b3c80db01b43db806d02fe049c3d48cf6824f05fc09381e7037509063fb87f91ad61f2427f857e83cf51fc02f866100da18c428787a91c4a079c21e85971c35079e3c28e2506a2387a0ddc17f00da1ea470a417f8376049c0bf81e704820fdc03683eb0f0a18c4a7794790a1e102437487a919ca345c1788292848351fc93c806d29be09bc37986e90f520c1c69d41e782fe01b40cec7a91a4905fe0dd812700da02240bf83f70cc251fca52805f019e537c1d682b90de651e404e819d08321ea40f38ded04723a220f3c7330bce0904309816b1b8a1ba440c843503ce1fda0cec3f728f251fc02f866108320224309927902ca04240ce87f710d2233412541e785e2233443e882d07d614ec39985e71ad622042ab8313062a12fc1c281e684971ea41258ed50bd623b2125c3eb0e662204b6e86fb1b2a54bc7414241846e5c4a0bfc1bb024e01b412082e9058602240bf4241a5e21ea4757822d8bce14ec93b805f24f21e14753852712f506ee03681bb0f522b520ddc06d03761ea458841bb80da106411683f729be0eb415c947904821ea40dd424187ee51e4330861324f208bc29d81650212090400f8a968483007c5aa422f8f522d72116c06d04071ea45a04127802e000c00b919500db01b409382030f6238ba101c06d0f62049c6a6820300da08160dc80890de6027444c420380da049c0ecc7b116d1049e036812703a21ec40ec41fb8a1e07720f8c50f0d7a07762f2809e83b31044202947d00be2c4467b82e1037259aa0e8c017039f000c586412780da1ec403681cf024e1014a3e842d15aa0b24a9097b50de6027431389f52251049e0e887b1024d0746202947d085a022416481b92a425ed4b1d4127aa961014a3e8789085a05b4093956305f25482093c40528fa017c1f082cb2a421af40938afd2a4e205440f83ba824f548430182e50d96049a0e7c01700da073c0018ad0839f005c0be81cf165e045417883832a96558c06787310bf25d04bdc41cf859610b496495212f6a0274ae5808f0dd24494894910f0e2e0e94a048433247505f600b800280db01b41fb817d03a2073c49881d903ba2c3a0ecc17d00da07440e7893124f20fdca3c809d0de61bac0ec8ce3010a34547a788e683b31bac379841b00ba13dc5988dc327120b0429788271cf621e414841d180da0fdc0be831103a207640eeccf528f21ad470541d982fa01b418883f703b21b9ca3c8d150462334a0ecc1d102fa01b4188866107ee0224a3c81d90dd613dc4378e8083b3210c74341d182fa01b418883f7161e1b9ca3c8b3104622baa0e7c06d02fa005c1fb8003002e2c345689479072e2cba036c17d00da) (q (ReplayFast.packedGroup 6 0x8ac902412b81021b7435584a70ee20594026885b0256060420283d103a240940f9c7a3114d046e442877c820f0b8c224842129de0f0c0f98d691dde4bd4ab2811b0b6a0a942f981810dba059c51491ef006e0f441228771020d091637d87a9214a1d5c6e141f385c6112421094ef078a4a5c0f985f3087a18b44478299056e09141ff932914510a66a348a28848b083c1af8167100e28620f9c2e30dba47bc1e381d1869206b463386c118bd041e1f181271bd500260be81d10032002414a8107000207cc1df953b05260e4c1c68313046b10841f982f3097a0cc20f9c10705c60afc14a8019001208d416481e1242e07cc1fc83ff04890956013834e848b0a0497e86e5243108d61f981f380324ff2083c2e3057e1af418786c3133e2ec200cc2e3087605f415f80190d7a0c3c361810717610066171817d057e10ec00482b900320ea40be829508420b241f381e10e6200041c083a3075a1dcc109831305260ab41788a1f01a220c440d8255046a07cc5d887892a52246c39e83dd05ca450417e8599005625a403f41f38bde27da00cc2e302fa0afc14a843b05720ea416483a3075a0c4c1098293055a03445dd806b060e5bc41df400985c6108415c80d906ce10ec9f9817d052a10c400080092a5619e4a988321000a0a6414d824500320f62004c42121ba2ec41d482bf07de0a5400080d903be07cc0fa845f0592002431f82ad07460eb417e831305260f746ba828688631af4218436782fa10ca14bc29706cd10ce171971f28c254ac86e83be88630afc18786c317620fe43d043d98842158c1ff83d9056e26bc42d442780b655440c0431181e6200c3a283112f451066a51807e88230194bbb440da16e05548764405920a407a1ffc63b2df50e4e164839305290fae7ff81551fb90f6e510806519610f4639186c514450d265168cdb0d8634e2187caf5254e0c1c36282be857733540d98aec84a705f43d882808427469c5d882c90626084c18584212592017caa580cf0c06385c97086bd294e0a5415c8bbb057d084e14a91a717624b2402f954b019e0c4c16482f1073a0b3c1c28253057e000c03c8293060e0a0408783490c3220e43e5821284a70f9c11b82bb03c20c3c12943a7870e0bc439994b6873b0e9c378839d12260efe8d38bb087771ea45d843a78de205f21cec3f7084611041ce844d00b61bc41c0817d05260c4c14086e50b322b8417282f127320b221cec3a31e5d0e0e0ab9070850f0bc4068828686fb019c2f6852710210dce01b847686db285c99443018e1e1c0c384871b24d10bde17b83ab2b0d07ae2a981eb26260c021a8c57723e9005e00b96c8802b005c00a434f802e1f821a0c017069d0cce00b93e2862b005c22e4313802e2cba185c01716190c2600b8b3c860f005c5a84301802e16a217cc0170b590bd600b87bc85d3005c73c42e5802e2d6216ac0171a7d0b3e00b8ad08597005c74c42c9802e2c7a161c01718550b0600b8c0c857f005c57c42bd802e3192159c01719450ab600b8ab6852b005c5744293802e2a72140c01716cd098600b8ece84b7005c5a4424b87da193a123cc9900ce3a92120c3f107d62aa2116cad5188607146924205967e06cc0d68c0501da32620fdc617150107c63d48d2283cf1e2c3c6806283bb07746228069189d077603280671aa5073e2fa8700839b0f04a1041c7896a229405341b78bee53fa0c6c7b71cbd062e7278ec7104639f209ad47b091220740af411f8f6e1ec466240ed80b6113406ed55102f902de6fb879f1bc902262588135095d000e02d844d2aa2005c044895100b6113493c9311000601b604e806c8113016c2269551002e016c226808913424cc2044c01700b61134998811f2a964b242c780dd01122352036c6f30a6a01b2044c603090a1c02036c017161a2d4436f8ad080b7016c1d5950e80b701b4a6b805b011202dc498818b0f8102de02d80ed016e062e3db817f8f6239aa076c089113a05fc0ee40b780b601b40448e3d0f82391c3c383092a3e4b2467d8e3f2a4218c402f853b03e1016e03694d7011217dc02d92f518da18c42e480b724f2551c076818d031503b62fb80ed0ace4f520c5c18b0f5239c459f86b51a45062e7398b411ba634947578ebb0d86022c0e68880816f022402d818b03ba02dc2fb92f5031b1ec43db81c6831702dc04485f7234a4bd402d82e525e2073c3d887b7036e2da205bc08900b606340ee85f725ea18c428780b711d20bb43d4818a83bb01b496495210e5a24ccb92842f05da1f0a05bcea71ce62d046e98d2505b201a404588190ff61f6405b418d811217dc8d292f500b60b9497881cf031a116c3d48e711a460bc41c286e50e41073e2fb8701099e11a20e6c8cb0fea20620dbc2e1036d071e5b48df705aa06da0ddc61d068106de7498d4d036e00720c6d2f100da003475d8d251d5e08b45a0405b874a016c076816680b7022463685cb0c620e942fb806d031a49e4aa3843d05da016c0b381650e82223c403955d09e906de5b481b91a99063604483a50bee06340bf86dd11d20bb40db843108b60b3c3d88722836f0bb436e818b08b61ea46e98ea70d8214920bfc06d084a1cb4176885e80b70e940bf81b700b60f14a3e41b7874a109415682b325864b04a3487530efe0dcc0b2418b8dba37446c185251ba21b14752405b80b6) (ReplayFast.packedGroup 6 0xba4a468ed1060e060c6088ecb0222184c1308295052617dc0c593e92a2e033c0e08415070e32d2183c7b71d390ba67658183060e304214ac18318223b2c14a8ed105d20c1e2cc8ec685d30ab413042958316060c6088ecb0f6e3a7414a8e4f07521a04698811105d2363a180c74d111d0ba647d81c1027e5c7214ac2610a421fa43fa85991d8e3bbc69889771699062e1a281831822062c74e839d052606fc5a6418b83962d320c1c18303163a7413084072aa5062e0c18e9d1d9634c41a2805b169a0a4c20782e1052a59ac3db80651da25a046ee41839d96098417483451a620eb402d8293169a060c768953d2a52200c0c541838306386c21092b91b1e54e46ee87e31c9d0ba61308631168e4bd214ac2951d810b963ab81c085070a0c4a18aca859f413c2bc8ffa859301a465480651bbd0b162cc8ae4857f0e3471842b38992131c8b642038406317214ac1b9081e06443db82b3002a03b414983e512ce1f6c3d8885102fa0a542fa96531c9e0e3c6c742b385661edc76881b90f3d0ace0be82e1085a17d440187b11c9e0f841c888d32946099a14acebf1a5e25645a5403f8212043c01f81c085270acc1498ca50bea0a5497a8c36852b0acc1498ca50bea528c65082ad03220a541a28ca70f621b9464782852a7a0702156c7450bf6265487086410c610a565bb82b3052632942fa94a31942166464f42938f52329a0e0c2e903820d144e595491cda07041a28b27073a321c0df8bed084653c4aa48e6d05d207041a28b27073a321c2038e7b1cea1b0429380670dba020429990f083830a4c64395491cda0ba40e08e7b254e1af459382952d02529c73a84071c0e17b403385270ace342a14acb270526321c6de806505d2070473d8e7d05b2101c6858e0d2cd50a4eaa48e6d05d239f4593839d28fe342c706805f052636f416c966a85270ba4aa48e6d28fe017c1ce8d0b038239ec73e8b272d02529c73a880b1c0d07063d48e7c836b06d40e08aa2850311cc6ec8470846f05d440091c31c99084e38183010e2e1c4492541d782fa096a0dec785096a21249e0413384260022036c06d077a0d4a015c2f3083e192200cc495068a408200bc17d001300ac00c80090bfa094a004c253052604cc189801900560024164836307520c2c14086e703ae0a541c681ff0de648ca004c28107760ab4015801902660c4c14980d105fe108ca9492e1052a0404a53800903ae005c37981ff22c104ce12983bf00560a0400c83a3026642cc464952905920a541718293020226b437286f30a150066015825308460efc1fc92e108820064173406d88360b143d3402b805608dc16781bd057e01b2167c237060e0b3c15a825305020c2c004842125c20eea15fc27f05c908de15682cf00560c240de83bf050210743c381692de6537c9a894c72d020b9416482b908420c4c15f801707d20bc411b867486130a0401582cf234e2ec4b7982c90ada0c2c3d88309298e5a04189828f057d15b613f825305cb0024a6f402b805615b418391a705260ab45d8825307f25bcca9494c705920b94b788945062515b615682cf00560a4c8d38bb10ada094e12983088adb17b4a638313050259f43fb87db27fe504415f82c907521d1c4d3844504d6437a2b3c2cd0bbd155e9678986856f2ad415b450982d2019c28487148aab12d44eb45358a6a005221ac43513d639fa2a5c13f10020d149f8913e8a7f17c496894988a6f1b144fe45358202127228ec1e710950f6e1ed90ef1b250f6e36186c11aa5092612483db1255080e124851d155e019464e41d984061edc0ec452d80d220ac0328c908a571d8c53f8c768a4b1c2c37f909c8a3b01a4557420384062cfa28dc1cb037e13ea288cff10dfe3fb227fc5f7120e51aa274d06502a2400a034c06700d2041a223d399088d13667eb8fcd043e3f2a267d0311b564112266ca050942125c84144cb8dd238ba262d255043e48ca25fd65319f912f68bf815123c5039e4fa81b5065d031627e80c501ce237a241c5c10c5511feb75845a886310c4b75446987122fac5ed445f91f2494222ec5750aee46a21b9c3c12cb10cdea2b83370cee0dca21dd24f24a61314876443593d6043c69a443182a63f8c7f6821f1fc10a261448430886705447fb4431948a052c7fb44198c764ba21f7ccd30f5233521f3c7b10f6e35321ecc61b072716241b3c5c129450d3e37286e91c3d0cbe37286e91c290a6e4c993ac807f17d470b861b07461dac2b68507053600fa17ec74d1329069e20581a6857b17dc02d8418820714f42a2810285371e0425395a885331d348694245a93204020e8c803291a040a0c1c1ad2b421fdc3ed855502cd058620e8a0682570bc41c396708237230c1ee41078236041c62d411b82362dbc63487a91462319a08dc2bd0236186c634894b0255046e6318c69020e316c08d812b8f52319a08dd5290b323182083c7b118d103363df885a816f0b8c21094ef252e18c4224810705420a7c9ca811b016e17cc21e94a30c5a03340b0812b0d425aa20b0c56307fe4ca423f40cd8b920f141e18bcb041a04acaae84e7019a4e74197412b878a50fc32b885d0cf619bc50c878103064bdc0b040b7853e0a848d280810dba04ac12283d103a20d243d480b6848b091414d82990dfe495a14dd139014643ca14cc22b0dfe48a2122d1b523c2))) (q (ReplayFast.packedGroup 6 0x33c168835301d22fa21a9c01524f20fdc1d48a36869b0d34a8b8bf8869b545c3d4801512622fda1a2ccd1007d0ce636e828306924332189c6dd07a243340348248837b14ec0de430b8d46014430d92e884e309c436d42498492379a184cd7b19921e7c6c2430782da05bc0dad36f036a2b1c0d58aac85fb1b943748b1085f3131490c42ef891251ec0b2915485d3059c24e8014829305240a883ea8597053c80542938526326a0a5cfeb02964012160c9f50222115214ac609096600fa149c0d31d5d09862638b9684b7054480242538bea04ca11bc0d9262a514426a88b48407078c337877c83d311ec01f41df828e14aa0ebc0d101a636d20e0c4b1099a00fa0c5c04f27f5060e21d90e9098643aa0bcc683007d04ce0be8009877e0024b7382530012545c0994129ac6e0322041c53b05dd00fe14a803f1d3a0a5401f87a91d360a5401f82cb055a04a401f82950106346420382ca82530a5401f9556810700fc14a81e905262cd40d6819105961ea474d880313761fa43fa8308807f07a41498129007e020c01f812902f200542f9897082f300fc1a28179080e07a414981bf16961ea40c54179807e0d1409481e9052655b40e08179080e1a0477794a304c217742f98015037e2d0c5a28b4b162e0fc436083a682f300fc09481e90526020e16081bf04b500fe0eb8083080e00fc09481e905261a04777823704c25d3c8e18ec48107075c09481e90306077c04183f90bea54a408094c52946152a041c183010639340c187a91c9d020e0ef803f03d20a4c1f4852101a205e40418ddb00ca2d2a041c1df007e07a41498521282216cc04183f504060704a698ed105c61b945a58e190a3e2642101c1e9052600fc0ef80d1282216c40418387082a355a0efc18302522f74608812903d20a4c01f974f181204a43d49529181d060e0c1880303ad060e0c1808303be1ea40948c110106060c0f48293007e077c7958ec683bf2d2c7628ed1007e07a41498129181e59b41da8a5b1bb60d8cbae8e18830723ec0eb94c303d20a4c01f8183019e470c44b81c101063b4476481a18dca0a120c1c2fd03ad020e01f81d7025207a41498b8f010634bc29091c31e5633f406782fd1a51020e0eb85f5097e00fc0f482932e9e54a4694403f83ae020c0c1803f080e068467e403f83ae060c2fa965303ae060c04187e90fea04a45ee8e4f2e46293401f8e4a8343075c401818381061fa43fa812903062f74094868105f1060e0eb80830fd21fd40d0856f0306077c67e8eef0b3239220efc7e90fea06842b781830d02077c1d4820283bf1d3417441a18302077c1f983a903420704143c76b05e61e041d08c292769077e0418e4f0f5239320d0c68106261fa2041c7e90fea020c14381a103be06040c1ca4d0305077e0c881de8343075c09481a1002a272c5c741a181060c1c0c1828703ae3bbc041818103d20a4c06882ff025204049ca80870fd220cc40f837103825214a6283f506161ea46ed81a11c310c2e0eb9395054a2182183c287010634bc3d48182850f020c3f487f503ae04a42039529050e2e3c69582e98b3234a2143c1d70306101cb918287298e4fc2143c1d7080e077e09482f881070ba40e081d70c3607a414983e905fe1fb44178129061600540688387050e261c0ef873101e60d341838423272a3bbca51810113e2451c19c855f07261cd40418430869b1fb40f48293070e03443f3810f02b10c4e3fa9621060d0c2e82581d6860f349c69842f9971e3044bac8a9485d3075c17f83a30ed61e043be866f2986531c42e428b87461dac145878085cb019c60f422baede5d8a094c12903ae18c45a3897082530eb409482038efa020c3c1412983ae469410194a7025219bc357869503ae215c3b890250be65a04a518453114e0602101c1290cde1abc34b8771204a075ca6f83ad234a17cca5182e7146e060c21083c307f20ddc1728180825304a41d681e905d2108495c935128c20be410180810dba432c86390cd218208ac1ed42f983ae0ba421083ad25724d44a6f82b90be64bd4a51818303d20a4c3d48d2f1bb610445a542e983ae537c17485f325ea528c173845303065a041fa8181298a0c1c0e04129875a223c47d81c12a7210840eb88030d0204a40c182f908a60c1e1428d2685f31ea4764412987e654e41e5834d11f610840eb8631075a15bc30d94a30b8217cc3d58c3f05f20e4c2c6878102524c3217cc2ff028e1dc4ae6830723be47648de82f90cbe22243544307852a0e64420888905f107a60eb81e90c610a761ff85630edd07a618381e92a2e0ba430094a3073a0d140c181c1089a1d5c81283b707ee49e4a3f94a52a8e139ca02830b08a6108422194650106198c1d4928118da07a41ce805b068a0fdc0b685cd053a5bac6c38599174d0c2e1a28285241233643618d2e860f07a4a8b82e90c02528c1ce8345030607042268757204a0edc02d813f28fe52642e4863109ce22b4a02915f0e7e1dc43b984c128ca108422991c52412478c90388c722fd07a614a82e903d20c1a184c295068a5d6468c41e9852a0b2c74e8615166a03b45fd851f10b23464045841d03d235e2183d2791b8d0ba68d281d6852b1ec4aa981d70bea1ec4a51818284c3033ca52880083070a5414982e903064e64727418384c20a54149818310b234c20c1c2950526) (q (ReplayFast.packedGroup 6 0x109e3d88c348837071468e44058aee15d48d543ff82660af607682bc858f0ffc56f82c716050ffe16f82cd1ab90d461a8917a87c7124423043d5892211f201fc6a7007d0f2e24f803e878b145c01f43bf8b3e00fa1dec597007d0eee24c803e876b125c01f439b892600fa1ccc4a1007d0e4e30b8a84871b5d6456040fd88ba03f2124ca21049100ae1cd802a818b030c062430f8d7a0c3a165c2cb2041091e1238b3e803f185c00f418f847a063a0efc1df14950e262f586ec860f051c1834377900604ca060c60f01810dc60f3892c86c70e541a9c391071635921a0c38908d22e92159d16f056642d2199c67113b90cb610a93a0810b099ca94818080bb0174042431f893600fa12dc25b20cd0c569dd853d025d0b462d2803e8593099c70b8180853b002414e843d007d0aa655981af16710a76004805b09220a440ec87b1055a165c59c4291957606bc5a042839a3606b4648425d8682002212ac5770aea465a11ad2612346163c2bc826701e606020eec52f001104ee8c785792485049e11e83f508420f72091c5f304ee378c27940fda34215e492f40b795da1ec456f40918a4a425c37d9094804f009c04880b7019712bc0e0852f09f902de061848f009e1e041d683a3075207cc09d8eef020102463c183ad07460ea40f981bc804f1244356843d01221dc407980fd0c620cb425484270ee24384a6f863101e61dd497b8123004e1a0491586f9262223dc95c829d0196077428083db016e0f8c0f082c91f6d032e57a8fc3046a47bc495831f1549009e3b892f70eea143c15c8123028e042406583f32a72437c51b842104d614c4379809d004e0bf411a812724d643d412a925a846b0c4c5aa41278d822b4ca5d8b0e804f1bcc2028027138a27d41a781ad0d82132c3758c72804f3ed48119017004e153c264831481971dd497b87710d4a030c08488f7020a28fc017820f024e0fd495c80cb0de60dcc35e823506a605141b18fc8846b1bcc17e871d11521fd41b883e320da2cac1c28b1a8247030ca3c841f024623ec1fa875b1b96083c47b81278dba049c57a91ef15d61ea457641278dba0b441e383e323de0d2409381ad196d03f635687750ee210f40f982350ed60dac2a380fd042a1a04777853481fb107c06180fd07e649f4198960d04d64ae412e82398de61764ac9423583e606f4340813f13c617c49d784a913e507ce1ce95512a2e04fa048c091075a0e8c1d48777037a0e74aa88238837b040441485f10a19024621e86ad0efa516404884212572519404081bd0c3a1a0420393951dde18c42228d8d0dba5154152943b02025e241ec8181055207741e8850107b602dc0f0880d070a10dc86d87a321b107768f781dd1f8506f621e80910842519495c80810efa1cc435580c3046a18c4a6f94ef26a2129c1e186dd07b20a440c08005041e28fc3778377256607cc57a8fc3125606f418985eb0bda179465b41bd92560a0c30c816b06260c7c5598107037a2ae218fc06b0f522bea189c7a916a507ce95c86dd084254e4a3282d1016e07cc18f890483e740940f98312846b10f4048842128ca08e41c69343087a024495c842128ca08e41c6810110061b74294877d0c365164002820f27660ccc32a8235256617542e385d911890e369d784a713650cce35586ad03ce5e2498b8377130604042ae83d511de1ae49fb4239842a08e2142cfd11f9608747e641458116023466340918d564c8c3be94590d4a030c08484910c62111428784a705721bcc17383f5039e53142208423013a0f640c0814500760a1409f83730122051c35e82fd0e3a22a43fa8371214a41b41999225043a48d21b8cad90bf22af2142c02f050a016c6cb40918c62143ca3e835306c602442a18d951b4e248c62b4091a04a1e8c3cd91f9012247121b1c9c513ea06b462b86e7188d0d4e1e389c513ea06b41a6c6e514e90a4614894df28b2108495c929726a253bca9c80810dba372c0c083c3078a526432b85cb0d7656e4150837705520b4405b83c723de0c7e1a481ad0a6d0b4636e83db03ba241486642a9861e47bc8508aed0eae2b72148c1bb24550a1611c861d073a1a0477789d30a6908e6061813f2a2e113c07e41a18dca366a075c6e515d90156226839d028e0cec09f947f00be529406783f7034203ac21094a70886110415c8381047206cc02a828505e21ea45708aeb15f61bec5dd42858f522c8202ad47f294a1e249538b0500a908e63ab810f050a40943ba82a881d7051c07541a1828e0ea4a32842101d711341ce833b027e08e404580e901d60e341cb8ad881d7068419d80e9073a1bcc372814d0f52166457083a914a60bc40754239873a0cec09f844d01d208e440c87fb0f96184ca3f805f294a0b4414886fb0e0e033c1fb82fd0842529c2208afd15da2eec1d48b2285230a44053803f087a2d52168c4150c260444a3f805f073a0fdc0d989b921fa26fc15c84430842027211cc3cd089903a6a3f80150c62139c95380e9069a0e742fb86e504721ea45cc94a3011613dc226423981d251fc00a863109ce4a9c393411b8a3200fa074c0e90a3e2a82074c34d06760e745cd873b002a49e45e38aa10bee0fdca52816d01d21e2495380f32a8e4eb418f844d027e0b640458115047246448828bd70546046a074cc2d1766005493c8bc728fe2a841a6805f294a) (ReplayFast.packedGroup 6 0x1dcc95380b30d9e0ddcb4081f50a5e138c00a84072166002c97094e5084204fc37981fd013a1364351801900f61152059c0af07020ddc5d08a492a5203cc859840701d22eac3988ba316da0bc44fd9670815f02bc22280150d9e0ddcb4081f5015302a400a86cf06ee5a040fa82dd20521ec45e381e117d102be52480152d022e741bb8ba107f242cc20380e9087e2e8c5c28bb313f610841478b9e81532e945dc8bdb01270b4c0f090288093186c75840338066012422e81330a5e00540f68463008e072c0df81b3086200340f240478266118c0f6823d0572011c049861d070d024e02385011f91011e099846303da08f402482b901260ebc1fd804704e60c6419287490ad602ca023c45d006604cc29782b9009200540f68463047a024c1d7804700a60fec144832506360ca4017927b00fa1a249cc804b066e0d9c24c84ae812b1dd4112404780a60ddc1fd823d008e13fc04c8cc30852285c97e95f8812700cc22e813308c607b4024852f002a0ae405781bb0166025404980f701524db20ddc13308c607b4024800d239e562480a804908ba00cc099852f08660052059c45d006610dc09940af80920d1c80a40a9805e127203dc0af0af215d48814049809201ec05440afa26a15dc884407b837604cc0768437006501de10d903a809303b40dd80af0c5e083c029804900f500ce0198077002a0b4418280330a1a02cc1d7844704b902ce284830101664052286c5f10a1214349d682668a1b00cc03b850b877e0052284c0770a6502ce0599066870f10a434e81a8860300cc170830105be2e92180c2e106020b7c1688d7c860300cc1a3838106010d4e1df8266868f0d0415f82db06a50afe1a082bf1ae20e1c6b342bf97d60afa0f2c2e1068d02a615c8be5015202cc7ea40af9b1202bc16f82b903da118c0f2823d2e661b54a1540af8376362407680ae886f14bc057c2df015d057635e82e4815f10dc1708308806700cc0ae82b9015d139e84d8497879641fa1afc3cb202d06c60f68277064e118a0aec5331b1201de0f68049ad0206c2019c0ed037601dc31780770376083c03b81bb26ce012c0248d8901da1174019843728d2125a024cd89037603b422e84e700ee0d7c9b3809d008e012415c8a5105be079495694590f8e05720f2c2e103ca360a03bc0771b1206ec280c2e101160d1a277c1e904cd133680c839b202d01de7e48d8900ed016e02d844c806700cc272936c8837106c23e44c586560412123c2470f52300a231c2e1058d06ee0dd817c84eb15d480c41bb880e06ea0f6c2df05b20b846a841bb8572537c0d8c2df08b503be1e3845a815b422c1cd907e80ef0b8407682c7086e06c4231883f04ce187421481a5037635a40498891016602b405482b905b20b7c6258d510c1e08f407b83fb03da00cc03b82751af61af42f688cf096a219c43980a70a0a1b8c0f492c5110603ba231c43705be312c6b382c7107e0b7c133860f036218742038d831dde0c1429d85091af6274c1de443785c210dc1a3c2df19910c1617082df1af9074e2628fbf098a133481484ef0d2a4c140028c1720a619ac01692f9207a510c7fe905b03a61dd483083050eee417a182c54f068e1a3438f830511724b6445887970d7e118a277c4c528861dd44db8132899b56fc26244c9a1a604ca262d055098a0e6c82984c10b5e00dc4a98777098f265409944c5a0aa0e6c82986712052074c82d86650eea1ddc830905f0aea1a2c38f885720ba1acc3d188208983415c1da905483bb14bc0be81dc87ab4d8c1ea44bf8c3622d225ec43d0029117e04e809b008e1f92020c041068e16aa202c14d09790b5668b87a91a290a76409857708bd053e812814f201908d620282348463186442941ff8f7e084208dc11b0fbd01b60368d1d0f62350a036cccd05aa12fc0368b9329be0b8c2508cef1a1e350c37387a91a820ddca728cff046234f2036c4bf199a2b3416f82d5053a30ecaa895171a86529c69e8d0f19de044c308875703fe1b9c036429d959a333425f82df037e0a746a083772d0233fc69983e9108912fe6668cdd09822e4c25f8acd05be0b541bb92a719fe1af42628c3b294a51fca8b80cf00be2eec68744c5837e130e03287cc89830eb451b83f9097f350414ec7a91a8504a6212812883330764004819916720a742df85c90e8a17ec2b284e30c6112c629784ee853b2cdc28981d903322ce414e80090b7e17243a2948d2952542c2fd8565054e2ab41ef8af10d7a1164067806b292d0a762f585ed167e523455641998012186c03f854909622a4c02d8aad0bd214ec30e8ac7168210743c3816b0c0a1b940cc829d166e12d4289884711ba21d43d385750a050666004861b00fe15242588a9300b62ab40cc87db2e9e2c54259c37703b10666004861b00fe2d04372861d158e107430288dd0fee1e9c2bc819889632ce4004861b0b3201fa250c3f528f1127e17887208673020419c449b87f655c224cc775044a099a24bc49723ea0e6c8f5449787760f2c8f344958f622cca1d8c3b12b8d11ee23d8c2e8553106c1548acc883706b420d4493802607141414491850606e461c447d992630ec0dc8ab286cf186c1b3447b954a06e46254469835a06bc56f4461a4460e6c90f445d8c6204ca1b3c3670b1509e61fd827888a7375c0994437837206b4218c2df1895))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a060c0810dba09242068347004e0efa02bc01f037a035c58981ef0bda015c00a80cd0012101ca728ac51666058403f4057803e035c595800903de015c598840729ca4d445628b3300fe1024210819d05fa030206bc1bd0012107c0e394cd0c6254f4a7784a10a1e0f0c1878af300fe07ec0e78b2301ae2d720fdc1c7083e0024a7783c315e601fc250830f2a7a0c4c39886310a1e53340f781ff039f1e1c3d4817503de17b45ad8ad300d625520e3c1bd02ea04044d681ef298a531c1fa8081061e1b7485b8a210f5201aa0dec8fb06ee007c066cb3100af1ea4599401f838e07bc02b9529003e06f400a83ad00ae54a40f781c7003e06f400a8313019a13f40b340cd8012015c8d281ef038e54a400f81bd002a033429f41bd828e06f40d581ce803f0024a4c85c90be20ea400f940a837b073c00485f1067617b40ba8415021e07ec3d48b23140e155c4cd807f0e621d5494281bd136d07ee5b487fd1641015e02b8b5d03f60ddc11741fb80ae071c0368415001207bc2f68b1b04620fe4a72807f140e045400a94ef084207ec584423180ae2d74117c7a916b5071e02b80090322101c777822f0445015e00480570fca071c00a83ad063a009c0b341c78012015c9ca80870d02101c0f785ed02d208c45908b690f0e185437280a7038e21d4416854d130d08c60ba80d303de17b412086c1074e1ea459141cf95aa1ea456940578012015c1f983a9088210840e7801501a60ddc37982d105fa0274202805d004e43ea0e7c009039e46920ffcafd067e2da20e7c057075200241f994ef0842007c1bb86f305fa027402e91310aa243ec066c02702c9017602e87a90c4d015e19d800903de08c4a6f83ad00ae17d470b935129ca4694210807f0de60bf40ff82e7039e09ac355827d05f20e1456180cd15fd09f655e8ad9019b04540fd405784620eb419d81ef063a015c18786dd089203345758ad7293a2b6a066ca2f0d5603348f74057875a0ceca5381ff0de60bf413e87a9124e2b54588805715d909f604e8b0f15d6017413e431da34a0022189c3ad0012059c0b28027111d08c600a8231002a00242cc94e500fd0c46a5386f2846308c41f481ef0bda0c442ab8987035620bc56988d12db908c65618b2104622c8a188c73315a616dc5b4422380122d6c7778ad283df088c565800906222d4c0f7952907f22d545a783131652539403f8599002a53bc2108397160d0c4e1888b53298e07be0f78b3686231ea45aa422396aa0024203831283df1ec45aa419f882a565a0cec08f160101ae5a98ab900d62bea07cc1ef06e103de3db8e92818b27bc111401f81ee007c1f980f905d213f467980c52a724d5a07cc0f701f213f486f40f981ee1d3419a40f781ee0c7417440f7a8ae0024a61935f25720024a2b88fb0de60bf407c889501ed03e6202928b00290156990819e803f0024aa7801500aa2d5400494a501f22d741ce8ad501c60fccaa88311075211345b484410a760444210801f1621015602a95170012529407183110f522cc202ac0092a9e00540ce955100a9067600494a501f20e7403695510b32113207ac4b3026606dc07180f52a9e00541cf81b3039606740e88d22833b04ccaa7801503960e7c0d9819c87c3151c1bf4255a07a40a48ee821d03a6414209dc25502750d8e3238486857f0d8c15f43b989aa00dc2ad8c16873f2164099438793ce2b7a1afc2dd058d09c633c8270827b365cbb7813c868f42f40a890ec835f17cc9e7401380261b0455c8ad3035e2cfa020c68d00810cde83a839b21010c6e45e94c085530aa423e421793ba156c007c63b042e003c98243198dca3492182c79906290c0e1f088d28603013c9c8849c83e307c469242f18f6202ba169d2f9058753049ef947b256d0a3e84a83bb210909ce3bb8333132a4c9a130c3cb21290976842839b20f1086eaa88132830710ec1308182842f18f423584ba820f14dc08340d1996e03440face5f01a632020ebc1d7020d07961dd901883c30d7c80e41bb873e1d34bcf417783d2141200bc0170016060208dc94908ae3c4207bc13f106e108c30e95da802f04cc25e860f002a03dc1ce89cb002d03de1e2813301d203dc057800b02361ea43b08b81178a2e6416c8065083a0c0a08dc0af00161c9a07ec23d084a4a7c37a40f7802a5a0493c80af01ee529c379809d03fa1d84372911681ef02bc00a9681143902ce26a855a80f707a403d40af801630b405787b7180d02be0578b9b01ee02cc5e340f7858603a45c18015294e2f5c37980af1736185c07b82b9154202740d693890a5e046a07bd4a70de62f5c047819114362a8404e82cd225102ce55082c301d22e0c1f681ad0a3e022c03282d9107659ac31a8c2d07721f547ac92a6815f0b0c4e5801481530e6c829407b938e47d2005c01506ee002c15c81332d0202a45db807b080e03a45c48be9151e2dcc20e8065035a59aa054c0a914920054099968101522e7400582b9080e03a454489fb170a2ecc2088b6c815304cc1bb80150bfe5a04085800b0f1201ec953952901e60fe420380e90b72040422e852f2baa138c51b83a30eee1dcca72813f0152085c01f846101fa07845e040a9add600fc2738fed1f82401c2bc817716f901ee00a800b00335a04176400b826600541bb96810d9e07d405980a90c62005405780f30eee) (ReplayFast.packedGroup 6 0x513434890a50836409413d8375002e0efc1c181530302246c7fa441b85da10444a9863288230cd404287dd077e2892204c23d289a1a5c3488953182e5144003800506e6585a203c69301590f9e372822c87c711a466443e1878a1a4c84942919882348c69c83e505c20714422422d845a0a421e1c3c308b908b611681b9035a326a1ecc22f07af078c10643c384e2078c29941af838a4702038d35f28ae01c40d7426584ca080c48f43b3845e170c10540cd819a1edc3d48ea6806300c455143b185ca219c43887f50fe60ec21c4c5130a3e07ba111c53d0711027e1118515013d0a461488ad4826708bc2ac40f981f204ca0d7c1af026509ce1398132874f141c099436786ce04ca1ced21d026508d611a8132872f22840994391896204ca1c4d3f902650e1625f813280930124099437f939604ca1bdc45f02650c2e1858132804f009c09940cb819604ca0f9c1f30265048e091813285330a640994379a5ba04ca153c2a702650dd61ec813285030a040994207840e04ca156c2ad02650916122813285370a6c0994371890604ca0dbc1b702650dae203813286d331b409943598dc204ca1abc94b02650d564e981328687500c0994341927604ca19fd2f502650cd64d98132866310f409943239ad204ca18fd0f902650c76a52813286271f9409940f381e604ca184cde302650be6870813285e74e5409942d59dde04ca15fd2a702650af69d6813284ff541c099427da8fa04ca13dd47f026509c6a51813284df530c099426da93204ca126d1a5026509069db813284734d040994231a6e204ca117c61b0265089e2f8813284231874099420d8c5a04ca105c629026507c62fb813283c717cc09941cb8796414a0ddd3af026505e637280ae82e322cc099414382a6407a081c1bb05f903be09985cd0b8a18b2061c0091549014608381bf15e9006e00d8132809b0ecc36c400d826617dc200926f000601340288143294e030c1d78133080208f40b68355001a000c9c8826725ce3c042bb8f1c818704cc0068051000601349c884010286529c11e80c301de1094106810307ae079c1bc81e302f205c40018467046105e60f381e30f1a4a8402282270f05040e29c88d50075030e099800d00a2000c02693910802529c1338143047a05b4973829d0d42216c1b48f930aee3d9a026d2790006005400194a70286082c1d7804d0411014609984010bee49bc09981430006030c0028051009a040c45040c38266289c0a180110a8a030c0bc885b0ed604cc30d858c82f304cc30d86a10d46164a0b8d2e70089039607281d8828704ccaa8802da4f204cc006802d000604fca53814302e204cc0018015001a00b4a5382670f72044c08888e319f2072c1c8901482e303bc7ff41438006529c01683ae81df0afc1a040e5836601ca03cc30915bd00b6001802d02e2050a016c133080217dc016926e80e70f9c0f84045895e05e2016c13300e61094001840102da00b4108813324ee04cc11c802d045e03942a494a7000600342fb80792932530c31880150b9251342b2877106f626ac02280ee847300b40b6823d084a100448e80030f021da44c2851d06d600ec03c823184120052117c8f728b21e0a022c157008908260fd8157038d00ee93b8132805b04cca53816d0006100411880fd047a0d6421283dd06ae26dc13385490a7208bc93c8015067609fc1a190e10c6200ec3bb94330a66053c11c82cf0412202496c85791ff24004016866b07c508e6342868d208d08c6099822f084a000c2e694990f1a0f5c481938307c20dfc31d81e30ed608c4246817884634ba4257422f8266000c20085f702da08bc07e85cd0c5908be099822f0b9a5262117c13324f208bc33b93d71dae09bc93b422f847a10040b683592e8a13f413d81330ef2513431842238a2607ba110c9490d0e3c92039c07324ed084607e938307ae0dd20ffc7f102650116815903f20ca41c4022906283f7134480a41d183f640a40e8905083f7088437b40a9815241520e8c21d207905f6ba288f7052903a602f838881bb1f44b75402f82fa03b401780dd01d206740e7c3bf030105ce08982d4805f05f42fb94a3039e05f4a3f802f05c603b4074839d02da05cc21c8c6d0b9a09b40e88357027d07461ce89f50de60b2a0e7c17d28fe00bc13782e301da03a40ce81b32aa207cc3798181022245f437d917e805f545c01741738de627d4810815720d900be173842102fa5294a3f802f0bee0fdc0b69465087a31b49be8ce12e4a063c2e6832302e5071e7fb8151202906f66c9879f1b4d06ee0d989f4833b04cc15e819d2a9655d496486312a8e33840e8419daa42180c1fb879d073a05f436a86cb28fe52940018015294e507c138844525c24a6c20f86f31296186c226813f291a1ddc4818211059609342cc81a082eb03b420d41618f523ab207dd6b310a9033675287b11dc103060f7809f8926124202bc3b5063e41ca004c01f00ae54a4066800900ae18c428794c300fe54a40ba81ef074653141fa830f013e1ea457e8249018212d400a86250e620c4a04fc0572a520c3c0ba80090c62143ca61807f293218142a481ef0bda088c5b4806b083a1e1c25a86e5013e15cc2b8887681f31d941d1841f1dde0fcc3a682f324fa112c0dd80fb089e1e0c1988769130a56f49f780f90a8e4ae411c40d7ae72)) (q (ReplayFast.packedGroup 6 0x5164a2b877925d6011209ac1190fa2089204ac4a7012901e60b283ab02be0784266877700524a541ff82f91039011e0b2838102ce10f413383ff074a0eac22d80eb008e01e41989681055a0bb409a813b0eea10e203cc3ff02ce01e43d889d518ae36544c78cd4887b059c138825308b50eb616f83998a4e019cb598f3c858f2c9468481ad190908160b3820483870274379816705d60b1c0e1819880d701ac3d4824881d701fc55e8add15da2b6c075849e82cf0eb421e8167087e0e6221ec3ad0879059e22283ad29be080c0b38165004e01343574297852e4c7a222c445094e1172222c695087e3604531443f875a10fa220c4a302e110fe1ec845d0a6610f60b3802702c907960f2901c8823089c508820c874f0ddc080439586ae06021b6c41f24fd0c0e62b8d9500ce2bb2035c06b060601a40328cae860701ac0348de485cf18bc2698080854b06d40f04025804a0932057c29505ce0702012c45d03c61b8c15282ed2d02289422d86fb004a01dc00784d709c61e640578044854b0a9427186fb00ed0a9638386fb054a01da057d2f9298216142c0899d0442176c1e78216804b1e8c3aa80af0e0e1bec37f870500ee0c0c1b68025072a0e9c27182a505d60bb4b408073036610f475d969d2bda39cc3ea864b0fb600347238a4f19350e9e0f19057041600641df822f03010e56299908d20ae56fc33682ed00ae1044237436d8e0a1bec03b86ff04220dfc299820b211a094c1b6430395da07641818211074e14ccb4084e305da0a92181cb4106ee2c8c057839504a62b54181827100fd024e0f187a3067e0ffc1f387070e0a10fc57681d906ee5a040858b2305da024c57e443f887a349404595ed0c2e5a743e98e730fea265c0cb857904cd10f63db843b081e59ba21dc1e319aa35341bb96810216341c176809319c910be77587b71d5d0a960e595bf0151035625a86170a06278443d40b58de60a94191408f816a034c06a80a1011e31aa06bc5ef01ad102e2059690880b17bc2f58cb087c31af41d843998f021e0ca60890b008902360468cec834306841cc8579200d0f2e849857920090ed684383b521210f0e12982bc840f081c02d43b98dae40ba114c22920ad0e0e55d875715550bc61788a928667551c512431b85fe2892182c3050b790c1e336836d0d5e09fc2174233834606942148232860b2894088807283af034436181d685ff05cc7fb428f801207bc3608ab883eb1bcc20282c102063fda068c1f505fe035406842819fda0eec7f44261a0020f2c8034021896e12e40318485004109761178304816b022c05a4031801200c20b9c11102e5085e17688f105d506ae55e81ab1549075655d81ab15a907260d981bf187906ee2268cbe817f0c1c781407780ee421405f83b5211d02fe03b908504ba0a3c33880bf0eee1dd484f90a103761c7c345857528a2305c81a80370cd23fbc2a9830d0e7222bc42b88b70eb242720ddc22721420cd42ba82c88327320c3d88c76817f41ac8f680bf015e064c372909c817f01dc12e828f037613540f18f29210a3c9c1f08385017d064e03b828f032609720ddc33305d1054e00b8a2482670ee419940bf83d20b2203bc07704c2001a03bc3c31f7d00a60b2877508a5001e0039079212a19c434a8029100a11ca014c6711e523c9c7df930b000a11d41c284d50375001e79386a520f23ca41cc908f0052427c4038fef000e078c26a804125f2428482481530ade08bc11b85db03b6160c05f9008800f19ec0e48473000e00144e08653026500a61cc908f1e523c9c01490a10b0a010434f94c100ee4c1400282808083078c26a831a80530e648478f290d4a3c9c38f802903c6135497c904902a615bc11782370bb6076c2c180412011054e164947b0af24022014cf290d4a3c9c98a903512d6152497c81db00523fbc4e0822f00ef085c996400f80ee003c0a7d08b0776426a007c077029e08bc1c18f3509ce3ccc00781e30875053e1df818104ce0afc1b58077028e0e0c27381d5042a053a007c22f00ee3cd42738f3302a6089c29e89d90bb6003c47a415380ee139c99681531fe910ee26a85db0b06053a1c1d09303430e6484d4077887a10ec0f182d1077e0e0c79a908b1e6602b41da86712126215c27184d5214a1abc16483850d2e09cc11782370342413c03b81d287070e0c812415382a6409221dc43b087b510c0a7443b877e02b4993833501090f8e5be83e31915031e29e80c680831c7c0204439a0aa0eec82c4437815210ce383839a886302a412e86fd0735106e3608ea68737421c1cd907a87c7044c0878c3c866f0d240d581068397072c82c406f80de15d42bb919e80df01bc8ce41af88f606bc1f142b382aa0aca173c2e703762702173d32708de11c431d88050381015e02b8336836b06d49a7404d88ba14cc0f182e7009a1a4c17582ed00060dd4106833f04ce17242038225099a102420d815b0eee0a9a203c22d040b01cc3d487b104090f865378c1685cf117402680190a65013622e83ad0d260dd421882730d22191429983e105ce4ae4210935100990b9e22e853306fe0b9c04e9681030215d484387a30c4e3f4a1f0c1e304ba0b242ba86fb210d09ce20383e104e610c61d6841a84e70f843499025080e1a441768003214a106c13981e3067e0f9a20dc90b111d0f8634983e1080e) (q (ReplayFast.packedGroup 6 0x18c0e084e50089018e000800382ce07040ee804509c6018c17695710806000c175829f007e025c7e08fd70146407204bc16703b1018e0228167087209dc023c1b10e31000e0e081dd008a138c03b816707720eec8198fc113de094421c82ed2ae20fec20181e902ce07040ee83b9077640cc4f7843905da000c11095c5008a13540a381e3030208bc1c289c9147a07ac14080370ac1008e0da96ea8043078c03186d30cb1006e0f184b709da008c1bc400186624be4003801b0002059c01088ab07b21224520848728f6005c00282f30c7607e443181f7043207d2010c01b000e078c010800528a61de413894c08083018c4ad81f68043078c13884888003006c003800100824be445581e300420bb4135826909ea286425b867d09125304243947b002200143bf863b03f225f4a2c8165286a0a92020c01b000e00040f1802104e2036497c848914824f7c2438097000a23bc31d82ed03f2198c1a5806107560a92010c2eb06be072a00dc00700024be41ec94c128f628a400d8181089a099c48d81670512005a00dc261008e15e424b400787b23efa000c89b0002001c34d80cd0042010400d81e309e60ecc9ef401b8036137497c95c527be08bc0f183710bb5010633f945110c613c2010d3d9000a4f7c11792f900420c2411b95d328a6263426440219d2213549ec800527be4be4ae28385258211d2003d2f903c6001c271802107b25304a3d82c9008e0b3c10f8ab12075008600384d500020364184867f00725d140fb895b00c61a7c010822f070a2764432402189c6078c164802102ce0efc00b402189c6078c164947b1482139447f875125f20bac10b82c3085210440da831a800f000400380210cfe218c1a04021800e4be40f1804100420af4a3d4041857a5302010c4cf03c60a6c0204007a5f2036c1e284ce80034be408d80070d7a138c26d86770002008401c974503ee51443a886d3070a1a7ca3d81810342280a010d2f90169001e0108007042501060d082c8800f010497c88ab03c6513c0038309007207dca29898d064e073415384c90b922904a3d82c9091606a41df815f03f9001e020944f09aa116400392f90236078cae291dd04ee283412780dd012e0ac411788b50bb611d42c185d7041d03768ee8a8711822bba020d2f9023619fc33d95c5042601043bc4021804218f4ace4021a7b2001400893df045e4be408d84750042375445a40cd8cee1ca205ac4cf23ba27bc38d903280af12b402b408d81160232055c45d019a03740f78167002a02ac29980fb037e043c7708d3906261a0416a86e5016a009c49a831122a1043e0b3801503de03ec0df80ab01ba1ea42028d3b0d020b5405a8e591daa0fd439994c50aae3a0a07dc0dd19621ea465740ab81563b8420e8167002a07bc0d9850f0116571c3fd87d90176364a055c167002a07bc0d980dd0a1e1ea465880ab1cb214843f787d9021e3a0c1d18167002a07bc0d980fb07924ae415c96791c3d03ee65881ef0492379c16c80fa821f07bc0d985210fd21fd4515819e8157185c05540f187e60ea414340ab875232c40b3801503de06cc28780f101f249f476a8f2b0fd21fbc3fa87d90156387c1718d95049255bc6f340f1802a07bc0d981911d061054429810f21623b540678299027e0faa06ec0cd073e0ffc00a81ef005e0fdc0f995170436110c21a84210de601741a7809d220d02d605a81f107fe005406e820c816b020403586dd219a1bec867892503de02d419c95b92cb502d6040806b0dba433437d90cf016a249206ec14703de084411780cd01ba00bc18e827b07ee5c942219391083e108421a86f3069e45fa06ec22f030208440408339022201ac36e81ef0a1e433438983928197044c1df856f0676032c06e90030aea4034a02877520161bfc80340dd894e401c37f870b20160d8480440cb822603167ff81571fed027e287845c812b126c1764091840a08b2023d0070af2426a009c01302ca011c3bb845d09520be2023c16702ca0e941338013045a0f9c04888e10f9618440af80f10756027c023817d1312077423c81210181011e009809f02ce05941d28267045a0f9c04888e10f96184402384790fa2025204fc1670a1e1ac404f4095899e140c0ee84b50181024614687b1058d011e009816707ce08b41338165074a057c06581ff008e1de4af78119280a09b46cb89c500df1ec40cc404782ce08b41dc8577008e4774176827f0409011e15c80c4802705941d5815f02ce0aa440e804700de024404a81c1008a032c0ee89b108ee041431d8677239e26a41a181db09b228f4009879101160a4204ac16704ce0aa429d84790c1e08b41f3878708ba143c0ee80c1096a17942818875108e05a40b584268123198c01a8419131101be0b3826702ca1dd43bb86ab08ba4ba425482350a9e01ba023c16705520ef413340298052011a03ccff70aee4062014c16702ca057c0488079007e26340148267012a1dd444d8224812b5bac9508350805305941d2802901ba0d9a048c091026a09bc0b283a502ce099c1db809508b90edeb7587d1044a0d44a0286ff204104d60af8165074a0eac0b394592e8a198c18f83b704ce40942bc8ff6812305941d283ab02be04d401483670fa25bac3318035189a4b04048413582ca0e941d5815f02ce099c02d881d08ba077404a81352dd6) (ReplayFast.packedGroup 6 0xbac0388438800b02bc00780070122001403080ad00220ebc1bb845a815b0bac0e5807188c602b2030c00f00c2121c0388532802329041694005815e003c030800707020ea41d18017090e4f7c29984890c8e00440028001017e073ca94819d01fe097c2884091801e018404880170a66138c15f81ce8123003c03080af04ce02442858363000102462438533091218ec2718005012102be00780611482001c0b3805b28f6121c29984890c8e18ec0028001048202bc2718091812211d2057c1af03c102b61af8386812317ec22d4061801e0244030947b29820f141e54091801e001c14a94c128f61de440383c5029501de24a8b2480eb03b405b400f845e001c1eb800e809b10bc3d88160801f14cc05740078eea1ddc0038167001e3efc34a80b5265214cc1a180ac801f1dd40038a130eee0dd400d800f07fe059c22e82250a66078c000833f035d003e3ba800702ce0ffc1ba8a13074a1ddc0ad845d098e14cc0f18001067e06bc51f8c170999002e0b38090800f1ddc509845d0a660004003825d00360efc005400794261174299800103c601dc3bb800708b609fc1bb810b003207b40e940078eea284c22e8533000251a403b800b001e0e8c1bf804d000e0e6c3d182bb1aee3354219969c809b14cc0f1889b09c6305c03a804c8017002ca1e40b586e208bc097829a80ef1ddc03b801b14260efc05a40bf80020dfc07540778eee02fc10d83d901e60c1c1478076817f1ddc0ec834307b20c1a05ac01500022a22059c3d7002902b6509800108b502a60b3800a812f050c7f74093818e0e5a03dc68f07a901c6323800080c3099c00bc167002d015e0f8816d080203f44d2403f82da139413e823907fa02cc270403782f21b94016c1d5036606fc62140259e460eec78d402184ce011412684e3077e00840da807a804354840a9401b84ce03cc0c04001866201c400d8021005a0bc400086e505a22d7412e83528003006c0388021005a000401282f128d21e641cd84e305a20efc1338335006e0b7459c4025a8d200941da402d803601c4016800b144900b6038835300421e64000803f05be00b401bc00100421e640b885d30b1e0cd41178071003602fc01b867102660c2460b86af0d2e095417582ed047a10244f48137075e127201bc02128d201c400d8001006d00fe010946900e2006c00081e3057a138c01b402d812e015a010c03f0002006c03880210382011427184e5008e00b426a8f251e46420c1c284ee808f01141768047087100b602281c1061255c41fd840302020a040ef803f005a065484c402d808a07041849033061a154c0c6402180e200040168021008a138c27280610612024c17582ed09360032049c061005a0004010804509aa13942718071087206c4091871880c300b40008021008a135427284e300e2078c056846d11fe10e40d8894704ee1c62010c02d073e01c400d800103c61e64a34802104ba021405680610d2e024c1af813b015204fc10a84e509aa3c7c4a381d303a1024e1588093010e0c5c09d803305ba2c945a083cd158d02b617582ed2b060032010c071004249e41764021a8d21e64016839f00e2006c00080ad04ce018434b802102760d7c158820f182e10ca030d46900c102b6a348799005a0e7c038801b0002163c01080618d5e4ca43388430804351a40108037804a0e6a010c6970c7651a41848c1703a2083c9d981d300420d7a016c39f00e2000402b81c1005a305c01b806105da02b2016c0010382015c33886af0d2e0e7c038825d015a0bac1769583005902b600081c100ae19c4357869728d21e6403884c1015a024c1af4097866a05c463f852280e30cc40f18271003601c4a348017077e0b440c0844d010a0ddc07981011dca1ddc372883c80e3006c00081e3038201140ee806389c60f6400b804d877e0b22020c22920610086158842513a1006e0008063009a077401084ab0036260a010c04d03ba00040e080630cfe4d7c026804103ba1aac010404180e201340ee800100c619fc0e080390de60102038c06326be098c33f886300e25d140f1804d03ba03640b380010252025c34e80ad0169025e031867f10c601340ee800103820f3c03180d92e8a4d7c0948071047e00e40f1804d03ba059c00080ad016a25b44af82b104ce501404b40b5857a099c479813a815b078c01982dd0332082a038c04d08ca018c9af9745007219fc0f181dd0462036400091cf013a032411e81c1113e02b40388099255602d429880cd055601063558040819b081c1d58163098a3c2cad38f0e816b08f40f184f304f21764151832b064221aa056c04d03ba018c9af800103821aac369404d80c6000405680450ce651a43578437009a0112056d7450822514204bd0550aea4182031c06308b9024e1588425055e0f4c12192ab0c71018e0008063012e07743cc80ad00c60774000809728d20e6c0b38092812f07743cc81670ce21abc34b80970b1e099c4b280b503a20a7413985790aea08748c640b583ba1e6404b858f00b6059c13386710d5e1a5c271807709ca51a428781e3074a1ddc19f8343046a101c05a82b905da0dcc10b808703b201cc3c886132d2e3bec2078e70816b059c2c7826704ee04ec0f681d8812f07740f18097074a1ddc0ad8271067e131c51f8c16812f077433886af0d2e01340e840638002)))) (q (q (ReplayFast.packedGroup 6 0x1fec3e587f70fb6259c01f82110c4e1bcc04e822f04ce1edc2658e2f068a07749c4401980260844117800500b608b4008811d0c0a189c0cd87f70fb60094b408967007d004e108822f000a016c11680110c4e02745464011845e001402d826704221724009822d0022066455d81d906ee2c8c00c8afd05ae00f400e81ef00ee0bec0008aec80330044009800503b20ddc591822f00b62aec108822d04ce16fc48c8701021a1f743658b5d104601dc00c83bc80230844117800500b6004c11686050116147c01c8c9b0022374c16c806507da0962008c22f000a016c00980391936084411685bf00223a9c1d886bd0d82246475d40118072022c108822f000a016c009822d0c0a5a0475d803b0082065c008838c808308bc002805b193617bc1f88211045a099c2e487f70ff61f6c46687cb238626f40678021054e0d143989694807700e400996811d760014117805b1936084411682670c0a173409483fb1ce6045420a90b1019e0bdc0008d848073022c108822f000a016c009822d0b9a103c49c87b70fee1fd43ed884f007200ec1f28915007e5a0402081291d26069c22d4041842208bc002805b045a00ec48a803f2d021edc0bf838f08b500fe05583770fba283c72c403b842208bc002805b045a00ea01cc40f042208bc002805b002608b417089390fea213cb3587b7049200e401dc09106ee064c1c78c56807324e43fa884f0fee1f6c170840f004637dc1bb8dbb13025d3c6e2823b1bd90096117800500b6326c0cc8211045a16fcb40891907c23a9a011c2d92ef5004e009806e804307744c540198d562a62009c013000f022c20e95c70ff61f2c00c80050f3e1ec41988006803308bc13386e50689004e20e822f000a016c13382110b920f9c037808b037206b427b8c85040a0bec0d781b9045e001402d821101160f9c3028001050609340538a79002500460848666801f0cbc88b4005845e08442df85c9000a0c2c00880210046000c007813f062e013c4d5818b022e4e441ae85410ad25c3c10b974509461d141c4804108b5003e00280110046000c2df85c908ba128c2b28011001e08bc108874501ca0062011c02100220014007822f04220c043c182110e8a03940e3402180220014007822f0b7e172434a8fbf094a4ba42b2804f0eee0822008c02100460094002800f045e004424e82ef22aa4ba497586ab0efd0046108802100460094002800f045e000c08b828922aa4ba49758010804b0ddc002830b001e08bc10881b701c626ac1048003064a11740ee84a701ea11fa011c021000a003c1178211004606dc071832913560822011c021001e08bc10881b50046085408b93430939008e1448329038d0086007802502020a241088025036a0084002830b001e08bc1338215027e0c5c027848f031651ec97486ab06621e0409e835d2866085c0118a770589009600785bf007226940c4849d05120094001403980420014185800f045e084448197a527224ba49fd80990c8e18ec3a995212aea4b2422e865b05620b2c160807101ce45d2010c005045e008401c890325d24bac00884888073003c2df89a503120a24002822f28f60096198803a80430014007822f02020a24027848f28f64ba4008c6ab0ef10016008822f04ce001403c4019860a3fda002c011045e084409f80050042117400c8211001e08bc13385bf0b921274196874d28161e0c25483be804300141178211042a4d0c008813f004a003a002c011004200e41178211027e085401f845d03ba001470e877906ca1e0a01fc011004200e4108822f027e08542e685bf095a077493a803b00ae01c41759012807708bc108896e807308bc1088215099a305c0f24021845e00841a9800e80430844117813f0022003c010802580321272010d48d0b923c4c1178211027e08540088d9d0032116c4c483c680330d94117826704ea4092008c00f042206d400880e506ee52342754011802211740ee8211036a003c0108019041200ec072948d2ac61ddc0444021aaea008200cc00f042206d400c802106ee4b24a4687948043084407240198422552c0724011801e08bc1a9400f8422005400781b506661172007c01508ba077400784cd08ba08bc108801503ba003c01084e300221dc41a18a248023005422e84e3045e08440ee800f004219c41338225042a11d42fd8a24801f000c11785851f7e1e02003c1ef01da02ac0038c911af60b7c0078d1b1d4e1074bac966b0fee14b43ed83770fba037c71e400f86d602aa003c36b0181001625493268007117400186f3000a001c299837f0006003c0088a1b02060792008d0970776421a001c5330006059c0028007008a078c03140038a6600440028007008a00640028007008a0094184853309ca00441918002804b001400380450a66139426a81e3002211b401283ab0646251c001c00300ea06bc0f240258a6600440028007008a00660f280ef064600fc0da40118a660014003804509ca138c012801100725d1433f81f7064e0a8c4a04011800a001c02284e509c600640018001008e18fc32680112ae20a7c030840100460ee42a38a43029e04dc2ba826680330014003804509ca138c04a801908b502560228439036202da048c11f09f5018604a83ae807f018401f822f00410186108803e801f00140038167001d004627180a4801f) (q (ReplayFast.packedGroup 6 0xd6410583c306e2171c0248389001e226c3a984df0da24b0c055805505ce0acc0c14013800a1dac3c084a706e9003e1f9927d052e0e82003c58f0536129c13240058002005c0038005001e0d540a48011039d003e0078001000e001400b836902ce02046cb92b9005608ac0a4400faf1a00040038005002e0da400780cf0022060436e806b068e0cdc14783d1020e0d2452687f70fb63cf4055401180020da40b39529074d003e0008007000a005c1b4835703021b74035840d0692044485581552175001e000836902ce0dfc16a86810a69001600b849d0002059c10a8369065a03e49a14001800a001c22e8001045e005c0b382110b9e17342df800f0022040c01b8421294e09ec1fb946529ba000c0ee95eb19c2063cb9282b6802308bc00280170422003c0b3813f00020b2a007c005000e0004117801702ce08441d1951711f600dc0a6832d09390006009800f25861bcc003822f000a005c0b38211002253141d1948511f60a840d580e100020cb41744011800a08bc00b801100320cc41df4019845e501400286f3294e004c00792c10022002418793cd07064282009c0050de6108496185cf0b9a0c741fb951729ba110ca38880e801f00143798421001e00bc971400f845e001400b8211000e00b40df81b30022003c2cc952900d90046003822f000a005c108807f089a0722003c22f000a00440c083f9298a001c0028167045e0044226818106ee021408080170826084409f83e3227d001e117801103020ddc042801b0e62001400b8211000e34f4680812b1a21001e008822f089a001400b818106ee021420985bf05921af400d873100fe001c20e95c707621fdc3ed882d0496004c72989871cfd004e117818100361cf4b4080011aa900461178005002e059c1088011042a04fca6283a3244e1272008c45d002600441178005002e0efc0ee801902a20e8c0fd4019800e0014372917f0de64b04a53830f279a45f2009c011000e08bc002801704221ee422e850f077e07740f78013204a5014372917e802708bc002801704221ee400387570aea1e8c3d280d5158900461178005002e0efc1178005002e00440e3822f000a005c013849c802300141d183a9002208440028167045e04fc00b82890202067417f4011842200140b3822f074604fca948ff7042200141178173002d003e3d48c40800f08440038ad5045e001400b807f001e2cccac283bf0b321fdc1988b5d10d207bc00f952915762da4074827a801f001c1178005002e23eca6294c70746545c59183df07ea2da455d8afd00121b0c19880d70e62223a003c22f000a005c2e5851f0022022c007800712ee044400987fb07261f6402f80bb077e166413d8d9b07220c0a003c22f000e06ea009c2cd05be001400794a71ac5003e0098011045e001400b81670422006409f800f003a04448ba401d802208bc6f8801d0375003e0088005045e00bc0078cbf1be20076746841500450066002822f0b92545c00c800f030232fc6f88da105f600f40008eda801f147c008808b000a08bc00b897702221fec3ec80bb001e315a00cd4850009004e16f872a802308440088c43045e001400b8cd500260fd41f98ce50986341a009c005298a08441178d47000a059c09f8d1708ba08bc00280cb002d004611782111a8e001400b81672a2e07cc22e80cb1a2d003e30282b9263a276a003c22f0b7e060416496810d7a0ec476d4005800a08440038073045e016c2df8013001e1ec41168c43002234ec4b3803d0fde3394436815d123100461088007001e1ec4039878f0875003e108800700e608bc133800f06620ab41de806c801f004c0078011014608440038d250f0e0014039837719f608bc02d8c3513da021c13386050b7e1724141801902ea1f74a5485fb05da0f04abe84f8803305a429d835a8023001c117800500b6084461a807306ee33ec1f481691a4a1e1c00982670022346c2f684b5007a1a6466b87e90fba25fc03640118422001c69286e5045e001402d8c350026147c0398267003217a4008806d0f9608ec470828d1a1100660098007045e001402d8211186a01ccb408cd700ca349437282670b9239bc3f488d9051a342417d800119910046003822f04ce084430285c90b6617a4281806d03d21d14b7f400f8026001c10880110632004c00887050e0e003c0028211000e01cc117805b04ce18143d88c43122a0f9469d968119ca019446d80b90b6617a43e987d500da21cc3ed802102ed004e003821112c60662008c00f000a0844003807306ee08bc02d860500221ec41708c431a0e0df428f8d3b2d021f3c672401186ee001c117800500b60844302851f186a33ec1f484511a365a0466b82d90f9d003e0028211000e01cc1bb822f00b6099c302822d07ce11743c387b10a1e066461a8cfb02d2003c14185ed096a5b440418875035e05d440b82570fba335a007c37719f60cc4b408345055a335c43a806d00ca21fa003c22f000a016c10880110026001c1f381b90385001e0098007001d004e037800f80260844117800500b608b4008811d0c0a189c0cd87fb0f96003c17e80a703b25a040f7400f84220044313822f000a016c11686f3013a003c1a69116801f004400c82110c4e08bc002805b045a1bcc04e800e803300640098211045e001402d822d0022047430286270336) (ReplayFast.packedGroup 5 0xe3400d40018002105a01ec79f003500ee4b3801a807304b400d4037ad2e006a01ad5b1003500c634c801a805f0b6c00d402d80ce006a015c0bd0035009e0e2801a804b0b6400d401982da0062011c41b1d75008600081a50782068c02585d70136014c13e97930466057c1d5826d0209007e045801a803b0b8400dc003002e076200cc64b0019004e0928164802300041064009838a2442003c1ad076100160df83ac800700040b38369000a000c1d183a906aa0054003801102de0bcc189842305aa0dacb5180ef048a20dc0a0940106f601f400c8127003a002403480aa80130004002800306aa00440b3800706d2005416a8395001216645594011800209b4000816706d200141d48101000e0e8c09f80110005001e000816706d200141d480070202000c1aa80150026006c1ab94a7010201ac00ec6dd215a014485b401b800e004c00cc00102ce00141d4836900060d5400a810106ae529c36e81d7012d004e000816706d200141d480070202000c1aa80150746004c0b782f30626108c1b580ef2bb6016400c893501a21b0404b94890dba5d1c1fa83dc803300040b3800500060da41d4800702020d5400a86f31fe23f7c17e81bf0699004e000800702ce00140018355002a0ea41b480130062023c0a2808d05be022c05081bf0731004e000809d000a000c379816706d20ea400383550746004c05880191fb60d341a780671f610066379810105fa26b487d401380020014001816706d20ea4003810100230d541448014800f0004002800306b2001c9dd839d0ee6128c18f4007800214f41ac8227000a0ea4001836902ce009c5d782230ee61102002c00104da000400c878300260d54003800506d2059c00d8027002204044ab84fd28b20c4c1f9874b052a011428787d1015628a41f7801d01864ae40c381b3028a027437982b91fb60d3449181bc803712740034019800e1274000801306aa001c01383890032129c12d40198002004c0138313003215bc1aa8011000e059c1b491550d56001442d895709d2010c0498035041e006a00ec6dd00d60f6c1a3401b8002001c189801306aa0da400d805d257201ac7de81511f65006e7e68fd1050a3f1c19e807a8033004c0088027000e0c4c002818102e6031200bc00106ad004e126800f80020f5a003c00102ce02ca002c00102ce00143b587810efa080c003801501520d54078828b062a1c943a94007800200143b5878104061df42b7833b06d2059c216800701e21abc34b86910d2a0db419a82730202217441e878f0f4618dc21582f4800f0004002876b0f02001c09c82030efa55b420f836906aa009c35581e70026))) (q (ReplayFast.packedGroup 4 0x270c006801b008e0fc44338ebb1ce21b94000400d8a7a02ac2f684b5013e000c37d86c1004639c400087e902f6120406782990eb9000600188d910e60002002c003000e0e7c04880ab0062001422d400787b2000c0398617003e027c0558007056a00f40488051001a00943838dd3014e006443d87ff007d00360018ebb00e6007c00e800d1ba6010cb008034803b000c0398617003e04c401b8e728013002c001801d013e0024039840f009500260018267013e0074009800b073e02441ec80ab00420024043801f00e60e7c8b293eb0122013c084802d0bda00ec1c587ef0fda21b43f3804508b2056406780d304460132010c00304ce007405583890026002c01d80090fb6021c02e885122ca014c027401580060f6413340138006004c5124007800e00f401140138006099c1b7827103c600cc1ff8091015600b404f801300e6002c01481090081004e0018267067e04942e080128017000c133827103c607c42e08049002a002c092801380260084449405387ca102a015c02d007649c4015400b87fe005c00540519c2a1ea4709404f8f6203da018c0d302c20a4a00dc0312922011a002c0050035012eb37801a800f001c00d40098012006a019c0330035012628d801a808f0b9400d40458aaa006a021d5ab003501061c9801a807f) (q (ReplayFast.packedGroup 2 0x14ec30784b5000a001c0c280090f0e1d74423944b11ba21d4362803900a21ea46e886e50c962982004cebb00461e14a2540078c1e14ec3f487f304021c543c38eba800b094c001800f01560e240f8809108b6009c017802a8003005c00182670016004c004809f000e0e7c04880150156091c25a80050a7a) (ReplayFast.packedGroup 0 0x8800f0712000c000825303e2171c2ee8227015602440268169005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36481 : (runProg 6 (evenMask 217) (s36481,get4 s36481 0) p36481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h4 h39 h44 h56 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36481 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R Z6769 u4 4) u68 68),(R u1 Z12 1)⟩,⟨Z942,Z4452,(R Z7464 u80 80),Z942⟩,⟨(R u93 Z1534 93),Z5006,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z5516,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3718,(R (R Z6848 u4 4) u68 68),(R Z297 u72 72)⟩,⟨Z1154,(R Z4731 u127 127),Z1154,Z1154⟩,⟨Z1800,Z5125,Z1800,Z1800⟩,⟨Z2575,Z5678,Z2575,Z2575⟩⟩,⟨⟨Z508,(R Z3996 u72 72),Z7057,Z508⟩,⟨Z1309,(R Z4814 u72 72),Z1309,Z1309⟩,⟨(R u39 Z1996 39),Z5241,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2846 56),(R (R Z5968 u4 4) u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z696,Z4182,(R Z7305 u80 80),Z696⟩,⟨Z1413,Z4919,Z1413,Z1413⟩,⟨Z2229,(R Z5368 u84 84),Z2229,Z2229⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6386,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R (R (R Z6789 u4 4) u68 68) u80 80),(R u65 Z34 65)⟩,⟨Z994,Z4526,Z7526,Z994⟩,⟨(R u93 Z1581 93),Z5040,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5567,Z2435,Z2435⟩⟩,⟨⟨(R Z352 u103 103),Z3794,(R (R Z6876 u4 4) u68 68),(R Z352 u103 103)⟩,⟨Z1181,(R (R Z4750 u72 72) u127 127),Z1181,Z1181⟩,⟨(R u44 Z1835 44),Z5151,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2616 113),Z5719,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,(R Z4042 u72 72),Z7099,Z543⟩,⟨Z1344,(R Z4836 u72 72),Z1344,Z1344⟩,⟨(R u56 Z2042 56),Z5263,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2901 49),(R (R Z6000 u4 4) u68 68),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z771 u80 80),Z4227,Z7364,(R Z771 u80 80)⟩,⟨Z1445,(R Z4939 u84 84),Z1445,Z1445⟩,⟨(R u44 Z2253 44),(R (R Z5407 u84 84) u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3209,Z6552,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3586,(R (R Z6808 u4 4) u68 68),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4584,Z7647,(R u93 Z1077 93)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5071,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),Z5602,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3856,(R Z6932 u80 80),(R u1 Z421 1)⟩,⟨(R u56 Z1205 56),(R Z4770 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1931,Z5185,Z1931,Z1931⟩,⟨(R u56 Z2748 56),(R Z5760 u127 127),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z562,Z4078,(R Z7188 u80 80),Z562⟩,⟨Z1370,(R (R Z4858 u72 72) u127 127),Z1370,Z1370⟩,⟨(R u109 Z2116 109),Z5296,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),Z6064,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z789,(R Z4278 u84 84),(R Z7417 u80 80),Z789⟩,⟨(R u93 Z1484 93),Z4960,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5449,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R (R Z6725 u4 4) u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z251,Z3645,(R (R Z6827 u4 4) u68 68),Z251⟩,⟨Z1125,Z4668,Z7794,Z1125⟩,⟨Z1736,Z5095,Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R Z5637 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z489,Z3884,Z6976,Z489⟩,⟨(R u56 Z1221 56),(R (R Z4789 u72 72) u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1961,Z5217,Z1961,Z1961⟩,⟨(R Z2786 u120 120),(R Z5816 u127 127),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4124,Z7223,(R (R Z614 u80 80) u108 108)⟩,⟨Z1394,(R Z4892 u72 72),Z1394,Z1394⟩,⟨Z2180,(R Z5335 u84 84),Z2180,Z2180⟩,⟨Z3025,Z6212,Z3025,Z3025⟩⟩,⟨⟨Z894,Z4370,(R Z7439 u80 80),Z894⟩,⟨(R u29 Z1501 29),Z4984,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5475,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,(R (R Z6750 u4 4) u68 68),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R (R Z6774 u4 4) u68 68),(R u65 Z21 65)⟩,⟨Z962,Z4475,(R Z7479 u80 80),Z962⟩,⟨Z1553,Z5014,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5527,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z308,Z3730,(R (R Z6853 u4 4) u68 68),Z308⟩,⟨Z1161,(R (R Z4735 u72 72) u84 84),Z1161,Z1161⟩,⟨(R Z1813 u103 103),Z5129,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z5692 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z512,(R Z4008 u72 72),Z7066,Z512⟩,⟨Z1322,(R Z4819 u72 72),Z1322,Z1322⟩,⟨(R u39 Z2001 39),Z5247,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2850 56),(R (R Z5976 u4 4) u68 68),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4188 u127 127),Z7314,(R Z719 u80 80)⟩,⟨Z1418,Z4924,Z1418,Z1418⟩,⟨(R Z2236 u108 108),(R Z5376 u84 84),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6436,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,(R (R Z6794 u4 4) u68 68),(R u1 Z43 1)⟩,⟨Z1002,Z4534,Z7557,Z1002⟩,⟨(R u93 Z1593 93),Z5049,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5576 u127 127),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z361,Z3826,(R Z6886 u80 80),Z361⟩,⟨Z1193,(R Z4755 u72 72),Z1193,Z1193⟩,⟨Z1856,Z5158,Z1856,Z1856⟩,⟨(R Z2652 u60 60),Z5732,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z547,(R (R Z4046 u72 72) u127 127),Z7114,Z547⟩,⟨Z1349,(R Z4840 u72 72),Z1349,Z1349⟩,⟨(R u56 Z2047 56),Z5270,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),(R (R Z6012 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,Z4234,Z7386,Z776⟩,⟨(R u124 Z1452 124),(R Z4943 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5420,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6676,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R Z6813 u4 4) u68 68),(R u65 Z126 65)⟩,⟨Z1095,Z4595,Z7663,Z1095⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5075 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z5610,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R Z6938 u80 80),(R u65 Z446 65)⟩,⟨Z1209,(R Z4774 u72 72),Z1209,Z1209⟩,⟨Z1943,(R Z5197 u84 84),Z1943,Z1943⟩,⟨Z2768,Z5777,Z2768,Z2768⟩⟩,⟨⟨Z566,Z4086,(R Z7192 u80 80),Z566⟩,⟨Z1381,(R Z4863 u72 72),Z1381,Z1381⟩,⟨Z2136,Z5305,Z2136,Z2136⟩,⟨(R u124 Z2986 124),(R Z6110 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z793,(R Z4308 u84 84),(R Z7424 u80 80),Z793⟩,⟨(R u93 Z1488 93),Z4968,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5455,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R (R (R Z6733 u4 4) u68 68) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z263,Z3672,(R (R Z6833 u4 4) u68 68),Z263⟩,⟨Z1133,Z4687,Z7833,Z1133⟩,⟨Z1753,(R Z5101 u127 127),Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z5646 u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z496,Z3889,Z6982,Z496⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4794 u72 72) u84 84),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1969,Z5224,Z1969,Z1969⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z5846 u127 127),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4138,Z7243,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,(R (R Z4903 u72 72) u127 127),Z1401,Z1401⟩,⟨(R Z2185 u108 108),(R Z5342 u84 84),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3034 124),(R Z6296 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z907,Z4414,(R Z7445 u80 80),Z907⟩,⟨(R u29 Z1506 29),(R Z4990 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z5489,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R (R Z6755 u4 4) u68 68),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R (R (R Z6780 u4 4) u68 68) u80 80),(R u65 Z25 65)⟩,⟨(R Z983 u84 84),Z4492,Z7507,(R Z983 u84 84)⟩,⟨(R u29 Z1557 29),(R Z5020 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z5537,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z321,Z3739,(R (R Z6859 u4 4) u68 68),Z321⟩,⟨Z1171,(R Z4739 u72 72),Z1171,Z1171⟩,⟨Z1818,Z5139,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z5701 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z519,(R Z4022 u72 72),(R Z7071 u80 80),Z519⟩,⟨Z1329,(R (R Z4825 u72 72) u127 127),Z1329,Z1329⟩,⟨(R u39 Z2032 39),Z5252,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z5984 u4 4) u68 68),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z724,Z4210,Z7335,Z724⟩,⟨Z1425,Z4928,Z1425,Z1425⟩,⟨(R Z2240 u108 108),(R Z5385 u84 84),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3169 64),Z6496,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R (R Z6798 u4 4) u68 68),(R u65 Z67 65)⟩,⟨(R Z1014 u4 4),Z4548,Z7583,(R Z1014 u4 4)⟩,⟨(R u64 Z1624 64),Z5058,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z5587,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z369,Z3843,Z6904,Z369⟩,⟨Z1197,(R Z4759 u72 72),Z1197,Z1197⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5164 u127 127),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2681,Z5738,Z2681,Z2681⟩⟩,⟨⟨Z554,Z4051,Z7133,Z554⟩,⟨Z1355,(R Z4847 u72 72),Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5276 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2946,(R (R Z6020 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z781,(R Z4251 u127 127),(R Z7400 u80 80),Z781⟩,⟨(R u29 Z1468 29),(R Z4950 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z5432,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (R Z6713 u4 4) u68 68),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R (R Z6818 u4 4) u68 68),(R u65 Z130 65)⟩,⟨Z1114,Z4616,Z7703,Z1114⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5081 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z5618,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z471,Z3876,(R Z6943 u80 80),Z471⟩,⟨Z1213,(R Z4779 u72 72),Z1213,Z1213⟩,⟨Z1948,(R Z5203 u84 84),Z1948,Z1948⟩,⟨Z2778,(R Z5788 u127 127),Z2778,Z2778⟩⟩,⟨⟨(R u44 Z575 44),Z4099,(R Z7198 u80 80),(R u44 Z575 44)⟩,⟨Z1385,(R Z4871 u72 72),Z1385,Z1385⟩,⟨(R u44 Z2151 44),(R Z5316 u84 84),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2991,Z6155,Z2991,Z2991⟩⟩,⟨⟨Z797,Z4318,(R Z7429 u80 80),Z797⟩,⟨(R u93 Z1492 93),Z4973,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z5462,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,(R (R Z6737 u4 4) u68 68),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z283,Z3679,(R (R Z6837 u4 4) u68 68),Z283⟩,⟨Z1140,(R Z4692 u127 127),Z1140,Z1140⟩,⟨Z1760,Z5110,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z5661,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z500,(R Z3980 u72 72),Z7011,Z500⟩,⟨(R u29 Z1255 29),(R Z4802 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5229,Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5862 u127 127),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4148,Z7281,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1405,Z4907,Z1405,Z1405⟩,⟨(R u44 Z2191 44),(R Z5352 u84 84),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3080 124),(R Z6308 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z929,Z4422,(R Z7450 u80 80),Z929⟩,⟨(R u29 Z1510 29),Z4995,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z5498 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R Z6760 u4 4) u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3530,(R (R (R Z6784 u4 4) u68 68) u80 80),(R u65 Z29 65)⟩,⟨Z988,Z4515,Z7518,Z988⟩,⟨(R u29 Z1567 29),Z5027,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z5549,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3765,(R (R Z6871 u4 4) u68 68),(R (R Z348 u72 72) u103 103)⟩,⟨Z1177,(R Z4744 u72 72),Z1177,Z1177⟩,⟨(R u44 Z1826 44),Z5146,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),Z5712,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,(R Z4028 u72 72),(R Z7080 u80 80),Z536⟩,⟨Z1335,(R Z4829 u72 72),Z1335,Z1335⟩,⟨(R u39 Z2037 39),Z5258,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z5992 u4 4) u68 68),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z747,Z4216,Z7344,Z747⟩,⟨(R Z1439 u60 60),Z4935,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u44 Z2246 44),(R Z5401 u84 84),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3205 u128 128),Z6520,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,(R (R Z6803 u4 4) u68 68),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z4555,Z7633,(R u29 Z1056 29)⟩,⟨Z1637,Z5064,Z1637,Z1637⟩,⟨(R u49 Z2505 49),(R Z5597 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z377,Z3852,Z6913,Z377⟩,⟨Z1201,(R Z4766 u72 72),Z1201,Z1201⟩,⟨(R u109 Z1906 109),(R Z5177 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z5746 u127 127),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z558,Z4062,Z7158,Z558⟩,⟨Z1359,(R Z4852 u72 72),Z1359,Z1359⟩,⟨(R (R Z2082 u72 72) u120 120),Z5283,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2970 u60 60),(R Z6042 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z785,(R Z4262 u84 84),(R Z7408 u80 80),Z785⟩,⟨(R u29 Z1474 29),Z4955,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z5441,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 Z3280 64),(R (R Z6718 u4 4) u68 68),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3637,(R (R Z6823 u4 4) u68 68),(R u65 Z232 65)⟩,⟨Z1119,Z4651,Z7739,Z1119⟩,⟨Z1712,Z5090,Z1712,Z1712⟩,⟨Z2522,(R Z5624 u127 127),Z2522,Z2522⟩⟩,⟨⟨Z483,Z3880,Z6955,Z483⟩,⟨(R u56 Z1217 56),(R (R Z4785 u72 72) u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1954,Z5212,Z1954,Z1954⟩,⟨(R Z2782 u120 120),Z5805,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4119 u127 127),Z7211,(R Z586 u4 4)⟩,⟨Z1390,(R Z4884 u72 72),Z1390,Z1390⟩,⟨Z2170,(R Z5325 u84 84),Z2170,Z2170⟩,⟨(R Z3020 u60 60),Z6187,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4364,(R Z7434 u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z4979,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z5468,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,(R (R Z6743 u4 4) u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z293,Z3686,(R (R Z6843 u4 4) u68 68),Z293⟩,⟨Z1145,(R Z4706 u127 127),Z1145,Z1145⟩,⟨Z1765,Z5117,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z5667,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,(R (R Z3986 u72 72) u84 84),Z7039,Z504⟩,⟨(R u93 Z1292 93),(R Z4808 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z5235,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2841 56),(R (R Z5958 u4 4) u68 68),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z692,Z4163,(R Z7298 u80 80),Z692⟩,⟨Z1409,Z4912,Z1409,Z1409⟩,⟨(R u44 Z2199 44),(R Z5363 u84 84),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6332 u80 80),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4434,(R Z7457 u80 80),(R Z933 u84 84)⟩,⟨(R u93 Z1530 93),(R Z5001 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z5509,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R (R Z6765 u4 4) u68 68),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R (R Z6770 u4 4) u68 68),(R u1 Z18 1)⟩,⟨Z943,(R Z4466 u127 127),(R Z7465 u80 80),Z943⟩,⟨(R u93 Z1535 93),Z5007,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z5519,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z298,Z3719,(R (R Z6850 u4 4) u68 68),Z298⟩,⟨Z1155,(R Z4732 u127 127),Z1155,Z1155⟩,⟨Z1801,(R Z5126 u127 127),Z1801,Z1801⟩,⟨(R u49 Z2576 49),(R Z5679 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z509,(R Z3998 u72 72),Z7059,Z509⟩,⟨Z1310,(R Z4815 u72 72),Z1310,Z1310⟩,⟨(R u39 Z1998 39),Z5242,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2847 56),(R (R (R Z5970 u4 4) u68 68) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z714,Z4183,Z7307,Z714⟩,⟨Z1414,(R Z4920 u127 127),Z1414,Z1414⟩,⟨Z2230,(R Z5371 u84 84),Z2230,Z2230⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6388,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3539,(R (R (R Z6790 u4 4) u68 68) u80 80),Z35⟩,⟨Z996,Z4527,Z7533,Z996⟩,⟨(R u93 Z1582 93),(R Z5041 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5570,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z355,Z3797,(R (R Z6878 u4 4) u68 68),Z355⟩,⟨Z1182,(R Z4751 u72 72),Z1182,Z1182⟩,⟨Z1845,Z5152,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z5720,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z544,(R Z4043 u72 72),Z7103,Z544⟩,⟨Z1345,(R (R Z4837 u72 72) u127 127),Z1345,Z1345⟩,⟨(R u56 Z2044 56),Z5266,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2921 113),(R (R Z6006 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4230,Z7367,(R Z772 u80 80)⟩,⟨(R u124 Z1446 124),(R Z4940 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2255 44),(R Z5410 u84 84),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u64 Z3216 64),Z6556,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R (R Z6809 u4 4) u68 68),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R Z4587 u127 127),Z7658,(R u93 Z1082 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5072 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),Z5603,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3857,(R Z6933 u80 80),(R u65 Z434 65)⟩,⟨Z1206,(R Z4771 u72 72),Z1206,Z1206⟩,⟨Z1936,(R Z5186 u127 127),Z1936,Z1936⟩,⟨(R u56 Z2749 56),Z5769,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z563,Z4079,(R Z7189 u80 80),Z563⟩,⟨Z1375,(R Z4859 u72 72),Z1375,Z1375⟩,⟨(R u109 Z2121 109),(R Z5297 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2983 124),Z6071,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z790,(R Z4286 u84 84),(R Z7418 u80 80),Z790⟩,⟨(R u93 Z1485 93),Z4961,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5452,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3324,(R (R Z6726 u4 4) u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z259,Z3647,(R (R Z6829 u4 4) u68 68),Z259⟩,⟨Z1127,(R Z4671 u127 127),Z7803,Z1127⟩,⟨Z1737,Z5096,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z5641,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z491,Z3885,Z6977,Z491⟩,⟨Z1229,(R (R Z4790 u72 72) u84 84),Z1229,Z1229⟩,⟨Z1962,Z5220,Z1962,Z1962⟩,⟨Z2787,Z5841,Z2787,Z2787⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4126 u84 84),Z7225,(R (R Z615 u68 68) u108 108)⟩,⟨Z1395,(R (R Z4893 u72 72) u127 127),Z1395,Z1395⟩,⟨Z2182,(R (R Z5339 u84 84) u127 127),Z2182,Z2182⟩,⟨(R u124 Z3028 124),Z6220,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z895,Z4378,(R Z7440 u80 80),Z895⟩,⟨(R u29 Z1502 29),Z4985,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z5476,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3432,(R (R Z6751 u4 4) u68 68),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R (R Z6775 u4 4) u68 68),(R u65 Z22 65)⟩,⟨Z979,Z4479,(R Z7480 u80 80),Z979⟩,⟨(R u29 Z1554 29),Z5015,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5530,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3733,(R (R Z6854 u4 4) u68 68),(R u39 Z309 39)⟩,⟨Z1167,(R Z4736 u72 72),Z1167,Z1167⟩,⟨(R Z1814 u103 103),Z5132,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z5696,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z513,(R Z4011 u72 72),(R Z7068 u80 80),Z513⟩,⟨Z1323,(R Z4820 u72 72),Z1323,Z1323⟩,⟨(R u39 Z2002 39),Z5248,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (R Z5978 u4 4) u68 68),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4190 u84 84),Z7318,(R Z720 u80 80)⟩,⟨Z1419,Z4925,Z1419,Z1419⟩,⟨(R Z2237 u108 108),(R Z5377 u84 84),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6456,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R (R Z6795 u4 4) u68 68),(R u1 Z44 1)⟩,⟨Z1004,Z4536,Z7567,Z1004⟩,⟨(R Z1604 u127 127),(R Z5050 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5579,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z363,Z3829,Z6901,Z363⟩,⟨Z1194,(R Z4756 u72 72),Z1194,Z1194⟩,⟨(R Z1865 u108 108),Z5159,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2662 124),Z5733,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z548,(R (R Z4047 u72 72) u127 127),Z7116,Z548⟩,⟨Z1350,(R Z4842 u72 72),Z1350,Z1350⟩,⟨(R u56 Z2049 56),Z5271,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2934 113),(R (R Z6014 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z778,Z4246,Z7395,Z778⟩,⟨(R u124 Z1455 124),(R Z4945 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5421,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u64 Z3267 64),Z6680,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R Z6814 u4 4) u68 68),(R u65 Z127 65)⟩,⟨Z1102,Z4599,Z7673,Z1102⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5077 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z5611,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R Z6940 u80 80),(R u65 Z447 65)⟩,⟨(R u56 Z1210 56),(R Z4775 u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1945,(R Z5198 u84 84),Z1945,Z1945⟩,⟨Z2769,(R Z5778 u127 127),Z2769,Z2769⟩⟩,⟨⟨(R u44 Z569 44),Z4087,(R Z7194 u80 80),(R u44 Z569 44)⟩,⟨Z1382,(R Z4866 u72 72),Z1382,Z1382⟩,⟨(R u44 Z2138 44),(R Z5306 u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2987 124),Z6126,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z794,(R (R Z4310 u84 84) u127 127),(R Z7425 u80 80),Z794⟩,⟨(R u93 Z1489 93),Z4969,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5457,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,(R (R Z6734 u4 4) u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z267,Z3674,(R (R Z6834 u4 4) u68 68),Z267⟩,⟨Z1134,Z4688,Z7843,Z1134⟩,⟨Z1755,Z5102,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z5652 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z497,(R Z3974 u72 72),Z6984,Z497⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4797 u72 72) u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1970,Z5225,Z1970,Z1970⟩,⟨(R u39 Z2807 39),(R Z5852 u127 127),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4143,Z7244,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,Z4904,Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R Z5345 u84 84),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3035 124),(R Z6301 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z908,Z4416,(R Z7447 u80 80),Z908⟩,⟨(R u29 Z1507 29),Z4991,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z5492,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3452,(R (R Z6756 u4 4) u68 68),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R (R (R Z6781 u4 4) u68 68) u80 80),(R u65 Z26 65)⟩,⟨(R Z984 u84 84),Z4506,Z7508,(R Z984 u84 84)⟩,⟨(R u29 Z1564 29),Z5022,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z5540,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z340,Z3741,(R (R Z6861 u4 4) u68 68),Z340⟩,⟨Z1172,(R Z4740 u72 72),Z1172,Z1172⟩,⟨(R u44 Z1820 44),Z5141,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2603 113),(R Z5707 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,(R Z4023 u72 72),(R Z7074 u80 80),Z522⟩,⟨Z1330,(R Z4826 u72 72),Z1330,Z1330⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5253,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z5986 u4 4) u68 68),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z729,Z4211,Z7338,Z729⟩,⟨Z1427,Z4930,Z1427,Z1427⟩,⟨Z2241,(R Z5388 u84 84),Z2241,Z2241⟩,⟨Z3183,Z6500,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R Z6800 u4 4) u68 68),(R u65 Z68 65)⟩,⟨(R Z1015 u4 4),(R Z4550 u127 127),Z7584,(R Z1015 u4 4)⟩,⟨(R u64 Z1625 64),Z5059,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z5588,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z373,Z3847,Z6905,Z373⟩,⟨Z1198,(R Z4761 u72 72),Z1198,Z1198⟩,⟨(R (R Z1870 u68 68) u108 108),Z5172,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),Z5741,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z4054,Z7141,Z555⟩,⟨Z1356,(R (R Z4848 u72 72) u127 127),Z1356,Z1356⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5278,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2965,(R (R Z6022 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z782,(R Z4252 u127 127),(R Z7405 u80 80),Z782⟩,⟨(R u29 Z1469 29),(R (R Z4951 u84 84) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z5434,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3274 64),(R (R Z6715 u4 4) u68 68),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3620,(R (R Z6819 u4 4) u68 68),(R u65 Z221 65)⟩,⟨Z1116,(R Z4618 u127 127),Z7707,Z1116⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5083 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z5619,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z472,Z3877,Z6947,Z472⟩,⟨(R u56 Z1214 56),(R Z4782 u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1950,(R Z5206 u84 84),Z1950,Z1950⟩,⟨Z2779,Z5797,Z2779,Z2779⟩⟩,⟨⟨(R u44 Z578 44),Z4114,(R Z7199 u80 80),(R u44 Z578 44)⟩,⟨Z1386,(R Z4874 u72 72),Z1386,Z1386⟩,⟨(R u44 Z2152 44),(R Z5318 u84 84),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z6172,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4326,(R Z7430 u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z4974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z5463 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R (R Z6739 u4 4) u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z290,Z3680,(R (R Z6839 u4 4) u68 68),Z290⟩,⟨Z1142,Z4702,Z1142,Z1142⟩,⟨Z1761,Z5113,Z1761,Z1761⟩,⟨(R u113 Z2552 113),(R Z5662 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z501,(R Z3982 u72 72),Z7022,Z501⟩,⟨(R u93 Z1281 93),(R Z4803 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5230,Z1974,Z1974⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z5868 u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4151,Z7283,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1406,Z4908,Z1406,Z1406⟩,⟨(R u44 Z2192 44),(R Z5357 u84 84),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3082 124),(R Z6309 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4426,(R Z7453 u80 80),(R Z930 u84 84)⟩,⟨(R u93 Z1527 93),Z4996,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z5501,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R Z6761 u4 4) u68 68),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3531,(R (R (R Z6785 u4 4) u68 68) u80 80),(R u65 Z30 65)⟩,⟨Z990,Z4516,Z7519,Z990⟩,⟨(R u29 Z1568 29),(R Z5028 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z5550 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3767,(R (R Z6872 u4 4) u68 68),(R (R Z349 u72 72) u103 103)⟩,⟨Z1178,(R Z4745 u72 72),Z1178,Z1178⟩,⟨(R u44 Z1829 44),(R Z5147 u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),Z5715,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z539,(R Z4030 u72 72),Z7083,Z539⟩,⟨Z1336,(R Z4831 u72 72),Z1336,Z1336⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5259,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2859 56),(R (R Z5994 u4 4) u68 68),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z748,Z4218,Z7351,Z748⟩,⟨Z1440,(R Z4936 u127 127),Z1440,Z1440⟩,⟨(R u44 Z2247 44),(R (R Z5402 u84 84) u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3206 u128 128),Z6537,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R (R Z6804 u4 4) u68 68),Z88⟩,⟨(R u29 Z1057 29),Z4563,Z7637,(R u29 Z1057 29)⟩,⟨Z1643,Z5066,Z1643,Z1643⟩,⟨(R u113 Z2506 113),Z5598,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3853,Z6921,(R Z378 u4 4)⟩,⟨Z1202,(R (R Z4767 u72 72) u127 127),Z1202,Z1202⟩,⟨(R Z1920 u103 103),Z5178,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,(R Z5752 u127 127),Z2731,Z2731⟩⟩,⟨⟨Z559,Z4066,Z7163,Z559⟩,⟨Z1360,(R Z4853 u72 72),Z1360,Z1360⟩,⟨(R u45 Z2084 45),(R Z5284 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2972 u60 60),(R Z6044 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z786,(R Z4266 u84 84),(R Z7411 u80 80),Z786⟩,⟨(R u29 Z1476 29),Z4956,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2310 45),(R Z5442 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z6719 u4 4) u68 68),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3639,(R (R Z6824 u4 4) u68 68),(R u65 Z233 65)⟩,⟨Z1121,Z4656,Z7759,Z1121⟩,⟨Z1723,Z5091,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z5632,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z485,Z3881,Z6957,Z485⟩,⟨Z1218,(R (R Z4786 u72 72) u84 84),Z1218,Z1218⟩,⟨Z1956,Z5213,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R Z5806 u127 127),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,(R Z4120 u127 127),Z7213,Z594⟩,⟨Z1391,(R Z4887 u72 72),Z1391,Z1391⟩,⟨Z2171,(R (R Z5326 u84 84) u127 127),Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z6190,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4366 u127 127),(R Z7435 u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z4980,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z5471,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3397,(R (R Z6744 u4 4) u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3688,(R (R Z6844 u4 4) u68 68),(R Z294 u72 72)⟩,⟨Z1146,(R Z4707 u127 127),Z1146,Z1146⟩,⟨(R u39 Z1770 39),Z5118,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z5670,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z505,(R (R Z3988 u72 72) u84 84),Z7049,Z505⟩,⟨(R u93 Z1293 93),(R Z4811 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),Z5236,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z5962 u4 4) u68 68),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z693,Z4166,(R Z7301 u80 80),Z693⟩,⟨Z1410,Z4914,Z1410,Z1410⟩,⟨Z2205,(R Z5364 u84 84),Z2205,Z2205⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6334 u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z934,Z4442,(R Z7459 u80 80),Z934⟩,⟨(R u93 Z1531 93),Z5002,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z5510,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3464,(R (R Z6766 u4 4) u68 68),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z6771 u4 4) u68 68),(R u65 Z19 65)⟩,⟨Z959,(R Z4467 u127 127),(R Z7474 u80 80),Z959⟩,⟨(R u93 Z1536 93),Z5010,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,(R Z5520 u127 127),Z2382,Z2382⟩⟩,⟨⟨(R Z299 u72 72),Z3726,(R (R Z6851 u4 4) u68 68),(R Z299 u72 72)⟩,⟨Z1158,(R Z4733 u72 72),Z1158,Z1158⟩,⟨Z1811,Z5127,Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z5688,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z510,(R Z4006 u72 72),Z7060,Z510⟩,⟨Z1315,(R Z4816 u72 72),Z1315,Z1315⟩,⟨(R u39 Z1999 39),Z5245,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R (R Z5972 u4 4) u68 68) u80 80),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z715,(R Z4186 u127 127),Z7308,Z715⟩,⟨Z1415,(R Z4921 u84 84),Z1415,Z1415⟩,⟨Z2232,(R (R Z5372 u84 84) u127 127),Z2232,Z2232⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6432,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R (R (R Z6791 u4 4) u68 68) u80 80),(R u1 Z41 1)⟩,⟨Z998,Z4530,Z7535,Z998⟩,⟨(R u93 Z1590 93),Z5045,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 Z2453 44),(R Z5571 u127 127),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z356,Z3799,(R (R Z6879 u4 4) u68 68),Z356⟩,⟨Z1184,(R (R Z4752 u72 72) u84 84),Z1184,Z1184⟩,⟨Z1847,Z5155,Z1847,Z1847⟩,⟨Z2628,Z5723,Z2628,Z2628⟩⟩,⟨⟨Z545,(R Z4044 u72 72),Z7110,Z545⟩,⟨Z1347,(R Z4838 u72 72),Z1347,Z1347⟩,⟨Z2045,(R Z5267 u127 127),Z2045,Z2045⟩,⟨(R u113 Z2927 113),(R (R Z6008 u4 4) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4231,Z7373,(R Z773 u80 80)⟩,⟨(R u124 Z1449 124),(R Z4941 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2257 44),(R (R Z5411 u84 84) u127 127),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u64 Z3218 64),Z6588,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R (R Z6810 u4 4) u68 68),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R Z4588 u127 127),Z7661,(R u93 Z1083 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5073 u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),Z5606,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R Z6934 u80 80),(R u65 Z440 65)⟩,⟨Z1207,(R Z4772 u72 72),Z1207,Z1207⟩,⟨Z1937,(R Z5192 u127 127),Z1937,Z1937⟩,⟨(R u56 Z2750 56),Z5772,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z564,Z4082,(R Z7190 u80 80),Z564⟩,⟨Z1376,(R Z4861 u72 72),Z1376,Z1376⟩,⟨(R u109 Z2122 109),Z5301,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2984 124),Z6088,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z791,(R Z4292 u84 84),(R Z7419 u80 80),Z791⟩,⟨(R u93 Z1486 93),Z4964,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R Z5453 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,(R (R Z6727 u4 4) u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z261,Z3649,(R (R Z6830 u4 4) u68 68),Z261⟩,⟨Z1131,(R Z4672 u127 127),Z7804,Z1131⟩,⟨Z1749,Z5097,Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z5642 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z492,Z3886,Z6978,Z492⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4792 u72 72) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1963,(R Z5221 u127 127),Z1963,Z1963⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z5842 u127 127),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4130,Z7227,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1396,(R Z4896 u72 72),Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R Z5340 u84 84),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3029 124),Z6228,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z905,Z4388,(R Z7442 u80 80),Z905⟩,⟨(R u29 Z1503 29),Z4986,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z5479,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3433,(R (R Z6752 u4 4) u68 68),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R (R Z6777 u4 4) u68 68),(R u65 Z23 65)⟩,⟨Z980,Z4487,Z7501,Z980⟩,⟨(R u29 Z1555 29),Z5016,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z5531 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3735,(R (R Z6857 u4 4) u68 68),(R u39 Z310 39)⟩,⟨Z1169,(R Z4737 u72 72),Z1169,Z1169⟩,⟨Z1815,Z5133,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R Z5697 u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z517,(R Z4012 u72 72),(R Z7069 u80 80),Z517⟩,⟨Z1327,(R Z4821 u72 72),Z1327,Z1327⟩,⟨(R u39 Z2003 39),Z5249,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 Z2852 56),(R (R Z5980 u4 4) u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4202,Z7323,(R Z721 u80 80)⟩,⟨Z1421,Z4926,Z1421,Z1421⟩,⟨(R Z2238 u108 108),(R Z5380 u84 84),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6476,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R Z6796 u4 4) u68 68),(R u1 Z45 1)⟩,⟨Z1007,Z4546,Z7570,Z1007⟩,⟨Z1606,(R Z5056 u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z5580 u127 127),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z367,Z3830,(R Z6902 u80 80),Z367⟩,⟨Z1195,(R Z4757 u72 72),Z1195,Z1195⟩,⟨(R (R Z1866 u68 68) u108 108),Z5160,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u124 Z2668 124),Z5736,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z550,(R (R Z4048 u72 72) u127 127),Z7119,Z550⟩,⟨Z1353,(R Z4843 u72 72),Z1353,Z1353⟩,⟨(R u56 Z2050 56),Z5272,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2939 113),(R (R Z6016 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z779,Z4247,(R Z7398 u80 80),Z779⟩,⟨(R u124 Z1458 124),(R Z4946 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5426,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u64 Z3268 64),Z6692,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z6815 u4 4) u68 68),(R u65 Z128 65)⟩,⟨Z1107,Z4600,Z7689,Z1107⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5078 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z5615,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3874,(R Z6941 u80 80),Z455⟩,⟨(R u56 Z1211 56),(R Z4777 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1946,(R Z5201 u84 84),Z1946,Z1946⟩,⟨Z2770,Z5781,Z2770,Z2770⟩⟩,⟨⟨Z571,Z4094,(R Z7196 u80 80),Z571⟩,⟨Z1383,(R (R Z4867 u72 72) u127 127),Z1383,Z1383⟩,⟨(R u44 Z2139 44),(R Z5312 u127 127),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z2988 124),Z6127,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z795,(R (R Z4312 u84 84) u127 127),(R Z7426 u80 80),Z795⟩,⟨(R u93 Z1490 93),Z4970,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5458,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R (R Z6735 u4 4) u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z281,Z3675,(R (R Z6835 u4 4) u68 68),Z281⟩,⟨Z1135,(R Z4690 u127 127),Z1135,Z1135⟩,⟨Z1756,Z5105,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z5653,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z498,(R Z3975 u72 72),Z6987,Z498⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z4798 u72 72) u84 84) u127 127),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1971,Z5226,Z1971,Z1971⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z5855,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4146,Z7249,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1403,(R Z4905 u84 84),Z1403,Z1403⟩,⟨(R Z2188 u108 108),(R Z5347 u84 84),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3041,(R Z6303 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z926,(R Z4418 u127 127),(R Z7448 u80 80),Z926⟩,⟨(R u29 Z1508 29),Z4992,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R Z5493 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3454,(R (R Z6758 u4 4) u68 68),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R (R (R Z6782 u4 4) u68 68) u80 80),(R u65 Z27 65)⟩,⟨(R Z985 u84 84),Z4507,Z7512,(R Z985 u84 84)⟩,⟨(R u29 Z1565 29),Z5023,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5541 u127 127),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z343,Z3756,(R (R Z6869 u4 4) u68 68),Z343⟩,⟨Z1173,(R Z4741 u72 72),Z1173,Z1173⟩,⟨Z1821,Z5142,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z5708,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,(R Z4026 u72 72),(R Z7076 u80 80),Z531⟩,⟨Z1332,(R Z4827 u72 72),Z1332,Z1332⟩,⟨(R u39 Z2034 39),Z5256,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 Z2856 56),(R (R Z5988 u4 4) u68 68),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z745,Z4212,Z7339,Z745⟩,⟨Z1430,Z4931,Z1430,Z1430⟩,⟨(R u44 Z2243 44),(R (R Z5389 u84 84) u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3201,Z6512,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R (R Z6801 u4 4) u68 68),(R u65 Z69 65)⟩,⟨Z1042,(R Z4551 u127 127),Z7601,Z1042⟩,⟨(R u64 Z1626 64),Z5062,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2492 49),Z5593,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z374 u4 4),Z3848,Z6909,(R Z374 u4 4)⟩,⟨Z1199,(R Z4762 u72 72),Z1199,Z1199⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5173,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),(R Z5742 u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z4055,Z7143,Z556⟩,⟨Z1357,(R Z4849 u72 72),Z1357,Z1357⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5279,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2967 u60 60),(R (R Z6024 u4 4) u68 68),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z783,(R Z4254 u84 84),(R Z7406 u80 80),Z783⟩,⟨(R u29 Z1470 29),Z4952,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),Z5436,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R (R (R Z6716 u4 4) u68 68) u80 80),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3632,(R (R Z6820 u4 4) u68 68),(R u65 Z226 65)⟩,⟨Z1117,(R Z4619 u127 127),Z7719,Z1117⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5086 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z5620,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z475,Z3878,Z6948,Z475⟩,⟨Z1215,(R (R Z4783 u72 72) u127 127),Z1215,Z1215⟩,⟨Z1951,(R (R Z5207 u84 84) u127 127),Z1951,Z1951⟩,⟨Z2780,(R Z5801 u127 127),Z2780,Z2780⟩⟩,⟨⟨(R u44 Z581 44),Z4115,Z7203,(R u44 Z581 44)⟩,⟨Z1388,(R (R Z4875 u72 72) u127 127),Z1388,Z1388⟩,⟨Z2156,(R Z5321 u84 84),Z2156,Z2156⟩,⟨Z2999,(R Z6176 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4342,(R Z7431 u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z4977,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z5464,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,(R (R Z6740 u4 4) u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z291,Z3682,(R (R Z6840 u4 4) u68 68),Z291⟩,⟨Z1143,Z4704,Z1143,Z1143⟩,⟨Z1762,(R Z5114 u127 127),Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z5663,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z502,(R Z3983 u72 72),Z7027,Z502⟩,⟨(R u93 Z1286 93),(R Z4804 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5233,Z1975,Z1975⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5954 u4 4) u68 68),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z671,Z4155,(R Z7295 u80 80),Z671⟩,⟨Z1407,Z4910,Z1407,Z1407⟩,⟨(R u44 Z2197 44),(R Z5358 u84 84),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3087 124),(R Z6312 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4430,(R Z7455 u80 80),(R Z931 u84 84)⟩,⟨(R u93 Z1528 93),Z4997,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),(R Z5502 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,(R (R Z6762 u4 4) u68 68),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3533,(R (R (R Z6787 u4 4) u68 68) u80 80),(R u65 Z31 65)⟩,⟨Z991,Z4518,Z7520,Z991⟩,⟨(R u29 Z1569 29),Z5036,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z5554,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3773,(R (R Z6874 u4 4) u68 68),(R (R Z350 u72 72) u103 103)⟩,⟨Z1179,(R Z4746 u72 72),Z1179,Z1179⟩,⟨Z1830,Z5148,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z5716 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z541,(R Z4031 u72 72),Z7095,Z541⟩,⟨Z1341,(R Z4832 u72 72),Z1341,Z1341⟩,⟨(R u39 Z2039 39),Z5261,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u56 Z2863 56),(R (R Z5996 u4 4) u68 68),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z750,Z4219,Z7353,Z750⟩,⟨Z1442,(R Z4937 u84 84),Z1442,Z1442⟩,⟨(R u44 Z2249 44),(R Z5403 u84 84),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3207 u128 128),Z6539,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,(R (R Z6806 u4 4) u68 68),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4564,Z7638,(R u93 Z1070 93)⟩,⟨(R Z1653 u80 80),Z5067,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2507 113),Z5599,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3854,Z6927,(R Z379 u4 4)⟩,⟨Z1203,(R (R Z4768 u72 72) u84 84),Z1203,Z1203⟩,⟨Z1924,Z5181,Z1924,Z1924⟩,⟨Z2734,Z5754,Z2734,Z2734⟩⟩,⟨⟨Z560,Z4070,Z7168,Z560⟩,⟨Z1368,(R Z4854 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2110 109),Z5292,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),Z6055,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z787,(R Z4270 u84 84),(R Z7412 u80 80),Z787⟩,⟨(R u29 Z1477 29),Z4957,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z5444,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R Z3287 u60 60) 64),(R (R Z6720 u4 4) u68 68),(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩⟩,⟨⟨⟨Z244,Z3642,(R (R Z6825 u4 4) u68 68),Z244⟩,⟨Z1122,Z4666,Z7760,Z1122⟩,⟨Z1734,Z5092,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z5633,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z486,Z3882,Z6960,Z486⟩,⟨(R u56 Z1219 56),(R (R Z4787 u72 72) u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1957,Z5215,Z1957,Z1957⟩,⟨(R Z2784 u120 120),Z5809,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4122,Z7221,(R (R Z612 u68 68) u80 80)⟩,⟨Z1392,(R (R Z4888 u72 72) u127 127),Z1392,Z1392⟩,⟨Z2172,(R Z5329 u84 84),Z2172,Z2172⟩,⟨(R Z3023 u60 60),Z6192,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4367 u127 127),(R Z7436 u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z4981,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R Z5472 u127 127),Z2329,Z2329⟩,⟨Z3399,(R (R Z6748 u4 4) u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3708,(R (R Z6845 u4 4) u68 68),(R Z295 u72 72)⟩,⟨Z1147,(R Z4708 u127 127),Z1147,Z1147⟩,⟨Z1789,Z5121,Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R Z5671 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z506,(R Z3990 u72 72),(R Z7053 u80 80),Z506⟩,⟨Z1304,(R (R Z4812 u72 72) u127 127),Z1304,Z1304⟩,⟨(R u39 Z1987 39),Z5237,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2844 56),(R (R Z5964 u4 4) u68 68),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z694,Z4167,(R Z7302 u80 80),Z694⟩,⟨Z1411,Z4915,Z1411,Z1411⟩,⟨Z2209,(R Z5366 u84 84),Z2209,Z2209⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6336 u80 80),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z936,Z4446,(R Z7462 u80 80),Z936⟩,⟨(R u93 Z1532 93),Z5003,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z5512,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,(R (R Z6767 u4 4) u68 68),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R Z6773 u4 4) u68 68),(R u65 Z20 65)⟩,⟨Z960,Z4471,(R Z7475 u80 80),Z960⟩,⟨Z1552,(R Z5011 u127 127),Z1552,Z1552⟩,⟨(R u45 Z2383 45),Z5522,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z300,Z3729,(R (R Z6852 u4 4) u68 68),Z300⟩,⟨Z1160,(R Z4734 u72 72),Z1160,Z1160⟩,⟨(R Z1812 u103 103),Z5128,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z5691,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z511,(R Z4007 u72 72),Z7064,Z511⟩,⟨Z1321,(R Z4817 u72 72),Z1321,Z1321⟩,⟨(R u39 Z2000 39),(R Z5246 u127 127),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (R Z5974 u4 4) u68 68),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4187 u127 127),Z7311,(R Z718 u80 80)⟩,⟨Z1416,Z4923,Z1416,Z1416⟩,⟨Z2235,(R Z5375 u84 84),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6434,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R (R Z6793 u4 4) u68 68),(R u1 Z42 1)⟩,⟨Z1000,Z4531,Z7537,Z1000⟩,⟨(R u93 Z1591 93),(R Z5046 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 (R u44 Z2454 44) 64),Z5575,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩⟩,⟨⟨Z357,Z3823,Z6884,Z357⟩,⟨Z1186,(R Z4754 u72 72),Z1186,Z1186⟩,⟨Z1850,(R Z5156 u127 127),Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R Z5724 u127 127),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z546,(R (R Z4045 u72 72) u127 127),Z7113,Z546⟩,⟨Z1348,(R Z4839 u72 72),Z1348,Z1348⟩,⟨(R u56 Z2046 56),Z5268,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2928 113),(R (R Z6010 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4232,Z7375,(R Z774 u80 80)⟩,⟨Z1451,(R Z4942 u84 84),Z1451,Z1451⟩,⟨(R u44 Z2260 44),(R (R Z5417 u84 84) u127 127),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3237,Z6664,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R (R Z6812 u4 4) u68 68),(R u65 Z125 65)⟩,⟨Z1091,Z4594,Z7662,Z1091⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5074 u84 84),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z5607 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R Z6935 u80 80),(R u65 Z441 65)⟩,⟨(R u56 Z1208 56),(R Z4773 u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1940,(R Z5194 u84 84),Z1940,Z1940⟩,⟨Z2754,(R Z5773 u127 127),Z2754,Z2754⟩⟩,⟨⟨Z565,Z4083,(R Z7191 u80 80),Z565⟩,⟨Z1380,(R Z4862 u72 72),Z1380,Z1380⟩,⟨Z2133,(R Z5302 u127 127),Z2133,Z2133⟩,⟨(R u124 Z2985 124),Z6102,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z792,(R Z4306 u84 84),(R Z7423 u80 80),Z792⟩,⟨(R u93 Z1487 93),(R Z4965 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5454,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3326,(R (R Z6732 u4 4) u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z262,Z3671,(R (R Z6831 u4 4) u68 68),Z262⟩,⟨Z1132,Z4686,Z7808,Z1132⟩,⟨Z1750,Z5100,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z5645,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z495,Z3887,Z6979,Z495⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4793 u72 72) u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1966,Z5222,Z1966,Z1966⟩,⟨(R u56 Z2796 56),Z5845,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4134,Z7234,(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1400,(R (R Z4897 u72 72) u127 127),Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R Z5341 u84 84),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3033 124),Z6252,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z906,Z4395,(R Z7444 u80 80),Z906⟩,⟨(R u29 Z1505 29),Z4989,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R Z5480 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3434,(R (R Z6753 u4 4) u68 68),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R (R Z6779 u4 4) u68 68) u80 80),(R u65 Z24 65)⟩,⟨Z982,Z4490,Z7506,Z982⟩,⟨(R u29 Z1556 29),Z5019,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5536,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3738,(R (R Z6858 u4 4) u68 68),(R u39 Z320 39)⟩,⟨Z1170,(R Z4738 u72 72),Z1170,Z1170⟩,⟨(R Z1817 u103 103),Z5138,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z5700,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z518,(R Z4015 u72 72),(R Z7070 u80 80),Z518⟩,⟨Z1328,(R Z4824 u72 72),Z1328,Z1328⟩,⟨Z2030,Z5251,Z2030,Z2030⟩,⟨(R u56 Z2853 56),(R (R Z5982 u4 4) u68 68),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z722,Z4206,Z7334,Z722⟩,⟨Z1424,Z4927,Z1424,Z1424⟩,⟨(R Z2239 u108 108),(R (R Z5381 u84 84) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3158,Z6480,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R Z6797 u4 4) u68 68),(R u65 Z66 65)⟩,⟨(R Z1010 u4 4),Z4547,Z7580,(R Z1010 u4 4)⟩,⟨Z1623,(R Z5057 u84 84),Z1623,Z1623⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5586 u127 127),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z368,Z3842,Z6903,Z368⟩,⟨Z1196,(R Z4758 u72 72),Z1196,Z1196⟩,⟨(R (R Z1868 u68 68) u108 108),Z5163,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5737 u127 127),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z551,Z4050,Z7124,Z551⟩,⟨Z1354,(R Z4844 u72 72),Z1354,Z1354⟩,⟨Z2067,Z5275,Z2067,Z2067⟩,⟨Z2942,(R (R Z6018 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨Z780,(R Z4250 u127 127),(R Z7399 u80 80),Z780⟩,⟨(R Z1460 u84 84),(R Z4947 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z5430 u127 127),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6696,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R (R Z6816 u4 4) u68 68),(R u65 Z129 65)⟩,⟨Z1111,Z4615,Z7692,Z1111⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5079 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5616 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3875,(R Z6942 u80 80),Z459⟩,⟨Z1212,(R Z4778 u72 72),Z1212,Z1212⟩,⟨Z1947,(R Z5202 u84 84),Z1947,Z1947⟩,⟨Z2777,(R Z5782 u127 127),Z2777,Z2777⟩⟩,⟨⟨(R u44 Z572 44),Z4095,(R Z7197 u80 80),(R u44 Z572 44)⟩,⟨Z1384,(R Z4869 u72 72),Z1384,Z1384⟩,⟨(R u44 Z2150 44),(R Z5313 u84 84),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2990,Z6153,Z2990,Z2990⟩⟩,⟨⟨Z796,Z4314,(R Z7428 u80 80),Z796⟩,⟨(R u93 Z1491 93),Z4972,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z5459,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,(R (R Z6736 u4 4) u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z282,Z3677,(R (R Z6836 u4 4) u68 68),Z282⟩,⟨Z1137,(R Z4691 u127 127),Z1137,Z1137⟩,⟨Z1759,Z5109,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z5658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z499,(R Z3978 u72 72),Z6988,Z499⟩,⟨Z1254,(R Z4799 u72 72),Z1254,Z1254⟩,⟨Z1972,Z5228,Z1972,Z1972⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z5856 u127 127),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4147,Z7267,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1404,Z4906,Z1404,Z1404⟩,⟨Z2189,(R (R Z5351 u84 84) u127 127),Z2189,Z2189⟩,⟨(R Z3051 u127 127),(R Z6304 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z927,(R Z4420 u127 127),(R Z7449 u80 80),Z927⟩,⟨(R u29 Z1509 29),Z4993,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z5497,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3455,(R (R Z6759 u4 4) u68 68),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R (R (R Z6783 u4 4) u68 68) u80 80),(R u65 Z28 65)⟩,⟨(R Z986 u84 84),(R Z4510 u127 127),Z7517,(R Z986 u84 84)⟩,⟨(R u29 Z1566 29),Z5024,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5545,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R (R Z6870 u4 4) u68 68),(R Z347 u72 72)⟩,⟨Z1175,(R Z4742 u72 72),Z1175,Z1175⟩,⟨(R u44 Z1823 44),Z5143,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2605 113),Z5710,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z534,(R Z4027 u72 72),(R Z7078 u80 80),Z534⟩,⟨Z1333,(R Z4828 u72 72),Z1333,Z1333⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5257 u127 127),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z5990 u4 4) u68 68),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z746,Z4215,Z7341,Z746⟩,⟨(R Z1437 u60 60),Z4932,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u44 Z2244 44),(R Z5398 u84 84),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3202,Z6518,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R (R Z6802 u4 4) u68 68),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R Z4552 u127 127),Z7608,(R u29 Z1044 29)⟩,⟨Z1627,Z5063,Z1627,Z1627⟩,⟨(R u49 Z2496 49),Z5596,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z376 u4 4),Z3850,Z6912,(R Z376 u4 4)⟩,⟨Z1200,(R Z4763 u72 72),Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5176,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z5745,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,(R Z4058 u84 84),Z7148,Z557⟩,⟨Z1358,(R Z4850 u72 72),Z1358,Z1358⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5280,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z6030,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z784,(R Z4258 u84 84),(R Z7407 u80 80),Z784⟩,⟨(R u29 Z1473 29),Z4953,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z5438,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R (R Z6717 u4 4) u68 68),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3633,(R (R Z6821 u4 4) u68 68),(R u65 Z227 65)⟩,⟨Z1118,(R Z4620 u127 127),Z7723,Z1118⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5087 u84 84) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z5623,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z478,Z3879,Z6954,Z478⟩,⟨(R u56 Z1216 56),(R (R Z4784 u72 72) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1953,Z5211,Z1953,Z1953⟩,⟨(R Z2781 u120 120),Z5802,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4118 u127 127),Z7210,(R u44 Z584 44)⟩,⟨Z1389,(R Z4883 u72 72),Z1389,Z1389⟩,⟨Z2161,(R Z5322 u84 84),Z2161,Z2161⟩,⟨Z3018,Z6184,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R Z7432 u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),(R Z4978 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z5467,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3394,(R (R Z6742 u4 4) u68 68),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z292,Z3684,(R (R Z6842 u4 4) u68 68),Z292⟩,⟨Z1144,(R Z4705 u127 127),Z1144,Z1144⟩,⟨Z1763,Z5116,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z5666,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z503,(R Z3984 u72 72),Z7032,Z503⟩,⟨(R u93 Z1287 93),(R Z4807 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,(R Z5234 u127 127),Z1976,Z1976⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z5956 u4 4) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z682,Z4162,(R Z7296 u80 80),Z682⟩,⟨Z1408,Z4911,Z1408,Z1408⟩,⟨(R u44 Z2198 44),(R (R Z5362 u84 84) u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3093 124),(R Z6328 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4431,(R Z7456 u80 80),(R Z932 u84 84)⟩,⟨(R u93 Z1529 93),Z5000,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),(R Z5508 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R (R (R Z6764 u4 4) u68 68) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3536,(R (R (R Z6788 u4 4) u68 68) u80 80),(R u65 Z32 65)⟩,⟨Z993,Z4519,Z7525,Z993⟩,⟨(R u93 Z1580 93),Z5037,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R Z5558 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3793,(R (R Z6875 u4 4) u68 68),(R (R Z351 u72 72) u103 103)⟩,⟨Z1180,(R Z4749 u72 72),Z1180,Z1180⟩,⟨(R u44 Z1832 44),Z5150,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2615 113),Z5718,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z542,(R Z4032 u72 72),Z7096,Z542⟩,⟨Z1343,(R Z4833 u72 72),Z1343,Z1343⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5262,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u49 Z2895 49),(R (R Z5998 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z767,Z4226,Z7360,Z767⟩,⟨(R u124 Z1443 124),(R Z4938 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2251 44),(R Z5406 u84 84),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3208 u128 128),Z6548,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,(R (R Z6807 u4 4) u68 68),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4583,Z7640,(R u93 Z1076 93)⟩,⟨(R Z1654 u128 128),Z5068,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2508 113),Z5601,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3855,Z6928,(R u1 Z408 1)⟩,⟨Z1204,(R Z4769 u72 72),Z1204,Z1204⟩,⟨Z1930,(R Z5182 u127 127),Z1930,Z1930⟩,⟨Z2742,Z5759,Z2742,Z2742⟩⟩,⟨⟨Z561,Z4074,(R Z7173 u80 80),Z561⟩,⟨Z1369,(R Z4857 u72 72),Z1369,Z1369⟩,⟨(R u109 Z2115 109),Z5293,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),Z6056,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z788,(R Z4272 u84 84),(R Z7415 u80 80),Z788⟩,⟨(R u29 Z1483 29),Z4959,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z5445,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R (R Z6723 u4 4) u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z247,Z3644,(R (R Z6826 u4 4) u68 68),Z247⟩,⟨Z1124,Z4667,Z7785,Z1124⟩,⟨Z1735,Z5093,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z5636,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z488,Z3883,Z6971,Z488⟩,⟨(R u56 Z1220 56),(R (R Z4788 u72 72) u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1960,Z5216,Z1960,Z1960⟩,⟨Z2785,(R Z5810 u127 127),Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4123,Z7222,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1393,(R Z4889 u72 72),Z1393,Z1393⟩,⟨Z2179,(R Z5334 u84 84),Z2179,Z2179⟩,⟨(R Z3024 u60 60),Z6196,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z883,(R Z4368 u127 127),(R Z7438 u80 80),Z883⟩,⟨Z1500,Z4982,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z5474,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,(R (R (R Z6749 u4 4) u68 68) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3710,(R (R Z6846 u4 4) u68 68),(R Z296 u72 72)⟩,⟨Z1148,(R Z4730 u127 127),Z1148,Z1148⟩,⟨Z1799,Z5122,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z5674,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z507,(R Z3994 u72 72),Z7056,Z507⟩,⟨Z1307,(R Z4813 u72 72),Z1307,Z1307⟩,⟨(R u39 Z1989 39),Z5240,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z5966 u4 4) u68 68),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z695,Z4170,(R Z7303 u80 80),Z695⟩,⟨Z1412,Z4916,Z1412,Z1412⟩,⟨Z2215,(R Z5367 u84 84),Z2215,Z2215⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6353,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z941,Z4450,(R Z7463 u80 80),Z941⟩,⟨(R u93 Z1533 93),Z5005,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5514,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3467,(R (R Z6768 u4 4) u68 68),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36481 ok36481)
