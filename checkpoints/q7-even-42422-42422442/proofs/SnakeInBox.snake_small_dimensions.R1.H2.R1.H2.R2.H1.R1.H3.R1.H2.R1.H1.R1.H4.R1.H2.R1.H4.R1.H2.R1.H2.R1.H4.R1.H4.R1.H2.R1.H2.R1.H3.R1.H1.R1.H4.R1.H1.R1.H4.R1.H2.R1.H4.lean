import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s28103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116998271643877440) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 738675560167014408) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 129756131049612) (lf 7231871349203642138632) (lf 129756131049612) (lf 129756131049612)) (node (lf 17249018041) (lf 882806693175001126) (lf 17249018041) (lf 17249018041))) (node (node (lf 7305658333200028598407) (lf 112163609083976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363464594523139899412) (lf 101165472841748) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 15101272265) (lf 1098955282677366796) (lf 15101272265) (lf 15101272265)) (node (lf 3326245) (lf 1099008063799459948) (lf 3326245) (lf 3326245))) (node (node (lf 7748434236364146507923) (lf 9371729708147047514152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 1130533259983028262) (lf 516157) (lf 516157)) (node (lf 7986798631) (lf 828744804740546580) (lf 7986798631) (lf 7986798631)) (lf 3309933)) (node (node (lf 12953313437) (lf 963882482120966190) (lf 12953313437) (lf 12953313437)) (node (lf 17248559293) (lf 1062958374113345606) (lf 17248559293) (lf 17248559293)) (node (lf 16443662547) (lf 1153040261929697302) (lf 16443662547) (lf 16443662547)) (lf 123155906060318))) (node (node (node (lf 1204363) (lf 136353133035587) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 1062934733338279944) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 101164197216264) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099734106302) (lf 1153040263003439142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9597722763) (lf 6346436652957855711262) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 101165472858134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114603743) (lf 140746884251660) (lf 17114603743) (lf 17114603743)) (node (lf 3391797) (lf 1153040265016705092) (lf 3391797) (lf 3391797))) (node (node (lf 3691241495) (lf 123156577239080) (lf 3691241495) (lf 3691241495)) (node (lf 1400987) (lf 118757658394672) (lf 1400987) (lf 1400987)) (node (lf 2040037) (lf 972878684514615316) (lf 2040037) (lf 2040037)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 900819986267308086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 17181925456) (lf 15369576645) (lf 15369576645)) (node (lf 2023543) (lf 882795691481890852) (lf 2023543) (lf 2023543)) (lf 783720904101576748))) (node (node (node (lf 4630814725) (lf 112160790511646) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 101165472776204) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 972852292208951304) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 972885277557686320) (lf 3219847) (lf 3219847))) (node (node (lf 11611119757) (lf 1008905283181117470) (lf 11611119757) (lf 11611119757)) (node (lf 105015777091751) (lf 137999715532836) (lf 105015777091751) (lf 105015777091751)) (node (lf 1925349) (lf 7969732108252646506510) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1071975465952673872) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 9150404810258172526636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 12349300816) (lf 1564735) (lf 1564735)) (node (lf 15772246187) (lf 8707601875600417259542) (lf 15772246187) (lf 15772246187)) (lf 95668451639342)) (node (node (lf 30239321546759) (lf 9371846814931498893376) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 140754334679156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140204310421719) (lf 7305793448880598712356) (lf 140204310421719) (lf 140204310421719)) (lf 864786796906020910))) (node (node (node (lf 1543626759) (lf 1144008873822109740) (lf 1543626759) (lf 1543626759)) (node (lf 26941189365801) (lf 137998239137806) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191327264458147414166) (lf 6125057699778824273932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 1108019656671526960) (lf 3162383) (lf 3162383))) (node (node (lf 11745222795) (lf 1117015863494377502) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 1130538757407031332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 7305793436785970806798) (lf 7852564517) (lf 7852564517)) (lf 3211601)) (node (node (lf 10537312397) (lf 1008905284254859310) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 107762542051396) (lf 12819292319) (lf 12819292319)) (node (lf 17114718443) (lf 140747555078166) (lf 17114718443) (lf 17114718443)) (lf 15033663555)) (node (node (lf 1384489) (lf 117661435084878) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 828744803935240200) (lf 14564270279) (lf 14564270279)) (node (lf 1693419988264583256) (lf 1107975676206120996) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1144013272338382900)))) (node (node (node (node (lf 90119) (lf 109964249645128) (lf 90119) (lf 90119)) (node (lf 7181017131) (lf 85221278351368) (lf 7181017131) (lf 7181017131)) (node (lf 44535523106831) (lf 8707610875103090622472) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056435) (lf 882796791798988838) (lf 2056435) (lf 2056435))) (node (node (lf 2751537157) (lf 117661435658326) (lf 2751537157) (lf 2751537157)) (node (lf 101716973740181) (lf 1130512368053829652) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454570696) (lf 140749837533196) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260711) (lf 140753864425588) (lf 3260711) (lf 3260711))) (node (node (lf 99516339626131) (lf 1008906383363850280) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 1107976778201088038) (lf 1564861) (lf 1564861)) (node (lf 1892551) (lf 828752501322055700) (lf 1892551) (lf 1892551)) (lf 3342703)) (node (node (lf 1843357) (lf 1116988373153202222) (lf 1843357) (lf 1843357)) (node (lf 581699) (lf 1098987171132375110) (lf 581699) (lf 581699)) (node (lf 7852679221) (lf 1153055655092715542) (lf 7852679221) (lf 7852679221)) (lf 783718705078321192))) (node (node (node (lf 1597587) (lf 136350381572174) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1107970729612066824) (lf 130303739076749) (lf 130303739076749)) (node (lf 14161584277) (lf 1107986672530669576) (lf 14161584277) (lf 14161584277)) (node (lf 17249067257) (lf 1153055656166457382) (lf 17249067257) (lf 17249067257))) (node (node (lf 13624500363) (lf 918826693563842590) (lf 13624500363) (lf 13624500363)) (node (lf 9002857884217955877012) (lf 891797948437413910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321433) (lf 6051198666989325418510) (lf 15101321433) (lf 15101321433)) (node (lf 3424567) (lf 972886377069412422) (lf 3424567) (lf 3424567))) (node (node (lf 47830836371475) (lf 9150548923247225389096) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 130852286480432) (lf 4362575917) (lf 4362575917)) (node (lf 2040009) (lf 1153030366190682132) (lf 2040009) (lf 2040009)) (lf 3416479)) (node (node (lf 125905692598437) (lf 9371846809433940754486) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 1130534362850115672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528440148023) (lf 1062939679261065252) (lf 66528440148023) (lf 66528440148023)) (lf 864785697394393132))) (node (node (node (lf 13221568645) (lf 1116979579476443166) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 85221547048972) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419557713690646) (lf 8707836055084459556872) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3350935) (lf 972886377069330480) (lf 3350935) (lf 3350935))) (node (node (lf 112711552966797) (lf 1008911880250982430) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 1130511269615927332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 9076536752677232869390) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 8781713147352444665944) (lf 3260741) (lf 3260741))) (node (node (lf 5972877333) (lf 918844286689673260) (lf 5972877333) (lf 5972877333)) (node (lf 8523358271) (lf 129754721378412) (lf 8523358271) (lf 8523358271)) (node (lf 15906726093) (lf 747680004737122326) (lf 15906726093) (lf 15906726093)) (lf 105563585798208)) (node (node (lf 88859811120685952352403462) (lf 1116998268757852224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 828739306377019400) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204310323383) (lf 1153029267752779812) (lf 140204310323383) (lf 140204310323383)) (lf 95668451000366))) (node (node (node (lf 4764917767) (lf 963869286773473332) (lf 4764917767) (lf 4764917767)) (node (lf 1369121227842879528) (lf 1130511268139532302) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798001593970114710) (lf 7305649320498383061004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375385) (lf 107764488208452) (lf 3375385) (lf 3375385))) (node (node (lf 783713206178758790) (lf 7084324435803647606824) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106115288719529) (lf 137999849750566) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876165) (lf 891790796914212878) (lf 1876165) (lf 1876165)) (lf 3424599)) (node (node (lf 1302559) (lf 1008906383766503470) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1062957274601717828) (lf 17114325151) (lf 17114325151)) (node (lf 17114718383) (lf 972878684648833046) (lf 17114718383) (lf 17114718383)) (lf 136352529350776)) (node (node (lf 26940786647049) (lf 123159665279062) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 8781325793804024987656) (lf 13490495625) (lf 13490495625)) (node (lf 16712130805) (lf 9076770951952484466724) (lf 16712130805) (lf 16712130805)) (lf 112162400395318)))) (node (node (node (node (lf 1138821) (lf 1117002671837872200) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 882790748243132424) (lf 11745452171) (lf 11745452171)) (node (lf 184723389923400) (lf 882780298319101960) (lf 184723389923400) (lf 184723389923400)) (node (lf 210015244697662) (lf 7969885243834116915238) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 11342520455) (lf 15033663566) (lf 11342520455) (lf 11342520455)) (node (lf 103916265447573) (lf 1071941933398343700) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826971) (lf 8707745985290935238668) (lf 1826971) (lf 1826971)) (node (lf 3359023) (lf 8707755023276515573828) (lf 3359023) (lf 3359023))) (node (node (lf 10537312389) (lf 900812289685913640) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 12349300784) (lf 2056381) (lf 2056381)) (node (lf 16040911015) (lf 7231871355800711905300) (lf 16040911015) (lf 16040911015)) (lf 3309941)) (node (node (lf 303139) (lf 1144037462332391470) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 140754334302278) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 7231871364596804927524) (lf 16712114419) (lf 16712114419)) (lf 864783498371137576))) (node (node (node (lf 1409359877) (lf 136354475212867) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674252) (lf 698139315498287116) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443285653) (lf 7969876220142187741192) (lf 16443285653) (lf 16443285653)) (node (lf 17249067201) (lf 118759604551728) (lf 17249067201) (lf 17249067201))) (node (node (lf 147337511018500) (lf 918828892587130910) (lf 147337511018500) (lf 147337511018500)) (node (lf 65424633159703) (lf 1071941933532561430) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 7305586271203111387150) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 8707836089169320017990) (lf 3506491) (lf 3506491))) (node (node (lf 118209782145171) (lf 7379481350381815316524) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 135250333057072) (lf 499757) (lf 499757)) (node (lf 1117019166727536808) (lf 9076861015148939018260) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3383707)) (node (node (lf 125906229436549) (lf 1116992771199713334) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 1130537662727225452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140204444672243) (lf 140748494602276) (lf 140204444672243) (lf 140204444672243)) (lf 112163273670700))) (node (node (node (lf 11074183301) (lf 819749700650844204) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 1071941932861472780) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 9076861008551869251592) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 129749620490288) (lf 3178761) (lf 3178761))) (node (node (lf 43433863536651) (lf 112160789872670) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802505322663) (lf 137999715794980) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990891) (lf 1153012773601722382) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 9076897092324469669996) (lf 3211591) (lf 3211591))) (node (node (lf 153937533648916) (lf 963882481986748460) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228243487) (lf 134152767889524) (lf 4228243487) (lf 4228243487)) (node (lf 15906676909) (lf 9076545764274534137878) (lf 15906676909) (lf 15906676909)) (lf 109964250284104)) (node (node (lf 100616656707719) (lf 1144037463540351040) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852101) (lf 7969633025762309292040) (lf 48933703852101) (lf 48933703852101)) (node (lf 9372063017957968363702) (lf 8781541981979301953572) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1116988376039227438))) (node (node (node (lf 11208302727) (lf 123157517402166) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 972862741193359374) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 1153011673955860492) (lf 8120901719) (lf 8120901719)) (node (lf 3408159) (lf 972886383511928902) (lf 3408159) (lf 3408159))) (node (node (lf 1155209) (lf 7895981175048344272936) (lf 1155209) (lf 1155209)) (node (lf 136902151184565) (lf 1130511269750145062) (lf 136902151184565) (lf 136902151184565)) (node (lf 16443547845) (lf 1062927584633421838) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 157234323775502) (lf 9150449847353957941294) (lf 157234323775502) (lf 157234323775502)) (node (lf 175926223028284) (lf 1107993270875504708) (lf 175926223028284) (lf 175926223028284)) (node (lf 1958125) (lf 882787995705966614) (lf 1958125) (lf 1958125)) (lf 756694358199435294)) (node (node (lf 11342766245) (lf 139653010145358) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 7231862342004387381256) (lf 13758980235) (lf 13758980235)) (node (lf 16712130777) (lf 9076897052742051069988) (lf 16712130777) (lf 16712130777)) (lf 1116992774085738550)))) (node (node (node (node (lf 1138823) (lf 117661435084867) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 85221278613512) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761491) (lf 1098953083654111240) (lf 1761491) (lf 1761491)) (node (lf 141304358953183) (lf 1071947978161913894) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 13490266249) (lf 1117010365802020950) (lf 13490266249) (lf 13490266249)) (node (lf 134702591025301) (lf 738675561106538518) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 8707754992490189996044) (lf 2056395) (lf 2056395)) (node (lf 3211569) (lf 1071964470836330564) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 9371846801737359360040) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 108862053597232) (lf 2056383) (lf 2056383)) (node (lf 2040039) (lf 891794094777827348) (lf 2040039) (lf 2040039)) (lf 3375481)) (node (node (lf 1400995) (lf 123157382545460) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 138004547862608) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905641205941) (lf 8707610890496253411364) (lf 136905641205941) (lf 136905641205941)) (lf 123156577935400))) (node (node (node (lf 2483134469) (lf 810734804814692382) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349391) (lf 1130493675819008012) (lf 26941189349391) (lf 26941189349391)) (node (lf 134154513055892) (lf 7969885227341442498568) (lf 134154513055892) (lf 134154513055892)) (node (lf 1157564758855778496) (lf 135252279214128) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 112710479093899) (lf 7379481342685233922078) (lf 112710479093899) (lf 112710479093899)) (node (lf 11437512780695877238806) (lf 140754333909014) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 843843) (lf 828752500919402510) (lf 843843) (lf 843843)) (node (lf 3408193) (lf 1153051260267364422) (lf 3408193) (lf 3408193))) (node (node (lf 118209782145159) (lf 1008901985585709100) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 107764488822852) (lf 12685058221) (lf 12685058221)) (node (lf 15906726091) (lf 7231862349700968775702) (lf 15906726091) (lf 15906726091)) (lf 89620802142238)) (node (node (lf 8412526037914533249156) (lf 1144037462869262390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 1099009161364930670) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140204444672215) (lf 972878685588357156) (lf 140204444672215) (lf 140204444672215)) (lf 1116987276527599660))) (node (node (node (lf 1006706695) (lf 94568469610540) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 738675560569667598) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 6051198665889813790732) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 1071975465952673840) (lf 3326217) (lf 3326217))) (node (node (lf 9961593105863866925062) (lf 123155906150430) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 1071946881670430756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852630117) (lf 140747018207246) (lf 7852630117) (lf 7852630117)) (lf 3342663)) (node (node (lf 1286299) (lf 123156845674540) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 17181376667) (lf 12953575599) (lf 12953575599)) (node (lf 1957999) (lf 891795194289455126) (lf 1957999) (lf 1957999)) (lf 117658213859395)) (node (node (lf 8486322024707362447522) (lf 123158724722760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99135164195684672269221896) (lf 666607517010395144) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9372058511608756486326) (lf 972867685371740196) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 963869287243235380))) (node (node (node (lf 13355835527) (lf 963875883843240000) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 140754333843470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564384969) (lf 882782497342357516) (lf 14564384969) (lf 14564384969)) (node (lf 3178789) (lf 135252279214160) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 918829992769863720) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780468) (lf 137999850012710) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986864231) (lf 8781623034677966864398) (lf 7986864231) (lf 7986864231)) (lf 3342691)) (node (node (lf 14966579351) (lf 7896107279136445759534) (lf 14966579351) (lf 14966579351)) (node (lf 12953575609) (lf 108862053679174) (lf 12953575609) (lf 12953575609)) (node (lf 17181819116) (lf 1153030366324899862) (lf 17181819116) (lf 17181819116)) (lf 819744752982736926)) (node (node (lf 101716168319113) (lf 1144050659827368056) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 8707601867903835865096) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956283609) (lf 972868784883105830) (lf 141303956283609) (lf 141303956283609)) (lf 105564055650368))))) (node (node (node (node (node (lf 90117) (lf 1144019869408149568) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1130493675550572552) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 7305658325498614562824) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956054201) (lf 891813892429758502) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1122313) (lf 963880281889751112) (lf 1122313) (lf 1122313)) (node (lf 11363716799950764785700) (lf 138001058529300) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16711950553) (lf 140746883989516) (lf 16711950553) (lf 16711950553)) (node (lf 3162407) (lf 1108015263054217324) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 7379508369780556333096) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 1071947981182058534) (lf 516147) (lf 516147)) (node (lf 6912794663) (lf 675621313334919188) (lf 6912794663) (lf 6912794663)) (lf 3162479)) (node (node (lf 1581215) (lf 123158993944622) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 1130533262130511942) (lf 17248559289) (lf 17248559289)) (node (lf 16577880243) (lf 9076861016248450646038) (lf 16577880243) (lf 16577880243)) (lf 1116982328389730334))) (node (node (node (lf 1335435) (lf 139651667968067) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 1130533257969762312) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352197) (lf 972878683709308936) (lf 14564352197) (lf 14564352197)) (node (lf 9445881521099733975230) (lf 9076861025044543668262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11476770955) (lf 6420223629252828135454) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 138001058545686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17114587351) (lf 8707836057283482812428) (lf 17114587351) (lf 17114587351)) (node (lf 3424565) (lf 9076861041537218084932) (lf 3424565) (lf 3424565))) (node (node (lf 5838725143) (lf 1116985074618318888) (lf 5838725143) (lf 5838725143)) (node (lf 2056363) (lf 138003205521456) (lf 2056363) (lf 2056363)) (node (lf 1876169) (lf 140749837598740) (lf 1876169) (lf 1876169)) (lf 3219847)) (node (node (lf 88255274414891845003001860) (lf 7896107283534492270646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495621) (lf 1062968269717995608) (lf 13490495621) (lf 13490495621)) (node (lf 69827109511283) (lf 891802890870849572) (lf 69827109511283) (lf 69827109511283)) (lf 878297596391964716))) (node (node (node (lf 9463472261) (lf 86871888216094) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 138001058463756) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 1062924286098538504) (lf 65426915254295) (lf 65426915254295)) (node (lf 3227907) (lf 1062957271447273520) (lf 3227907) (lf 3227907))) (node (node (lf 13758603405) (lf 918834390145351710) (lf 13758603405) (lf 13758603405)) (node (lf 105015777091735) (lf 101166076878884) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990885) (lf 8707601871202370748430) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 140751984590928) (lf 3178821) (lf 3178821))) (node (node (lf 963870386419851398) (lf 7379562415175108132908) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592311) (lf 16845832272) (lf 4362592311) (lf 4362592311)) (node (lf 9224444023324234301610) (lf 8781388851895389683734) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 98966986522676)) (node (node (lf 88858040197222780681601030) (lf 963882483328925760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 140754334695542) (lf 1646665) (lf 1646665)) (node (lf 140204310421687) (lf 882795692287361060) (lf 140204310421687) (lf 140204310421687)) (lf 900815593925050414))) (node (node (node (lf 2617368583) (lf 95667981238318) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 101165472792590) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 738667307924226060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 140753863868464) (lf 3211535) (lf 3211535))) (node (node (lf 10671480967) (lf 1144037461258649630) (lf 10671480967) (lf 10671480967)) (node (lf 106115288719541) (lf 140748495478820) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778560549) (lf 882783597659455502) (lf 6778560549) (lf 6778560549)) (lf 3244369)) (node (node (lf 12684861589) (lf 7379517380278345973806) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 138001863278660) (lf 17114325175) (lf 17114325175)) (node (lf 16040943791) (lf 882806692101259286) (lf 16040943791) (lf 16040943791)) (lf 15033983132)) (node (node (lf 26940786663461) (lf 15034056782) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 7305586267904576503816) (lf 13490512009) (lf 13490512009)) (node (lf 206716307161176) (lf 140748494864420) (lf 206716307161176) (lf 206716307161176)) (lf 864791194952532022)))) (node (node (node (node (lf 548871) (lf 963880282359513160) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 137997836484616) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806735) (lf 9002758780282980319240) (lf 61028331806735) (lf 61028331806735)) (node (lf 2056427) (lf 7969876236634862157862) (lf 2056427) (lf 2056427))) (node (node (lf 4899020805) (lf 15034056860) (lf 4899020805) (lf 4899020805)) (node (lf 134702591025331) (lf 85222083919892) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827027) (lf 7305793435686459179020) (lf 1827027) (lf 1827027)) (node (lf 3309863) (lf 140753998643318) (lf 3309863) (lf 3309863))) (node (node (lf 10537312403) (lf 918839888374661160) (lf 10537312403) (lf 10537312403)) (node (lf 1548467) (lf 1130538757541249062) (lf 1548467) (lf 1548467)) (node (lf 1892519) (lf 7305649324896429572116) (lf 1892519) (lf 1892519)) (lf 3482023)) (node (node (lf 15101075613) (lf 1008923975952810030) (lf 15101075613) (lf 15101075613)) (node (lf 1614019) (lf 1130537660177088582) (lf 1614019) (lf 1614019)) (node (lf 8121131061) (lf 1153056754604359702) (lf 8121131061) (lf 8121131061)) (lf 878297596123529256))) (node (node (node (lf 7158066364012550996100) (lf 123159664312387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 140747891343368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443449541) (lf 140749837500424) (lf 16443449541) (lf 16443449541)) (node (lf 141304358969569) (lf 107764488110128) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7453250302387237781643) (lf 1008898686111252510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 1130512368188047382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17248821471) (lf 1153002877996924942) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 1062958370958999622) (lf 3359035) (lf 3359035))) (node (node (lf 47832447049751) (lf 9371909852132142661672) (lf 47832447049751) (lf 47832447049751)) (node (lf 532541) (lf 138004682096688) (lf 532541) (lf 532541)) (node (lf 2039977) (lf 972858889278717972) (lf 2039977) (lf 2039977)) (lf 3441021)) (node (node (lf 99517145063557) (lf 963882482657837110) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 140754334449752) (lf 1630279) (lf 1630279)) (node (lf 65428660084791) (lf 1071946878650023972) (lf 65428660084791) (lf 65428660084791)) (lf 900814494413422636))) (node (node (node (lf 10000375941) (lf 1144001177240715294) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 972862741059141644) (lf 96218744414351) (lf 96218744414351)) (node (lf 1540295949585793046) (lf 8781623031379431981064) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3449251) (lf 1062958370958917680) (lf 3449251) (lf 3449251))) (node (node (lf 7527046286980775231620) (lf 9150449838557864919070) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 891802896575283236) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990887) (lf 1153011674090078222) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 9076861052532334362712) (lf 3293509) (lf 3293509))) (node (node (lf 5972877321) (lf 900814488709169196) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 138004548485228) (lf 4228309039) (lf 4228309039)) (node (lf 15906726061) (lf 828753600967917590) (lf 15906726061) (lf 15906726061)) (lf 107215269888064)) (node (node (lf 100617059377319) (lf 1144019866924728384) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 7305541231908302716936) (lf 48933703852103) (lf 48933703852103)) (node (lf 140204310192311) (lf 891802891542118436) (lf 140204310192311) (lf 140204310192311)) (lf 107214061289518))) (node (node (node (lf 4765048839) (lf 123157383184436) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 891797947900542990) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 738667310071709708) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 972885284000301124) (lf 3424537) (lf 3424537))) (node (node (lf 9597722761) (lf 7379472340983537303592) (lf 9597722761) (lf 9597722761)) (node (lf 136902151184567) (lf 101166211096614) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876133) (lf 7969885230639977381902) (lf 1876133) (lf 1876133)) (lf 3473751)) (node (node (lf 1288063580368977934) (lf 9150404811357684154414) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 1130533261996294212) (lf 1581121) (lf 1581121)) (node (lf 140203773485231) (lf 1107986673470193686) (lf 140203773485231) (lf 140203773485231)) (lf 139648916750462)) (node (node (lf 1333088032240467976) (lf 136354475901048) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14564270217) (lf 1153003977105915912) (lf 14564270217) (lf 14564270217)) (node (lf 136905775554745) (lf 1153040262869221412) (lf 136905775554745) (lf 136905775554745)) (lf 963870386754863158)))) (node (node (node (node (lf 1204357) (lf 1144024267454660680) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 1130511267736879112) (lf 15772016811) (lf 15772016811)) (node (lf 22549241934) (lf 891787497708060680) (lf 22549241934) (lf 22549241934)) (node (lf 210015244632126) (lf 1153030367398641702) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 13490004103) (lf 136349911810126) (lf 13490004103) (lf 13490004103)) (node (lf 134702859493557) (lf 1130534358286712852) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728715) (lf 1153029266142167052) (lf 1728715) (lf 1728715)) (node (lf 3457327) (lf 1153030369411907652) (lf 3457327) (lf 3457327))) (node (node (lf 12147990677) (lf 7896107275837910876200) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 16845832240) (lf 1564851) (lf 1564851)) (node (lf 16577781959) (lf 1153012774004375572) (lf 16577781959) (lf 16577781959)) (lf 3252619)) (node (node (lf 319523) (lf 1008911881727377460) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 118757658394704) (lf 1613893) (lf 1613893)) (node (lf 136905641320629) (lf 7305658340891777351716) (lf 136905641320629) (lf 136905641320629)) (lf 900812295390167080))) (node (node (node (lf 2483101701) (lf 139653010145347) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 1130484879725854732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134154915823812) (lf 8707745983091911983112) (lf 134154915823812) (lf 134154915823812)) (node (lf 17249018081) (lf 129754720993328) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537246859) (lf 774706002561171486) (lf 10537246859) (lf 10537246859)) (node (lf 11437260579116744491030) (lf 1130534358420930582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 876645) (lf 1153003977508569102) (lf 876645) (lf 876645)) (node (lf 3522875) (lf 8781623065464292442182) (lf 3522875) (lf 3522875))) (node (node (lf 100615985488007) (lf 918829993038299180) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 138005219033136) (lf 12953559221) (lf 12953559221)) (node (lf 1925227) (lf 6125057705276382412822) (lf 1925227) (lf 1925227)) (lf 3441023)) (node (node (lf 6641602578041397330052) (lf 1144014369366589494) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 1108015261108060268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905775538391) (lf 882806693040783396) (lf 136905775538391) (lf 136905775538391)) (lf 963864889196724268))) (node (node (node (lf 13221666949) (lf 864785696924631084) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 1130534357749841932) (lf 131404458746023) (lf 131404458746023)) (node (lf 122610110881943) (lf 1153051256106614792) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 130849266335792) (lf 3211529) (lf 3211529))) (node (node (lf 43433863667727) (lf 963882481047224350) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322647) (lf 1130522264732368932) (lf 135802505322647) (lf 135802505322647)) (node (lf 1990819) (lf 101164599607310) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 1153056760375722092) (lf 3227975) (lf 3227975))) (node (node (lf 1261056275651919880) (lf 123158993928236) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341871) (lf 138005085356148) (lf 8523341871) (lf 8523341871)) (node (lf 15906480301) (lf 1153012774138593302) (lf 15906480301) (lf 15906480301)) (lf 13691543708)) (node (node (lf 100617059360903) (lf 9372062987713613070400) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 8707502788712033533960) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372063017957968232630) (lf 9002902910864219226148) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144009973803499566))) (node (node (node (lf 13355786375) (lf 900825489059938368) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 1062934733740933134) (lf 16308936883) (lf 16308936883)) (node (lf 8120901705) (lf 747674507178983436) (lf 8120901705) (lf 8120901705)) (node (lf 3440927) (lf 1107994372333289542) (lf 3440927) (lf 3440927))) (node (node (lf 9530605704) (lf 1008900885805629480) (lf 9530605704) (lf 9530605704)) (node (lf 136901614280873) (lf 891803996086911014) (lf 136901614280873) (lf 136901614280873)) (node (lf 16443547813) (lf 1071934784022380558) (lf 16443547813) (lf 16443547813)) (lf 3514795)) (node (node (lf 1288063580368977934) (lf 9371810776238875213870) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702576) (lf 1130538759554515012) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248936173) (lf 1153029266813255702) (lf 17248936173) (lf 17248936173)) (lf 774708756708950046)) (node (node (lf 101716168335497) (lf 1117015867252473942) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772246155) (lf 7305649318299359805448) (lf 15772246155) (lf 15772246155)) (node (lf 16712130745) (lf 1153055656032239652) (lf 16712130745) (lf 16712130745)) (lf 1144014371850010678)))) (node (node (node (node (lf 1204359) (lf 15034056867) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 137997836746760) (lf 33538393350181) (lf 33538393350181)) (node (lf 1990867) (lf 140746615554056) (lf 1990867) (lf 1990867)) (node (lf 141304358953151) (lf 140748629082150) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 900812293645844612) (lf 136354475507832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915996881045) (lf 747682760361295894) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 1153030365653811212) (lf 1663131) (lf 1663131)) (node (lf 3244337) (lf 140750642348100) (lf 3244337) (lf 3244337))) (node (node (lf 2080563219) (lf 963882481718313000) (lf 2080563219) (lf 2080563219)) (node (lf 1466539) (lf 138001997414448) (lf 1466539) (lf 1466539)) (node (lf 1892553) (lf 140747420860436) (lf 1892553) (lf 1892553)) (lf 3424633)) (node (node (lf 1466531) (lf 1008923976355463220) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 130852286480464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712114357) (lf 9002758795676143108132) (lf 16712114357) (lf 16712114357)) (lf 1116985077504344104))) (node (node (node (lf 4630618117) (lf 819742004069449758) (lf 4630618117) (lf 4630618117)) (node (lf 26941189316623) (lf 747682759690207244) (lf 26941189316623) (lf 26941189316623)) (node (lf 134154915709076) (lf 8707754990291166740488) (lf 134154915709076) (lf 134154915709076)) (node (lf 3162371) (lf 17181376560) (lf 3162371) (lf 3162371))) (node (node (lf 10537246853) (lf 783713201815928862) (lf 10537246853) (lf 10537246853)) (node (lf 11437512784544503480342) (lf 747687708499165220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 843811) (lf 7231862345302922264590) (lf 843811) (lf 843811)) (node (lf 3440961) (lf 1153052359779008582) (lf 3440961) (lf 3440961))) (node (node (lf 819742003734659206) (lf 918833291573231660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058205) (lf 138001864130628) (lf 12685058205) (lf 12685058205)) (node (lf 15906726059) (lf 7305649325995941199894) (lf 15906726059) (lf 15906726059)) (lf 86871888125982)) (node (node (lf 8412526040113556504708) (lf 9372062982216054931510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 1130538762373087342) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140204444672183) (lf 1062950678135930916) (lf 140204444672183) (lf 140204444672183)) (lf 1144008874291871788))) (node (node (node (lf 1543577607) (lf 963864888726962220) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 1130493675953225742) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976533143) (lf 6051207673089068548108) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 140751984590896) (lf 3178765) (lf 3178765))) (node (node (lf 9961593105864873598986) (lf 1144001175227056158) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653869361651925142) (lf 1130534359360454692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 891813890819145742) (lf 7315693637) (lf 7315693637)) (lf 3457353)) (node (node (lf 1302683) (lf 1008923975818592300) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 17181925560) (lf 12953575583) (lf 12953575583)) (node (lf 69826438094895) (lf 82468741185558) (lf 69826438094895) (lf 69826438094895)) (lf 117660831678550)) (node (node (lf 8486285992611741450374) (lf 1008923977697640520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125765) (lf 8781316786604770230280) (lf 119310502125765) (lf 119310502125765)) (node (lf 2039929) (lf 1062939679261327396) (lf 2039929) (lf 2039929)) (lf 123157383241780))) (node (node (node (lf 11208417415) (lf 123158188490816) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 738675560972320788) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 891789696731316236) (lf 16711885015) (lf 16711885015)) (node (lf 3195173) (lf 17181376592) (lf 3195173) (lf 3195173))) (node (node (lf 12013707411) (lf 783718699374067752) (lf 12013707411) (lf 12013707411)) (node (lf 1116994424628740264) (lf 972868789379727398) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7449927751) (lf 1153040261392826382) (lf 7449927751) (lf 7449927751)) (lf 3178861)) (node (node (lf 12819095695) (lf 1008916279371300910) (lf 12819095695) (lf 12819095695)) (node (lf 141300197744825) (lf 138001997496390) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990771) (lf 972859988790345750) (lf 1990771) (lf 1990771)) (lf 864780749256523806)) (node (node (lf 12416524453) (lf 698134917183275016) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 9002749773083725561864) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712114393) (lf 1098969576328527910) (lf 16712114393) (lf 16712114393)) (lf 963875884313002048))))) (node (node (node (node (node (lf 286725) (lf 112163609403464) (lf 286725) (lf 286725)) (node (lf 3154485291) (lf 747682759421771784) (lf 3154485291) (lf 3154485291)) (node (lf 129756131000460) (lf 747672310303211528) (lf 129756131000460) (lf 129756131000460)) (node (lf 16711884985) (lf 101166210482214) (lf 16711884985) (lf 16711884985))) (node (node (lf 2751537159) (lf 123158725361736) (lf 2751537159) (lf 2751537159)) (node (lf 11363716799950764785684) (lf 882790749048438804) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16711885001) (lf 101164465651724) (lf 16711885001) (lf 16711885001)) (node (lf 3211559) (lf 140753461772398) (lf 3211559) (lf 3211559))) (node (node (lf 3556941843) (lf 7379517376979811090472) (lf 3556941843) (lf 3556941843)) (node (lf 417835) (lf 1130534359494672422) (lf 417835) (lf 417835)) (node (lf 1958119) (lf 1153003977911222292) (lf 1958119) (lf 1958119)) (lf 3244399)) (node (node (lf 1843359) (lf 963865983540903982) (lf 1843359) (lf 1843359)) (node (lf 1153027620231151800) (lf 1071965573368102982) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224480056519836713138) (lf 1153051257046138902) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144003926154002462))) (node (node (node (lf 1597579) (lf 117660831105102) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 1071941932593037320) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449555) (lf 1062950676256882696) (lf 16443449555) (lf 16443449555)) (node (lf 9445881521099197104318) (lf 1153052357631524902) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 13624254603) (lf 7084306415907579953182) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 882790749182656534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038111) (lf 1153040261258608652) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 1153051260133146692) (lf 3359031) (lf 3359031))) (node (node (lf 5838921751) (lf 1144006672785195048) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 129752774836272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876137) (lf 7305793440084505690132) (lf 1876137) (lf 1876137)) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 1008916279908171830) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369609413) (lf 1130533263338471512) (lf 15369609413) (lf 15369609413)) (node (lf 69827109511255) (lf 90165322580004) (lf 69827109511255) (lf 69827109511255)) (lf 810742501865848876))) (node (node (node (lf 10000343173) (lf 963857192145567774) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169894) (lf 882790748511567884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426780905495) (lf 1071931485487497224) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 140750642249776) (lf 3293443) (lf 3293443))) (node (node (lf 13758734477) (lf 1008906382692761630) (lf 13758734477) (lf 13758734477)) (node (lf 135802505339063) (lf 138001058660388) (lf 135802505339063) (lf 135802505339063)) (node (lf 1876163) (lf 8781388847497343172622) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 1108015258624950352) (lf 3195205) (lf 3195205))) (node (node (lf 7896026205551422750854) (lf 864785691690139692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 118759605100632) (lf 4362592303) (lf 4362592303)) (node (lf 1941613) (lf 9076536757075279380502) (lf 1941613) (lf 1941613)) (lf 100066498150454)) (node (node (lf 88859811084653856798556166) (lf 123158994092096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 6051162634893771505672) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805995245751) (lf 7969876235535350530084) (lf 135805995245751) (lf 135805995245751)) (lf 900827139535339566))) (node (node (node (lf 4764852231) (lf 963865988238589998) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 138001058480142) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076770979996205891734) (lf 828752500785184780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 140753998102576) (lf 3244303) (lf 3244303))) (node (node (lf 11745222791) (lf 6420241649148895789096) (lf 11745222791) (lf 11745222791)) (node (lf 101717107974313) (lf 140754334023716) (lf 101717107974313) (lf 101717107974313)) (node (lf 1941733) (lf 7969876223440722624526) (lf 1941733) (lf 1941733)) (lf 3342673)) (node (node (lf 12684861581) (lf 819750794927980590) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 972885282054144068) (lf 12819226783) (lf 12819226783)) (node (lf 17114718439) (lf 891813891356016662) (lf 17114718439) (lf 17114718439)) (lf 136350381867128)) (node (node (lf 22542605918217) (lf 136353133035598) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 675614716265152520) (lf 14564270277) (lf 14564270277)) (node (lf 206716307144792) (lf 8707836070477622345764) (lf 206716307144792) (lf 206716307144792)) (lf 900819991971561526)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158724673603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 101165472743432) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 1153012773199069192) (lf 61028197523471) (lf 61028197523471)) (node (lf 208914994790460) (lf 1153029267886997542) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 4899282953) (lf 139651668213886) (lf 4899282953) (lf 4899282953)) (node (lf 99517816152213) (lf 972862741596012564) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 882782498147827724) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 891820483728162884) (lf 3326247) (lf 3326247))) (node (node (lf 12147925139) (lf 1008911880922071080) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 140748629696550) (lf 1548459) (lf 1548459)) (node (lf 16577847527) (lf 738671708118220820) (lf 16577847527) (lf 16577847527)) (lf 3195253)) (node (node (lf 1843393) (lf 9150548926545760272430) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 1130538759688732742) (lf 1630403) (lf 1630403)) (node (lf 7852564533) (lf 747687701318516772) (lf 7852564533) (lf 7852564533)) (lf 810740302842593320))) (node (node (node (lf 1089541) (lf 1117010366271782998) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674276) (lf 140754333794312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564237461) (lf 7305793433487435923464) (lf 14564237461) (lf 14564237461)) (node (lf 141304358969537) (lf 108863999754288) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1155085) (lf 6420241643651337650206) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 85222218137622) (lf 1499191) (lf 1499191)) (node (lf 17248821465) (lf 6051207674188580175886) (lf 17248821465) (lf 17248821465)) (node (lf 3391803) (lf 1071965570347958342) (lf 3391803) (lf 3391803))) (node (node (lf 100615985488019) (lf 1117015864165466152) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 134150821412912) (lf 4094074925) (lf 4094074925)) (node (lf 1646761) (lf 140747421122580) (lf 1646761) (lf 1646761)) (lf 3539325)) (node (node (lf 99517413499013) (lf 123158994010166) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1130534364192292972) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826975031351) (lf 1098968476816900132) (lf 69826975031351) (lf 69826975031351)) (lf 112161729118243))) (node (node (node (lf 11074117765) (lf 112161461600296) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 1062934733606715404) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 1153040260990173192) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 140750776483888) (lf 3482023) (lf 3482023))) (node (node (lf 1171471) (lf 900806792127774750) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 1130512369127571492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 747675608838094862) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 1153056759033544792) (lf 3342661) (lf 3342661))) (node (node (lf 5972860937) (lf 7896107278036934131756) (lf 5972860937) (lf 5972860937)) (node (lf 4228309023) (lf 130854233006190) (lf 4228309023) (lf 4228309023)) (node (lf 130307900154029) (lf 7231871356900223533078) (lf 130307900154029) (lf 130307900154029)) (lf 109962102800456)) (node (node (lf 96218610196615) (lf 1008923977160769600) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453641) (lf 8707493781512778776584) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189939383) (lf 7969885242734605287460) (lf 135805189939383) (lf 135805189939383)) (lf 123156980588590))) (node (node (node (lf 9597689991) (lf 900819991501799478) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 1130512367651176462) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 7969732107153134878732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490073) (lf 140750643200068) (lf 3490073) (lf 3490073))) (node (node (lf 1171597) (lf 918828893258219560) (lf 1171597) (lf 1171597)) (node (lf 136901614297257) (lf 138001058676774) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906676933) (lf 1153030365788028942) (lf 15906676933) (lf 15906676933)) (lf 3211609)) (node (node (lf 157232243326990) (lf 7896071250339426730030) (lf 157232243326990) (lf 157232243326990)) (node (lf 1441187619047702576) (lf 1071964473856475204) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 140203773452463) (lf 140749837615126) (lf 140203773452463) (lf 140203773452463)) (lf 139648446742595)) (node (node (lf 101716168335525) (lf 139653010784382) (lf 101716168335525) (lf 101716168335525)) (node (lf 972888033719779464) (lf 738665108900970504) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17249018103) (lf 9076861023945032040484) (lf 17249018103) (lf 17249018103)) (lf 123157517459510)))) (node (node (node (node (lf 1335429) (lf 13691543630) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 891797947497889800) (lf 1417261) (lf 1417261)) (node (lf 184723389923400) (lf 74772159791112) (lf 184723389923400) (lf 184723389923400)) (node (lf 1720444884563640382) (lf 972868784883367974) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11342520453) (lf 139648446742606) (lf 11342520453) (lf 11342520453)) (node (lf 101716973625493) (lf 140747891441684) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 891789697402585100) (lf 2056403) (lf 2056403)) (node (lf 3506479) (lf 972885277557784644) (lf 3506479) (lf 3506479))) (node (node (lf 12147925125) (lf 1008916278968647720) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 107762541953072) (lf 1564843) (lf 1564843)) (node (lf 16577781927) (lf 101165002260500) (lf 16577781927) (lf 16577781927)) (lf 3277175)) (node (node (lf 1351843) (lf 963882482523619380) (lf 1351843) (lf 1351843)) (node (lf 1459221259681833026) (lf 138003205521488) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16443662517) (lf 747687703466000420) (lf 16443662517) (lf 16443662517)) (lf 112163273637928))) (node (node (node (lf 4630585349) (lf 1144050655733727352) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 698140415009931276) (lf 1433647) (lf 1433647)) (node (lf 118761350267028) (lf 1153029265873731592) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249018049) (lf 130854232637488) (lf 17249018049) (lf 17249018049))) (node (node (lf 11610988683) (lf 1008900885134540830) (lf 11610988683) (lf 11610988683)) (node (lf 11437512784544503578662) (lf 1107970730551590934) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 827459) (lf 6125057700878335901710) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 1153040265150922822) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532423) (lf 783720898397323308) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 17181138992) (lf 12953559213) (lf 12953559213)) (node (lf 7449976939) (lf 738672805482364950) (lf 7449976939) (lf 7449976939)) (lf 3506559)) (node (node (lf 8412526040113757855906) (lf 1008923976489680950) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 1130538762238869612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905775538359) (lf 891813892295540772) (lf 136905775538359) (lf 136905775538359)) (lf 963877534184423468))) (node (node (node (lf 13221798021) (lf 900814493943660588) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 140754333827084) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 6051171644292049518604) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 17180524592) (lf 3227913) (lf 3227913))) (node (node (lf 9961448981879698046982) (lf 123158993813534) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135801968320663) (lf 1062939682415673380) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929278100447367282850) (lf 78070694674446) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260743) (lf 9076897093423981297774) (lf 3260743) (lf 3260743))) (node (node (lf 153937533648904) (lf 1144026467081895980) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341855) (lf 135252279517302) (lf 8523341855) (lf 8523341855)) (node (lf 130307497500845) (lf 101165136478230) (lf 130307497500845) (lf 130307497500845)) (lf 10940022862)) (node (node (lf 127005875364007) (lf 112163608445000) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 828743704423596040) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150697582724241866934) (lf 9076689887159191650340) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 819754099167117364))) (node (node (node (lf 10134610055) (lf 112163072213056) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 1071941932995690510) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486510664) (lf 747674509326467084) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3473695) (lf 140750777417798) (lf 3473695) (lf 3473695))) (node (node (lf 1204243) (lf 6715398561528040243240) (lf 1204243) (lf 1204243)) (node (lf 136902151184553) (lf 1130512369261789222) (lf 136902151184553) (lf 136902151184553)) (node (lf 15369543845) (lf 140747018469390) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 10671546511) (lf 918844286823890990) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028272) (lf 140750642962500) (lf 175926223028272) (lf 175926223028272)) (node (lf 2105583) (lf 891795194960723990) (lf 2105583) (lf 2105583)) (lf 783715955963707422)) (node (node (lf 12416524455) (lf 1144037465016746070) (lf 12416524455) (lf 12416524455)) (node (lf 1053954476615417994) (lf 738665111048454152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905775325369) (lf 101166210220070) (lf 136905775325369) (lf 136905775325369)) (lf 900825489529700416)))) (node (node (node (node (lf 1335431) (lf 15034056771) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 972862740790706184) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 882806691161735176) (lf 1728659) (lf 1728659)) (node (lf 140204310388959) (lf 8707836071577133973542) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1138699) (lf 139653010391166) (lf 1138699) (lf 1138699)) (node (lf 134702859460757) (lf 85222217875478) (lf 134702859460757) (lf 134702859460757)) (node (lf 1126021966727823514) (lf 972854491232206860) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3309873) (lf 8707836088069808390212) (lf 3309873) (lf 3309873))) (node (node (lf 3691175955) (lf 123158993895464) (lf 3691175955) (lf 3691175955)) (node (lf 1466523) (lf 10402529328) (lf 1466523) (lf 1466523)) (node (lf 1892521) (lf 891813891221798932) (lf 1892521) (lf 1892521)) (lf 3449251)) (node (node (lf 1351717) (lf 1144037462735044660) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 138004682096720) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547829) (lf 1153012775078117412) (lf 16443547829) (lf 16443547829)) (lf 1116999921246863400))) (node (node (node (lf 2483200005) (lf 864778000343236638) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 85221546786828) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 8781541966586139164680) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 891820483057057840) (lf 3187075) (lf 3187075))) (node (node (lf 11610988677) (lf 1008901984646184990) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 1130494776941264932) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 7305649321597894688782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 1153056757825585222) (lf 3473729) (lf 3473729))) (node (node (lf 963857191810515078) (lf 1008905284120641580) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 108864000450630) (lf 12684992669) (lf 12684992669)) (node (lf 16040943819) (lf 738672807629848598) (lf 16040943819) (lf 16040943819)) (lf 92369916756008)) (node (node (lf 1368103) (lf 900825483825446976) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 140754334629998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905775440055) (lf 1098979475154960420) (lf 136905775440055) (lf 136905775440055)) (lf 810743601377476654))) (node (node (node (lf 2617319431) (lf 123156846313516) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 747682759824424974) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 828744804203675660) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 1108015258624950320) (lf 3195149) (lf 3195149))) (node (node (lf 9961593105864873598982) (lf 1008923974879068190) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076626847213796245654) (lf 1130537657895387172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7315693605) (lf 101164599869454) (lf 7315693605) (lf 7315693605)) (lf 3457359)) (node (node (lf 1269907) (lf 9150548925446248644652) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 891820488761327684) (lf 17114341567) (lf 17114341567)) (node (lf 13503584176538450182190) (lf 1098960780235505686) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 15033663523)) (node (node (lf 8486322021408760414342) (lf 1117015866312949832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 1153002877594271752) (lf 13490512069) (lf 13490512069)) (node (lf 66528440393817) (lf 1071946878650286116) (lf 66528440393817) (lf 66528440393817)) (lf 123157382455348))) (node (node (node (lf 13355901063) (lf 1116998271174115392) (lf 13355901063) (lf 13355901063)) (node (lf 33538661720085) (lf 747682760227078164) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509769) (lf 76971183046668) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227941) (lf 1062968271664152664) (lf 3227941) (lf 3227941))) (node (node (lf 12013723795) (lf 7895990182247599030312) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 1130522264866586662) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7449927719) (lf 9076861011850404134926) (lf 7449927719) (lf 7449927719)) (lf 3195245)) (node (node (lf 8191210140077751713934) (lf 9371846805035894243374) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 972886381565771846) (lf 17248559295) (lf 17248559295)) (node (lf 7986913395) (lf 1062931982679932950) (lf 7986913395) (lf 7986913395)) (lf 900809546275553310)) (node (node (lf 11342749833) (lf 698136016694919176) (lf 11342749833) (lf 11342749833)) (node (lf 129756131049668) (lf 1153011673687425032) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712114361) (lf 1107976775717486630) (lf 16712114361) (lf 16712114361)) (lf 123158188548160))))) (node (node (node (node (node (lf 548869) (lf 109962102161480) (lf 548869) (lf 548869)) (node (lf 3020251147) (lf 1130494775062216712) (lf 3020251147) (lf 3020251147)) (node (lf 61028331806791) (lf 7969741112153366380552) (lf 61028331806791) (lf 61028331806791)) (node (lf 2089211) (lf 140749837746214) (lf 2089211) (lf 2089211))) (node (node (lf 4899020807) (lf 1144024266984898632) (lf 4899020807) (lf 4899020807)) (node (lf 11363716799950764670996) (lf 891797948303196180) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 136904298930377) (lf 1062950676525318156) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227943) (lf 1108019661100728436) (lf 3227943) (lf 3227943))) (node (node (lf 3556941829) (lf 7896026211044618059816) (lf 3556941829) (lf 3556941829)) (node (lf 1414164371881738282) (lf 1130537658029604902) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2023655) (lf 738671705970737172) (lf 2023655) (lf 2023655)) (lf 3285391)) (node (node (lf 1581213) (lf 123156979892270) (lf 1581213) (lf 1581213)) (node (lf 565315) (lf 1130534361642156102) (lf 565315) (lf 565315)) (node (lf 2007157) (lf 1153052356557783062) (lf 2007157) (lf 2007157)) (lf 774711505823563816))) (node (node (node (lf 1335443) (lf 15033024579) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 1130534357481406472) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443400389) (lf 1071957875511640072) (lf 16443400389) (lf 16443400389)) (node (lf 9408965512754617893054) (lf 9076897053841562697766) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13624270987) (lf 7379454321087469649950) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 1130511268676403222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587295) (lf 9076861010750892507148) (lf 17114587295) (lf 17114587295)) (node (lf 3408183) (lf 1153056757691367492) (lf 3408183) (lf 3408183))) (node (node (lf 30238650327059) (lf 1008923975550156840) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 138004547862576) (lf 4362575925) (lf 4362575925)) (node (lf 16711983273) (lf 882786896194338836) (lf 16711983273) (lf 16711983273)) (lf 3391869)) (node (node (lf 99517413531813) (lf 9150485880549023481910) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931077) (lf 1071975468972752984) (lf 13758931077) (lf 13758931077)) (node (lf 69827109511223) (lf 972867685371478052) (lf 69827109511223) (lf 69827109511223)) (lf 819749701120606252))) (node (node (node (lf 11074084997) (lf 123155906789406) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 891797947766325260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1540279456911376406) (lf 140746615816200) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3326211) (lf 108857020432432) (lf 3326211) (lf 3326211))) (node (node (lf 95118293049477) (lf 864777995108745246) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107859607) (lf 882795697320525860) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 9002749776382260445198) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 140753326932048) (lf 3227973) (lf 3227973))) (node (node (lf 1543675913) (lf 1008911881190506540) (lf 1543675913) (lf 1543675913)) (node (lf 4362592287) (lf 138003206307928) (lf 4362592287) (lf 4362592287)) (node (lf 1639370194860933164) (lf 1153011674626949142) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 105564056289344)) (node (node (lf 88859811120682653817520134) (lf 123158187851840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 630578717843881992) (lf 48933166964805) (lf 48933166964805)) (node (lf 140204310323415) (lf 9076680879959936892964) (lf 140204310323415) (lf 140204310323415)) (lf 112163273687086))) (node (node (node (lf 2617434119) (lf 123156980531246) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605737) (lf 882790748645785614) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061472918) (lf 7231862344203410636812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223))) (node (node (lf 11745353871) (lf 6641602578033813061672) (lf 11745353871) (lf 11745353871)) (node (lf 136901614297269) (lf 91269867372582) (lf 136901614297269) (lf 136901614297269)) (node (lf 2007269) (lf 1153029266276384782) (lf 2007269) (lf 2007269)) (lf 3359063)) (node (node (lf 846763051944411276) (lf 7896026214343152943150) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 1130522266879852612) (lf 17114325167) (lf 17114325167)) (node (lf 16040911023) (lf 101165136740374) (lf 16040911023) (lf 16040911023)) (lf 136349911810115)) (node (node (lf 26940786663433) (lf 139651667968078) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 7969669054559328321544) (lf 119310502109321) (lf 119310502109321)) (node (lf 141303956300021) (lf 8781623046772594769956) (lf 141303956300021) (lf 141303956300021)) (lf 900819985864613942)))) (node (node (node (node (lf 1106053) (lf 1117002669690388552) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 138001058430984) (lf 15772000427) (lf 15772000427)) (node (lf 1504262753983447054) (lf 101164196954120) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2089087) (lf 891803991053746214) (lf 2089087) (lf 2089087))) (node (node (lf 9740205152082650513412) (lf 117658213859406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322573461) (lf 1062934734143586324) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056415) (lf 7969876222341210996748) (lf 2056415) (lf 2056415)) (node (lf 3506473) (lf 7969885260326791331908) (lf 3506473) (lf 3506473))) (node (node (lf 99516339626117) (lf 918844286421237800) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 140754334040102) (lf 1548443) (lf 1548443)) (node (lf 16040911047) (lf 1153011674492731412) (lf 16040911047) (lf 16040911047)) (lf 3277173)) (node (node (lf 123158188507292) (lf 1117015864568119342) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663171) (lf 140750777180230) (lf 1663171) (lf 1663171)) (node (lf 13724918087124272316468) (lf 828753601907441700) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 819747502097350696))) (node (node (node (lf 872488965) (lf 136354475565176) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 698136016963354636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443449493) (lf 882780299124572168) (lf 16443449493) (lf 16443449493)) (node (lf 17249067233) (lf 12348686384) (lf 17249067233) (lf 17249067233))) (node (node (lf 1206988890263601156) (lf 7084324430306089467934) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 65424633258023) (lf 1062934734277804054) (lf 65424633258023) (lf 65424633258023)) (node (lf 140752589668568) (lf 7231799294908138962958) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440955) (lf 140750776565830) (lf 3440955) (lf 3440955))) (node (node (lf 118208171532435) (lf 1144037461929738280) (lf 118208171532435) (lf 118208171532435)) (node (lf 499765) (lf 138005084799024) (lf 499765) (lf 499765)) (node (lf 16711753897) (lf 1153040261795479572) (lf 16711753897) (lf 16711753897)) (lf 3359103)) (node (node (lf 125906229502117) (lf 123157516763190) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1099008061853302892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 113038991888536552793096246) (lf 1107975676205858852) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 112161730093100))) (node (node (node (lf 13221601413) (lf 123156577878056) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 1130533258238197772) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 8781713103371979554824) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 118753162035248) (lf 3547567) (lf 3547567))) (node (node (lf 25840603750411) (lf 1008916278297559070) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968418983) (lf 90170356006948) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 7969741115451901263886) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 9076870070726705397868) (lf 3162439) (lf 3162439))) (node (node (lf 153933104447496) (lf 112161729396780) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341879) (lf 138004682702958) (lf 8523341879) (lf 8523341879)) (node (lf 15906676941) (lf 7305658333195195957270) (lf 15906676941) (lf 15906676941)) (lf 109961632350275)) (node (node (lf 127005338443943) (lf 1117015865776078912) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 6124958618387998687240) (lf 48933166964745) (lf 48933166964745)) (node (lf 9372063017957968363734) (lf 8707755005684329529380) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 123156979802158))) (node (node (node (lf 10134560903) (lf 963870386285101110) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 85221681266702) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 9002749775282748817420) (lf 5973401673) (lf 5973401673)) (node (lf 3359007) (lf 108863999836230) (lf 3359007) (lf 3359007))) (node (node (lf 1171593) (lf 774711500119310376) (lf 1171593) (lf 1171593)) (node (lf 106115288703145) (lf 882796796832153638) (lf 106115288703145) (lf 106115288703145)) (node (lf 15906676901) (lf 972855590743834638) (lf 15906676901) (lf 15906676901)) (lf 3277145)) (node (node (lf 157234323775510) (lf 1008911881324724270) (lf 157234323775510) (lf 157234323775510)) (node (lf 1441187619047702576) (lf 1130534361507938372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1144045712696983726) (lf 7305793441184017317910) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 139651064234110)) (node (node (lf 92919941079177) (lf 123159664312398) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 828752500516749320) (lf 15772262603) (lf 15772262603)) (node (lf 141303956299961) (lf 1153052357497307172) (lf 141303956299961) (lf 141303956299961)) (lf 123157516673078)))) (node (node (node (node (lf 1597573) (lf 13691805774) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1130512367248523272) (lf 26941055131685) (lf 26941055131685)) (node (lf 22549241928) (lf 972852292208689160) (lf 22549241928) (lf 22549241928)) (node (lf 141304358953199) (lf 1062940778772955174) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 13490004101) (lf 123159664885846) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 140754333892628) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 7969885229540465754124) (lf 1728667) (lf 1728667)) (node (lf 3178801) (lf 1062957271447371844) (lf 3178801) (lf 3178801))) (node (node (lf 810733704834072708) (lf 9150485872852442087464) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 138001863180336) (lf 1564827) (lf 1564827)) (node (lf 15503777959) (lf 882786895388868628) (lf 15503777959) (lf 15503777959)) (lf 3309943)) (node (node (lf 1368227) (lf 123158993993780) (lf 1368227) (lf 1368227)) (node (lf 1459205866317692932) (lf 129752774836304) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16712114405) (lf 7969741127546529169444) (lf 16712114405) (lf 16712114405)) (lf 963862690173468712))) (node (node (node (lf 1409392645) (lf 774706007795662878) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 738675560435449868) (lf 26941189349415) (lf 26941189349415)) (node (lf 134154915823764) (lf 891787498379329544) (lf 134154915823764) (lf 134154915823764)) (node (lf 17248821441) (lf 134152767569968) (lf 17248821441) (lf 17248821441))) (node (node (lf 13758472331) (lf 7084333437505344225310) (lf 13758472331) (lf 13758472331)) (node (lf 11437512784544503578646) (lf 140747891458070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 876647) (lf 738668407435853838) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 9076861042636729712710) (lf 3375425) (lf 3375425))) (node (node (lf 118209782210711) (lf 7895990184446622285868) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 17181925424) (lf 12953559197) (lf 12953559197)) (node (lf 16040960235) (lf 828752501456273430) (lf 16040960235) (lf 16040960235)) (lf 3539327)) (node (node (lf 8412490009117514285188) (lf 1117015865104990262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 140754334613612) (lf 118210990497927) (lf 118210990497927)) (node (lf 140204444672231) (lf 101166076264484) (lf 140204444672231) (lf 140204444672231)) (lf 123156846370860))) (node (node (node (lf 1105927) (lf 112161730035756) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 698140415144149006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 639588118269378572) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 1062968266563715120) (lf 3293449) (lf 3293449))) (node (node (lf 9961593097067773902854) (lf 1117004868378099742) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7010591510958326464662) (lf 1130533259848810532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 972855590743572494) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 1153056760912593012) (lf 3293511) (lf 3293511))) (node (node (lf 153937533632520) (lf 963864884029276204) (lf 153937533632520) (lf 153937533632520)) (node (lf 12953575607) (lf 138005219573878) (lf 12953575607) (lf 12953575607)) (node (lf 1067481769849749676) (lf 882787994900496406) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 117658684194902)) (node (node (lf 127005338427527) (lf 963880277192065096) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852041) (lf 7305577260705321746440) (lf 48933703852041) (lf 48933703852041)) (node (lf 9372063017957162926262) (lf 1153030367264423972) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 112162266177588))) (node (node (node (lf 11208351879) (lf 105563585888320) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 1130534357884059662) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 101164465389580) (lf 15101272279) (lf 15101272279)) (node (lf 3490079) (lf 118759604551760) (lf 3490079) (lf 3490079))) (node (node (lf 1543675923) (lf 7379481348182792060968) (lf 1543675923) (lf 1543675923)) (node (lf 864792845495992488) (lf 91269867634726) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1892455) (lf 8707836058382994440206) (lf 1892455) (lf 1892455)) (lf 3195235)) (node (node (lf 12819095703) (lf 900815588220796974) (lf 12819095703) (lf 12819095703)) (node (lf 175926223011888) (lf 140754334285892) (lf 175926223011888) (lf 175926223011888)) (node (lf 2105581) (lf 7969885235038023893014) (lf 2105581) (lf 2105581)) (lf 810737553727979550)) (node (node (lf 11342766217) (lf 9372062999808240975958) (lf 11342766217) (lf 11342766217)) (node (lf 130305886871749) (lf 7969732104954111623176) (lf 130305886871749) (lf 130305886871749)) (node (lf 17249018101) (lf 91264834207782) (lf 17249018101) (lf 17249018101)) (lf 112163071483968)))) (node (node (node (node (lf 1597575) (lf 15034056899) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 1130522262853320712) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 891813890416492552) (lf 16309215443) (lf 16309215443)) (node (lf 9445881521099734106334) (lf 8781623047872106397734) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1006739467) (lf 1144050655263965304) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 137998776008726) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101321431) (lf 1062926485121794060) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 8781623064364780814404) (lf 3375413) (lf 3375413))) (node (node (lf 5838659603) (lf 963862685006020648) (lf 5838659603) (lf 5838659603)) (node (lf 2056371) (lf 16844980272) (lf 2056371) (lf 2056371)) (node (lf 16711999657) (lf 101165002522644) (lf 16711999657) (lf 16711999657)) (lf 3539321)) (node (node (lf 29140078370853) (lf 1008911881861595190) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758963909) (lf 17181139024) (lf 13758963909) (lf 13758963909)) (node (lf 1117027414004498612) (lf 101166076002340) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 1144006675268616232))) (node (node (node (lf 4630683653) (lf 900806797362266142) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 137998104920076) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254343) (lf 1153030365385375752) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195139) (lf 107757508788272) (lf 3195139) (lf 3195139))) (node (node (lf 13758472325) (lf 9371729702649489375262) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669491) (lf 90170355744804) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 738668409583337486) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 1062968266563715152) (lf 3522881) (lf 3522881))) (node (node (lf 963870386419851410) (lf 1008906383632285740) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 864795044384964764) (lf 138001998348358) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16040943787) (lf 7969732112650693017622) (lf 16040943787) (lf 16040943787)) (lf 94568940011564)) (node (node (lf 30239724216359) (lf 1008916280579260480) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 140753864188020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905775308983) (lf 140749837729828) (lf 136905775308983) (lf 136905775308983)) (lf 819750800632234030))) (node (node (node (lf 4764803079) (lf 1116987276057837612) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 85221681004558) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 1153003977374351372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 140753461166128) (lf 3244301) (lf 3244301))) (node (node (lf 10671480971) (lf 9150548917749667250206) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 1107975678689460260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564549) (lf 140749837549582) (lf 7852564549) (lf 7852564549)) (lf 3178833)) (node (node (lf 1269899) (lf 1144037462198173740) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 1130512371275055172) (lf 12819292335) (lf 12819292335)) (node (lf 13503516619794991923246) (lf 1107967979624464406) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 15033720988)) (node (node (lf 8486322024707295297670) (lf 1144037464077221960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 6124994647185017716744) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716307161204) (lf 1098968476817162276) (lf 206716307161204) (lf 206716307161204)) (lf 1116991674574110772))) (node (node (node (lf 13356032135) (lf 1144019868938387520) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 85222083657748) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930391) (lf 972854491231944716) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309861) (lf 140751985377368) (lf 3309861) (lf 3309861))) (node (node (lf 14161207443) (lf 1008901985317273640) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120764072) (lf 1062940781927301158) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 7986798663) (lf 1153052356020912142) (lf 7986798663) (lf 7986798663)) (lf 3244397)) (node (node (lf 1302685) (lf 112161863614510) (lf 1302685) (lf 1302685)) (node (lf 12953559225) (lf 1130522267014070342) (lf 12953559225) (lf 12953559225)) (node (lf 16577896691) (lf 140747555340310) (lf 16577896691) (lf 16577896691)) (lf 123156242350110)) (node (node (lf 12416524425) (lf 698140414741495816) (lf 12416524425) (lf 12416524425)) (node (lf 112713499443340) (lf 828753600028393480) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249018073) (lf 140748628820006) (lf 17249018073) (lf 17249018073)) (lf 123158187761728))))))
set_option maxRecDepth 524288 in
private def p28103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c32987230d8a3c841ee8dc3070e3f427e9c509071a2b44567808f029600b401a8fa11a7a370c1ee84e907520efc20c83f908b612727e8c03507353f3e4088fbf9bb214247df4fcd8c02378a7e5c3dd07793d967b286c49f7b00d47d348118a120e341f083bc81a3376c6e580d1102115760c98503038d077e2858f3a81a3017c2d5808f0cb21ad436c838901a236540ef8de11f3e157469e4fbb8bfe378a2aec50b1e7636da299c42d0736370a0efc05f0b56023c32c86b50e1203446ca86d90be2077c1648db683bf142c0cb81df046a378c29984fb0aea3772299c389076610f42e9860f0c2e377429a855c81a3017c2d5808f0cae1bc434586590d6a1b641c481930a0603446f08f9f038e34f415685328b5700d40188fbc8a673784281819307122b4432986590cae1c8c35a86f10dee1b6434583b3038e071421e85ab046a04fc25e85330a6a3774282856f0aea0da4253862281a3017c0688d3d1f763f1e0478147006a3ef6686842d1b853eee28181930cae1bc47e58da481a3140c0c9805f071211646db82cb027e050407a80f91a1a00c40478f610ca6195c39186f10c7e1a2c00681c501a205d465f48119bb220446db8fbb1b2a142c7de4fbb9bb2372c3678fbb1b4a36dc1658fc69f971a2c0e2823d1f9337742ba8de29f8f140c0c9805f071205342388d0d07663c5436b81750de232fc3458fc5847607127e0c3890326140c0e383b3055a10f42ea48119bb236dc7dd8dcb1bb23f046ca86cf0be60b2c40882fd029a060c78a8d0c9f2b08d407448119b4a0b2c2f9850300be020c296880f1022053468680f91e2a05a40ba8cbf01e63e54025809d00551b3e6e585030326376402f8de11f721b5c36786f10e421a2c32881c7011e0ab4158814d006a34f46868dc301f23c540a081790852117a7e1c6d71f5e07127e0cdd90a163efe6db8fbd9e763eee0a58d3c9f730e2427f843f07653ede2be85ae9f6b0e6c7d9cf090da13ec635a86d89f5f1bc43454fad89a215ba229c453089e12727d5c40d1bb9001603d8d9500fa372c2818075197e000c0008005000e08ec7ca81c502d21a3435a86d9076610f421f813f059637827d4c23d03893e9e1c384df0735119e0b18f8488cb119424584669e3301fc78c4fa58832118a7d1c57f09e213527d0c033005e31aa7cfc4ff088a0eca7cec6f10cad0b7e037809a85bb0b7418982de9f37139c2fd85309f33139c2fe85309f2f018404f800c9f2b064c11d81c51f2703547c8c6871f1f1c4c3324f8d88ae0efa7c5c013001e04ea7c4c00f027917ae2bf85eb0ba90ee61c683b8855701e41de42a785560c2c15346e780fe1b9a0a1c455077104fe0a1801b027d3ce62dd8f389f0f065402681b29f0b03e408b4f8389ea06ea7c0c42909393dfe2bf859e858b15fc278859e857f0b1415f83249efb0d7c16b4f7b81f204f24f0c9e102462342147c28f022d06860c88039044606822ebc6070c71174e2e984cb0bad3de628a81de8d831cdc359c3070d821aca7bbc2b70e661aa638e86a89eeb106c2c2470d8da21c8c3864f6180be3d827b9c01d09a93dc628183b187120ec27b7c38900d60eca387c7070e1d3db613783249ed7065c28884d49ed31afc3284f59879a3d627b3c1f30a2201c40ed467b811e19ec7b2c7230ca51a6e389869a9ebb1c8434b4f599eb23d740474f639eaa1b7a7b0c38907623d7e04786cf1ebb1c843284f5b8416095a7acc38903261a0c36781c70b520eca38dc34506dd192e325871a9eaf0cac3064399870e0e627aac7210d9d3d4e24d83fe9ea306440d04f4f865e18322c0c6090b013d3632f867c8b03160424e4f4b894e0da43124f49873e0ffa7a3c6070946172c3114f45869a04840b74f4386a2034c0b84f33868a3cca7a0c6e90ce507e60ca804709e60a5c0fc81b88c830034320863e9e7f14f41fa466b8e3a19aa79ec3670c4d3cee0cb82c703ea077279cc3630c41109e213849c9e6f09dc1924f3584de0b62799c32b06e53cc6010813c8c4f181c3134f2f8716065402a802a9e5b106424e4f2b87ba3c82381c7210e053ca653b8a7509393c9e27a805507513c9637886ca9e471c8c33d4f218a123c7a340c0fb0649192632486808157057c05546ef8e0e1bba1ddc38d07753c7e1c683bc9e330e3478c4f1d8ab2097278dc60703be144428a86269e33145c1de4f178a2a077278ac0f902753c4e088810b00553c46105825c87830e341e04f0f871a145c1e04f0d832e145c0ef4f0b8d8e197e389865e8dff1c4c37f4f098e461b12373c51703b9002e005800109b6151c1cc86ff0e261b1a36ec7310dcd193632686dc8dd3192c3744f078d961bc433f4f05866a3bea376c6c50e461bb2310c6070c413c0e10582589e0314342e84eff8e5e1c9277ec19903360c9277dc20b04613be61f8849c9def0c3412c4ee586863b9277ac1a7067208aa779c6b90d431ca43504ef1871e0e4424e4eef871a143c776c07d07793bae1378ee984160ce41924ee78b160dbc30687270d713b9613682b68deb19e435fc7210d05193e32786be8c7b18f437a84bc8d271c2c34946918e621a42771c0f900553b8620c84368e4f1ca43934edf8d6e19be398866e9dbb1cd433bc6f30ced1cbe398872e86ef0dcc1bac72f0e621ada180c37706020dd276dc3ef07f93b662a183210939) (q (ReplayFast.packedGroup 6 0x3466e58005078636dc06886619bb20f3c1e38bf51b8607fc31fc049013512d63908660889f1c4c38240d1871200141e18da501a207fc36b809b1a1a00b40218c6b089e13dc28585050a0e36546ee8de1047a12d431f8d3c8d8b088426d8fca8c7f03bc7e98cbf055a10347e644b583260e2403480f70562072434287230c7e3e5c7f6444f800a0f0c29884d709ca376c11086c50d961bc438085470a6a3f22068cbf5000a0f246e1842d1a1a03442858d951b4a079c0a38d3d09ee017c0c985051bba08f40e286870e26199427483c3096a013c635844f02d205d465f809f01a9113e00283c31b4a2fd41e48dc309d203442858d95085a34340a38d3d096a004c2648ad1159e04f4227801107160e9c1fa8452896b079c25a40d19b4a2fd438b800507860f246e184e90a6207d46ca81e100be12d40278c6b01e600446ca8da502ea3e2c156855d0d061c8434b80d101d112d6281838b00be2b4456783a90846114c1fc83f718d6376c11084b5197e08ec7e28fd19eba09a225ac1751fa21a0c3908697014e03a411a826888a7114c25a849c9fa3140c0c9855d038a0ab411a813b1f8f00840744717800a0f246e1842d1a1a051c69e46d7808a026a367c55f0d1a1ad438446c589d2370c26b803f07391aae0ba813c8a4f1cc4355830681a308d47e88fff04d10016068800500f232fc0398bf500fa34f403f8d9500ae007c7ec8da507c214240f38fc70cae1bc43458fc50a02050c6f042fb8a4e1352002c0d100ae372c6db800500de01c469e8d9505f6140c2ed86050be617f46ec8de11bbe11047dc857d05621c5a17dc0711b2a01b465f8da50476015c0378d3d0a06064c0ff83890d9e376422083b30da21b5c39186f10d8a1a2c0e482ad05620bec6f085071fc2370c0a48d0d0532377c7d3803b01e231aa367c0711b2a01b465f8da50476015c0378d3d0a06064c0ff80f118d60a2468686cf1ff6072415682fd0706378a144c0f7006e3ff2002c0d11b960a246ca850317ea36dc80380051b4916ae2be85dd0b5d001603a8cbf00ae079c7e286830e42194404785ab000a3762804cddd0a6a376a7e2c19303ce3f12803cbf51a7a052c6ec85ab0512372c6ca80571fb6023c28183890cb2195c35a86f10db21a2c1d981250ab90a265fa807b1a7a0a247ec4533881a3fdc801428980ee32fc03d8d3d1b6e07d42858dcb00ae00742d58605028e34341448389059237842998f9e85130e245688acf05f60bf40ec828905220d64192824d1bba400c299c6d10e461b143678532a00713ec20683b087370e3480140d181a22fd41cd9005871a1424801c3e3077940060cb86e69f9b064c07880ef18d632fc04f823b00c607247dacf9101b10e6e7e6839a9f630cd41154fab8b7e11921cdcdcb01a22fd46db81ff1f6a34f40ef8d9507360fac1f48dd91b8603c4635803b1f610e6e7da8d3d03be36540ff809b0092370c01681ff0a0601ac0c98fd301de0ab46d28cbf04760724346839b0d6a135c36c85311ee214147d54fb583fe0e240348fb507d60fa46ec8dc30292110468680f118d600ec0778da5197e027c8018d950a063ff411d83b302364004369500380d20e245688acf032e142c0ee81db05920b0415e82351bc23e7c36886d30e461c4c36286651f4e03646ef840d0532377417f824d06fe0c927dac06903fe0e2404d8015005a012402280431b86343463580f701de369465f8ffd1b2a142c0ee85310592135c6f08fb51f3d3ec6281806b03260e240778da5197e027c11d900305fa060c09d813f01ea10f400683b31f62191a801c50303260ab416581c91bc21a347d88fb8a0031c4c33280d49fff08846ed4fd39fa63e2a7fec50300d6064c1c4809f04763e5c32386450c7e1ad437887230db21a2c33183b3039204ac06a4ffb87121a1439186c50a6610b401d8dc29ff30ec47fbc0d91feb3e3c3694ff38926123422f4ff18636095a7f7c4d50426158c12e4fed81de32fa7aecf5d0d053f861f48fe09fd70b2c0a04fa18716013c7d047178dae1c5c2d746cf885a10bc3678dc29fd31164165813e9fcf0a6417f4fe585960bf27eec2ff05fa0d847e7c29105120c927e5c5350a8d3e36284838d07c23e327e0c4cd099e00aa7d7cfaf0dad3efe1c684e5009e0f747d0c3fb07513cee1fc849c87370e2434287230d8a0e6a25ac4a9091103460688fcd096a3f7425a81e109ae142c2988db71e7634f47d08dc309b63f446ed4fa187ca3f6225acfcd09691b3e26f8dde89b316c426a42d180be3ee2167c2cf05a20c9225acfd11bb6136c6e1838b096a14247e544b59bb6136c6e184d91bbe372c25a850b0a0e365421586ce896b017c6ed84db1b8613646ef842b1bb23e8432c86b50db23ee46f0857f09693e86047814b029a00b47d08db71a7a34340b082991f0912d625a84b10cb2195c35a86f10db21a2c1d98fc1087a11047e78d9481a33efc0684fdf8e461bdc25e47178de21c5a7ebc19703b93efe7ee8fd71fbe3efa7f1c50907ba3f8627485309fbf20447ebcdcb03c236dc7eb8fdd9b2a3f6e0f38da49faf017c1c481970a163cec0ee8d3d059237847cf86d10e461b147eb8fd9829637627ebc3890b56051c2998d0c9f9b3f346db4fd5859207727e9c18305f903460688fd18aee378a7e7c5d505aa34f2068c0d1102237647e78d9500ba) (ReplayFast.packedGroup 6 0x1bc7e18013005a01240218dc9027a05040b482ad1f92036c0c18dc7197632dc8058f67196a40242818cc50a0a403c65c8f99198e137c1cc86c30d7e07241328942a01f071c342900d9e120e5a805c1df1971402665a90079ee23f6e7ed86d29b8f10240328fd9200e32fc28581db046a03743318f8f1e121b4c1d884b109fe0e646e3500780ca10246308d91013e035c801c6631f1e3c243698fd5873212c41d840db9f923f0c009806f027a05a40a08dc90776010c024802d000a32f46348dc1013e368c7ea850b03b608d41cb86c30d8e12d432f80db015e102c1108dd11fff15c46e74fd59b4632f4634809f055a364c6da806304760b2c06a8dd51f1e14047ea4dc980de0eec7e18049000a1cc47da80051bae0f146e44ffd8bf610e27fdccbd078a32ea7f6c6c71fb71abc2084fd980ca3e843698f8f01ae037404f823b18c53f5634381c89f9302547e1c06f000a0eec04d81e103ee07fc6cf8d8f197236d42818063047610247e14fc58d6e0dc27e1c1c50d0e3e3c06c809f01e231924a1cc55196e15c41178cc30442250a7ddc18d09113ed625685ff09113ebe7d784890bfe375a7d7c4ad1bad3ea6204823b013e140c76c4fa38a0608ec6d2cda51ee13e7e27683a89f2300dc3204f5986be0b62059c0b300553c6e7d0850304763692662c409080e331276cc0d91f2207126d2c6d90d1a0712568c51103b51cc63988dcd078a3712398c3d107963702394cfb503911c8e156813e8d9f14d436747218a2e0efa38ec5011eb11c560368f1e8e2713ec568470b87ca18fa383c1971e351be63058ed88de701ec6d246f180ba3f12371c38b1f451ad61c48f9e851f03ec14741a5832206920d1c19103450e561c38394872f0e1c1cb439d870e0e720e4c1930391070e0c981c287670e241d941c5832607121d7c389075d0ed61c483b48cdb1bcc33646478d6a191a333c6b50ccd196635a86588c8b1bc432246db8e161b6a351c71d0d45190e39486428d4b1cc435246b18e0e1c52357c7130dc51976391865c8c771c8431d44bd8df212f2183c6b1060d1ab635783068c871ab4183400d8c86003231dc63b00191916322800c8c8f191c0064fa18a0601ac20483b09f1b143c1dc4f8380ca400a2aec06b0ab90b461e782d085570e341554f79832a3e0a7bac6091ee9068626e81a09ee301ac7b84f3f871e3cfa080c15d0201161630485848c3f181c30f46238c0e188a312c6070c49076e0cb81da83b3065c0ec43f5871e0fd20b3c15902cd06ee0ca81ba837306540dc41b5832a06d20dbc195036d150e3058542877f0e341df4279833609e20d9c195036505f60ad817c87530e2c1d44cbf80f632fa567c513159d077e03d81de9e8f0d8c7a34f4b8c0e3d2a786c07f1e193c9e1c58f269ecf01940358cb49e2f0c6c18a82d89ddb106422f4467853a119a775c4b50d85378e06f802a8bd712cc2af4233859617aa117c22f061a08ca6f0c3df1e3d377e0398f1e9bbb027c06c4ddb8a1e3c7a6eccfb307610b4e1698dcb82ee04ea6e1c4ed1f41094e1af8eea83bb07cc03881971ece1444126825303b9369607c8da49b6f01c40f984528d1b1ad43464da585aa05026cac3f1080107760ee82bd857a0c9269ec04907ce0b7a686c4a31e7932fe0cb82d51e2d31ae0cb82c90a2a0762229c19708a5050e28981428dcf0e243734bf58326090c0e241c78326071a568c1932006090c7e1470980f6065c16a8f788def058408b4657832e195a373c441076519960c98fa88caf0b1c37344538a2a3f521dec6f10cae023a068c07f1e1d00160688509071a00141e18453077a2fd2229c4531fb60344284838d000a0f0c37b866508a60ac43848de08d3b195c13486f10d391c1603e8f8c8ccb0344284838d000a0f0c3328dd902961bde7768d3c8ccb114c0c9805d15a2378428081c70d0a1c8c37b80d10e0a01f469e81471a1a10bc2168ddf1b8615f426f83870cc92b4600283c301a214245678d3d0e131c247ec4acf871a01f422e83be8e130344284838d0e120012229c0d10a120e3400283c308a636521dec07307791c261e181428e0b034400286fd87863c82229c07f077903466e580d100ae114c2ed86fd17ea01bc038806d1a7a365465f81930a0636dc30285f30bfa37646f08ddf08820ac42be85af0e2a1c1c34481c90476369237ec4531b9600141e78fbb1bb1114e06880571b960e242298bf500de01c40368d3d1b2a32fc0c985030dfa14142838ddd1bc2090c206844505623eba37ecda508a62fd46db80051b9607fc1e1853109ca376c068806d197e01c46ca806f1a7a015c7e4823b0a06064c1c4840d0dfa1c1438487130d6a1b4c3438667076a072409580dc8dfb1034341c5350abd199625e8de30aea15dc804445381a2015c007801f1b9600141e18ad1159e0f3c1e48dd91b8613a421683a91a1a108c34184f70a1614146ca8ddd032636940f3823d028e071469e868700ea1c4c65f8665081a036404f8c6b07f2114a341cdcb000a0f246e183cf1bb2034400f800f09d20f0c21183a9085a343402b8ad1159e14c40f08db703ea36946ca8503028e34f403a8cbf04763f1434187210d2e09a422983f907ee3ffc63546618e461bf2068cdcb000a0f0c0688db70c0a19827d7c1c91f5e0ed27e6c0491f2f07dc04d471789be163a365c1690279))) (q (q (ReplayFast.packedGroup 6 0xdfc17f468f80ca102404f803b01b21a3c7c784410da60eba27cc0651a72319c7fa83ae89771c8c07a8065000a102406b81f700e203c428581db046a036c1f583c309f210247ed84ba8e4703d400280d703ee01c4078850b03b608d406d83c303be31940328409204913e66f38c6d1f06027c7fb40f581ae01c407880db07d20f8c1e180051b8231a407a84f90e4503d61f483e31b8203c463483c301ea13e66d18d0b1ffd03d60fb807101e231a4002809f0a16076c11a8dd101ea34ec030901c81eb07dc0788c69007632fc6ea84f91b46104437086df1e121c0c07a83989a7337142208d389b230d5c1c24d43807612ce20886e10dbe3c247aa8fd481eb12cc07a4d3380ca3e0c11f8ff6998709bc1504cb584ee3dd2633cd3918ce01846ee4c6184261352391cf0f202512ee0328f83075e11046a140f5847e157a06ec0d700e23c3a06bc0d7196a001406d83e3197a0f0c8038cc50aea332a06bc0db01ba035c1f58d9681af001406e8cc300ca102406d83c301ae34cc220902681af0f0c03780f107d2318403284091b2200ec06b83970976376206eccc300ca036c1e180051f421b64346850301ea08ec0e484090da63e3c06e81211986019406d83c3000a3e8436c868d0a0603d411d84090da63e3c06c809f0e46374a07accc3000a036c1e180f51a6a0fa46d080f11f421b440c9806508120e247ec8c63013e00ec08d864081eb3e84368819300ca10241c4806f01e23f646318169013e3dec09e8d0701ea3e42391c72301b9330e06d8cc307c6364a685c4db013e00ec1108cc7815e3c2c1cc4cc3800a036c66183e3202615d46eb4cc3800a036c1f18da30786252c0788c68929708ec03190248e4705a439181c88dcb0d8c19246cb80de3dea333c50f078107ce14c843281af0e1c04f80d70d860e5a06bc4b50c76035c07a86ca823f018c78d40db81b6199c08f80710e421b946568cbd00d207cc04d802d0092011465d850b19863e6c65c8cc71b6e137c664839d1f661ad20f9c1f319711b9608f80710e42199c06d800503ee142c04d81db005a01240218045046a1a3c37284091a1605247d78dcc8dcb001406d8667023e01c439081f7013600b402480430a16076c11a868f008a24443728cc31b661814298848909ca0634117894b04ce26f26d9c061046a36cc6328d09813e036477583969987142c0fb8cc31f3210ea661cd09029236e2372c0611b42318c7db809f1f3603646d6866309be3c241ce468f9a7634e462d840900ca027c336d00301b104a60868100823f199c06d80052022047c6568cb5197a32dc0948cc50a0a40640788c55197219b466086051fc215c4661822f080a08844a4466d8a06019c22083b30da607ae35784168253047c8088cbd0cce4024002411f8cce036c04180051f461b941c4840900ca04a4699891101e2318404f81eb0d1e19b481680d70cc63e3c36983b1075e12ec220811f0c8200dc0ab502d80ca102409190279fb60eba094c6e5000a102406d86671f463e8436886d90d1a409c0788fd9205a275c281819300ca0e2422281290256072411d80cf18c636bc320902b007613a46d0502d800a036c33386e50812409c0788fd91f421b64346850300ca04840e4823b1b3d409e7d086d31f1e01942048d350476036404f8dd381e2316a372c00501b6199c7d190111a76364c6d18061032608ec81390130a0a3ebc0788c69013e36d47cc8dd30dca37041c3803b1f4e1b0c25a863b02360352813d0111b26368c11d80db1a760184002866701e231a4812c09f203b036425a86df08213e8e0f081ff203a10246c780651f46367a80ec1ff202236d27fdc12507653f3604f8d3e9f6f369c0a48d069f2f244c09188a68e6308ec0e24667800a199c3988cb500e21c847e68ffa8e63036c3338cad0e6200140339011197a3fec28184e91f6e3e5c302902b1fc233242828445198a0ed47b18412a03307fc65c46678e62036c002901900e21c840fb850b0136076c0248043046a40740308fb51bae0f142048c67013e199a80cc73101b600148088fb71f6a03c46a380611f5e0f1420490190c0a12240c682ff05fa0ab48128c671b42027c6c887298a0608ec394502584de10ac274842d20560aa418482e0a033363c00287312022036c7da80f11a8e3ebc813800508120e247da842d1b62064c030823b18ca342404f80f7006e003600680d88ccf199c06c500f80923f0e27483a89f6f07fc7cbc7311f6a36fa69fc23b1db11cc600287311a7e330480883cb19791cc639880491bd301c47cb4d3f800a1cc406d8fc3202234fc27481ff00c203c4812900f013e40ac37283cb0812365c6f485030476111406c8ff507691b96274902b00c237346c9823b0dca375480c82b103921a1c3448f8f0d6203640a490131a16141421885311ba6176c7db502b8a0e17cc29846e589ee140429885f31ba9199e20986670dc93f0e00290111f8540a64b1812b12f1409e6da83c51b6540966d383cb1b45408e4c2812b12c9408613a8100a03f12c41cc501d9a760f1469c400d9f1e003280dc49307fd406622084431ba9405e35786c68e634044398501598b611046365013881610246e8501180e60eea807cc69079631b27e4c4a702f93f0e6da83cb1b7134fe69f83cb1a7537261f880aa9b8f2b2c566849c92870c6c17040db800a) (ReplayFast.packedGroup 6 0x1a5281fc1cb04b140f61368282a0770c1410b8282a07318a42b48f38a06f074c7be50358aa240ce2a584d4a0630d2430840b5817a02d4015502f834e0802816c48d0801409e2d0811905b940962498400856b06f415a501d869a04ac2d48173056e40663548672a02b01dc12e50138c9e1c7a805c5a50c2140260698172a00b1064230500380ee00aa7ffc553018a08c27fbc3550c223fd676e81709fb7144c1dc4fd98ab6184a7eac31504593f362f08fc78c961cca212c42509393ede1d684489f5316b43084f3f869e169c3084ee38a160762769c4f303693b3e32585e49d970fd424e4ec580a206ca75bc1190b420b6a751c1cb04ad353e27581b497bf01f41dd40679a9e019c035806917bd019e6a78c0300ce2f8a6a7c05b00ba017c6a74e8389c6364a72ec4eb1c47011c0db4ded87c640426f1c0751dc5376628181c49b7319ec6c9427981f609e26d9c0751f8e0512355c0750d5516be196826d0b5d360e03c8dda877b0ef434540dd80ee0372698c03107aa0e6267ec04d036d32ee7d98f70995b01447db4c5189c619b25dac04d01e52ece03d82c71fad116e22d83c0814b029479f403f807e15d4769468f8d3609a2228c059011d11360f6865687cf1144226849c807f00fc628868f1d6e32ec767868f1d6e39741f38bb31c4613e47624bb39a623a8c767868f1d6e13ec01f8c5119fa0f9c5da8bb300ee316c6f680331959316e02a8c5a9a633b3c3478eb709f600fc62883e7006a32b67b084071d891a3e01f8c510d1e016c02e8cad1b051a3e6ec8cfd1d8a01e401f8c510d1e34c401a8f2b1d451a3e01f8c5107ae0f4c3478eca9a6339747678cfd00f20f9c01f8c51011e194c3288f090d7e19947118d3100a2014c6f68f911d4534c65da8bb31e420f747518f911bda316e0f88c5a8ccb13f43324cfd9cba0f9c767803f18a233f402c8e831f9a34c435f8fa91c4607d46d98ec51bc6023c20886af0ca936ce2058ec49a633a0c7e6803f18a201641f38651011e00fc6288db31d6e36e46988fd51d4610b476583d71d893f5601f8c5107a63b127e6c03f18a200b401980311bda34c47dbc1fb09d63ebe14a81b89f5313f43784fa380fa3c827c8c4e30731329e27d802f194d3c6e1f785429e1709bc16d4eeb87323b463668659011d378e01f8c5107860f4c1e683d71d463adc7658fe300fe11ec1dd4ddd8a120f747cc4dd99b7234c26eac4fd00ba090c6e9c08f1ba33da40e24dc589f6329e2038f6087cf329c01f8c511cba079c0f48e231d0637b40ef805107ce360a6e0c5090c0a0f842984db9807e31440a3814d1b061c147654db787ba0ea2653c03f18a2329c6f681e91cb936ce01f8c5119770f347624ca7807e31447418ca71c46079c72e4ca783c200fc62884eb03be06e46c1829507cf051c698403f81e236cc7628ca7007e0f9c65d8db707d6026a6dbc3e7194e397402480471bda08bc6db4cbb9cba015c039807100da3adc7118fa919f90f9e72e8ca7007e3a0c65d804907ce026c02b807300e201b475b8e2319fa10240f1809f1bda1ca42758605055a14c417e8505070615e265dce5d194e32ec6c18ea3070e00ec6dc80ef19fa027c0308dc100e601c475b8e23078a252e204894a9b8332ec6c18ca71cba1b5c04d8d31008e03dc6f68191043a18ec32dc65b015d36e61f5803e997700fc1f58ca7007e36cc69e8e5d05be011c6f6822f197636de10e840511d936ce0ff8e829b4b018c7e64d93807208747a84d3b87d6011c0fe82de9a7313cc0dc4d0b808e026a664c3391df500fe52d803e929b0314202472380e2026a01fceb71d9600fc1e58ec4807f253476287231bda07f402384eb0372332401f8eb7032a03c42048065067239746538231013e0c6c1078d331d9e14142988d431d460e2c26a859b1ee933263918ded198f011c0fe8c6789d606da01fcec51d6e026404987231bda011c5da8bb318b613ac71181b91d060fa475183c30e4637b40fc82951da234c426f803f07321b0c7aa8fa1129b03bc67e472381de3b1472e894d1b0632ec67e8cc700de0fa4633840908161c8c75b4c6787d201bc7658e5d1e423adc1e5811f18ce24424a6c0f1198e067472e8ca7045e08746648ec5129a01cc0248cbd1d05253608c8ecb1d6e119422083cb129933261f48cc79d4601042718ecb1cba03bc0788cfd1d8a329c1e8821d013e331a65ec1ff013532ee0f18cad9c46077c7414ca988820f2c1d94c6783ee388a62dc50b09d63f5c0ed81b904a606da62cc4f50371315618a823095a313d40db4a5b80e64012391cddb1d9d1b9e0398f208d1f10b4751466d80820e622d7c2050696190c35382b689f3140c035823d080e36920eec03f072d03d607c8de31ef5037612a8ad081b701a437340d781ea035c06d83c3000a037465e84f9195a01a404c85af198211043368db719921ad436a86ef03ba33140788c551a860fa465d41dd94b629640ee814919520a441bf82ff0bb611d2336c0f5197116be1f580da89f303d480580d6897715f47d385af0d621b2207ac0d703ee01c4078850b03b608d406d83e907c60fac1e1800501ea10240328723097613e43478c6d013e00ec336468f80e207dc28581db046a03c420484f900ca1a3c80a8c5b146e28e41d786d10da63c247c780d90292000c62c8fa718de31942fe829903ba)) (q (ReplayFast.packedGroup 6 0x8c437d8491092e42145638b3916ba13ac22684531e1e370423147018e023c941cc46fb89f60e2411085350a1637745618b3909d6136c36284d50df61eb42bd863c9bbb142c18e849703be114c6ee84eb210713547aed06f0b09377624883ab092e11a454c8adf088a25424aac05512a922c600581e106420c5c067825904ba124424d84970df2201400a8017061e08c418e88b11eba27ec1109083141a142c27481df08a613544ff8a290b0a3e646ee83e5142a118450c8445080e255a841cf5d13f60c844028317019e0974458802d210a28427aec321062e033c53dc0ef04b922c60778a2480170c840678235100a0c3c118800b005a22c453d89fb0092011c5229071146e136c7ae4a7b844209a434c86611e461b140d08a7b00aa01245004a7b9422011c56348b18936294451282210092100c458400b86420c5c0678259046a2014016800b20e229ec26e8f5d9ea223b6347867c80170c8418b80cf04b20974402830f0462126c0ae815f1e5e100c028815f02ba3cbc11a802d02b6002c4768f5d2106088413486990cc21b145428147154a2ce41638f8aa10729141e4908a9ebb057c0ae8f2f011e194c32a8f090d3609a41108a35948a136c1cc48ed94a2088447681ed1699002e0af815d1e5e3d7402d805f02be0574797815b2106002c09d8a35058e2cf251ac05b00161134847400b8a6a28d40058aa4a11f14d45208b3900170884005508380b6017c5c28ab1089a2d327aec05f0786422c8418f5d1709422e1e18f5d148d420e11082690d3219843628b5d1ebb145c1554a7ba0e228dc56c82690d3219843628ac712ab014c53d894f82ba056c0a38ac315320b1c09d40cf900a0c3c1908231129e41c4067908312aa280483c908b1eba2aea845c94f2106255483c830f064208c440280cf20e2422c0fa8ac2a11b014c53d508b82be056c472823f01d229624aad083129e255483cc1e1210e41f24aad079061e0c841188805129e033c29a907112a941e6841830f064208c4402894f019e41c40168a3713f613740f48f510cf21afc83c908b14760174332508b83ea2902844ca31028e28d283cc30f064208c40af815b20f22392841c49b100a0124201830f064208c44a7907110ad255626e81a10cfa1bfc2a34933847e09a2458c09511d9215e0ac8856819f41c424d8ad91162033c5128049080623b40f18954819f294401681e9034219f432f8a510936033a458ca51005a126c0f081a10cfa197c067c4010936124424b815f02b624cc45880af019e42060748f28929f0c3c1908231093605740ac815f1e5e100c4a78a510442215a4aad0871605253e24d815f02ba3cbc2018805008e0c3c19082310a6a420c4a789fb12aa421c51d495583ce42024a7c15f02b60884499894f01d241d24a7c93309220c5c0ed85150c4e25542ad894ea10f142c0ed5083808e057c0ae8f2f005a07848418221210a28448438aef1ebb08f427e805d04d23d740e2508782be057479781ed1671421626d86c50e020e76792839ca107078429a804713f642040f88a3aa103057c0ad823d09fa01740e28687089e157c0748a2f0816292283cc23f01d228ba838d07920e2293283cc21d04422b5283ad075047e08ec58150758936124424b8a5d047a3ca2839c15f02b603a2402c30f064208c424d9073164a28f44028401157e088c3d84805947a2c9418783210462126c0ae815f032a3cbc83c802b08062c540f0838d09b600ec58c9081100a0e6404c86cd1412196483a5081879207f4504507982ba057c8405073a0f20c3c1908231093605740af9073043e088451b81951e5e00ac2018a45071a131452381b714920f1429688049ba7057c0ad80e9046a374a840c1b7032a13140155073861e0c8411890730936100c3d8507b868e0dc23d8c15d02be1ebc3d8802aa0e70c3c190823120e605740af838b1e5e00ac83d907f0a5a1e1a83fc3e920fb41f40f181e9140941f655d81e7140141ee0af815d071600ac263849b20f941e61878321046241cc24d815d02be293457f9079005606542638ad5043a078c3c3907b16d214b483ec401075141ee18783210462065456a8a4d043a126c1c984030f5d41e61878321046241cc57f8a4d02be056c1c5838d16d22e0401d850300d641ec56a821d09c6078c7a890790cf141ee57f838d170201ac281838b16d200ec262815f02b606dc0f081fd14420f24047865120f31afc3989077838a3e545395073893605740af819700560e2c262840320e6293483b8ad5036e07b45a45077843a1ec283ac05f011d41ce24d838b080641cc24d838b0806087c3d85073898a41cc11087b0a0e728dc0db81ed14811e8e0ae815f0f461e840155071843e28da0b6c12302d941be14b81b4a0db15242a784d4a0d71aa435d5069825e04d40155067883211a2832c41908f210d2831c21104b941861f686eb8a120f02326c64d0dd5417e249848d08c541761e283d3183d416e0e5825aa0b314e41fa50578b72097e251862284b7097c18a825aa09f15a482750558396414e78b8258a0a313ac0dd504f86ce1892826c4210201411e1aa85ad208d412e1aa8612a0930cb40cf82868d83169c13686c10c21085e10b8280a08f04ac822c615203b3b740b94f1d81a6407234ac0cd1e39091e34a8246a08713bc0da50418c861a9c15946958cee) (ReplayFast.packedGroup 6 0x2962554cca7005e05740af8f2f0ae240345b6467f83ba19fc02f805d00b62bcc55481df167919fe0f6821d005e077404781e70cfe2bcc5658ddd967a077c6568a879552051c543467f83da078410e800902ba057c6ee84110dbe3d541d884fb0cfe3cbc783c57115b137760f681e703c208740ae815f080e102433f8f2f15762b6483c825514b119fe0f6821d03ba002424d83ff0ae219fc4bacad9169a32b4548467f842a051c0a6867f07da05740ad84790ae204f4558467f820615c433f8ba68caf0f4c7838f5e83bb002427281dd0922125c795897503ea195c6e0845308c641841dd4a4b94962d941e98b9294970f541eb8b6092eb00242bb8b58926305640ad818e8dfb15dc51541dd8dfa00242b88a4b03ba28144fd81ed06420574187831702be0964512823d12ea3cbc1ee822b14020874498497589360ffc47c852d12e9292e0ee800909ca07b40ae849702be078483e8a0d1e5e32b46e0843483bb002427281ed03ba07840f3907d15d632b46e08a7d029a2bea0eec1ed0012077451d805d1496377483b808f0ca21afc3328f698ae229426eeca4b03ba28ec02e81ed02ba057c79783dd1bba3f04528808f1ed21992525c1dd14920f4c1eb8a45149610b4382908883bb1bf40ee5097828e2ac284acaf707a62bba847cb9b07a62db20eec1ed00123cac2b8802f071a05740af908f032a00ac028909500ba023c32986511e121afc3328b6d03ba2a4284ad08f02be05741c6819500560144849ca7d028e053454d870515f5423e017908f15de2aec848ce831e0f3c1c7c8508f805e017404786530ca23c8c35f866515b23a0c5b65085957608744a4508394762c0c5798bb314b941ce12c9072a0ef00bc01a8a449e9b07a456140af9e9a02ba838c1f514193fbe17382a49f8300cc0178a369ebf07a47414f5d80be3d7c1684ddd9b0603ca49dc93b1bb7051c5524bb3813e10346994baf80ca3fe2596c05f076514de29b8f6a94ff05740ac849703e6045a49dc15d02b6115c09e4881835a08aa42bc4ad0706063a402c15d02be3f0238ac25901d119fe272849708723e6c2fdc4c90aad0e76047900d0ca507b600481b58aee2cd20d8c3e50c0a14c20d5c50b0a610026402800903562c540d8805500a628f45928abf044629fc18783210462126c18e840108562cb4154827f127506c60248a0900a606c453f41ab801228f45928805061e0c84118849b0726136c20185fb04462afc0238051141229fc0d581b1829a2c820d5c051008e28241c9802d092e06ac0d883990d861afc0f681b509e610e20f6c05114fe011c504815d02b607840a38a9d16223e2c09e81ed055a115c573855d163106c61e183c9073906ae0238a0900a20c3c18e81ab03621c541e48b190a12370433f82a48e2b0564440805114fe011c504815d02b2056c0a38a9d16223e2c09e82e308fa063a33fc3c307aa3e6c59045fb89360e4c201830f064208c442b439d9e422c620d2c1a5019f0e7433f4009900a0c3c1908231093600246ee840316d2033c510804720e217ec04b8b81172e0f144a445fb801220140678a210bf6025c6ed45fb801220140678a21008e2b546ee8b69149a17ec0168f5c8bf70c8418b81e103c62bfc28581db07c61c5412e40cf80120c3c1908231100a37745b48a4d005a005400b908315aa01445b4908315aa033c2fd83c307923c845c040cf89d6126c190831703c2079c57f8b490a16076c06784d50a8603747f745fb96d2420c56a84eb151e421432986511e121afc7d38baf176617ec5c0907715fe07c48378b48a0ef057c0ad85030de241da2fdc4eb0a121a6c2fd83e10a62422e0fd8b489767017c02e805b17022bfc557850903e22ecc5a45085829a051c0478ba3155e017c3828b80a10707a4741867f1f3a420c5c0805f0792023a841c1e91ebb3a0c33f8f250dfa3e426eec02d00aa0124029907115aa288454781e91bba05345d1802d028e2abc3828b8100be023c1e68b969bbb07a43298f231ea213845d7842b029a2e8a3d6c049008a10d2005c09f015d002618783210462201400580090f5a28d62ba8a2a8f5b1eb424d80490806088442b47ad93f60124022850511621a6c1f58f9b03fe290234dc4970869002600580090f5a291c287880502ba057c34d8f2f00a23c7c83283c08d3700240418805005a41c451b84dd03d21a6c6ee47ad8012002c4028f5d0a0a1eb451a83cd149128d6016805f011e194c7848f23146a28dc26e8ddc946b00b40ae815f1e5e28d23d6c805002a005c187832104620c5c0f081e703d228ec51b87ad03b613ac2688fee9ebb00b452483cd1b7137768388f51146d36e602f815f02b603a412a8a3b03ce140c6e9469b8cfa1a6c134823520e603ca37dc3a31291002600588050df607a426e8d930cfa197c110802d015e00246dc83c3010603cc6c18575173e0f345c7495592aa2de41eb8b7c92ab0f341e78b928df7002c110830f064208c424d815d02be1bec797840310ad22c624b84388df715d4571444d810603ca067c31d092e114c7ae400b900a005400b830f064208c424d8491062e0c7424b86f9019e096400581e1116207a43d6844d15b21bec5a647ad863a125c51b8a410df713ac28584532105113624d88050922125c37c8321062e033c12c800b03c222c40f48955080600b400a8017061e)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c40289548f8f20542b880b100ee01e4036865f00ea03343e3857712f9268658e8b9b0cca2bda4bec1590922056c0c78975890212ba4b1c5771171233646681e715ee101c57948cd963a101c58c48b9966a079c58648a7825625d23e3c49106420c5c12c831d092e056c2728577205618941708469114e1f1c48288cd1172258c4bc902912eb16b455a48cd82b6156c4de88cd13ae2684132812b1539241659481e71605229e47b88a71222246448289130ab6411a4b3cf43129f3b7c1b8494991f224d62058409170923e624d8491092e29bc794840714d52056058881500e203ca40ac0f3092220544988577095d2056058806f062e0c74049880589ca181481582e105f91f2e20488fa8adf3d1c2b747c792fa27041328ae7037e26a233fcf3f1dba3d1232fc0b1001e282432f89fd00ee0c3c19086fd0462015c51089fb044228d45028a0906420c5c5128259047a19fc0f087b08f6b15c451247b1847a3f4433247158562259a33fcc6720fa239232fc0cd01e517ae0a48a7c83db010484840b18cbe02c40f68321062e07dc2858a7b03b507b638a81ed00121ed418b832104ae05643a081ed062e0c8412b85eb0f9602c424d815d02be1f241ff87c70cfe0f0c015849b0922125c3d88f2110091f260ae815f0716012401547c783da1f1c18b832104ae17ac18787cb045602c424d815d0922125c0af83ff0cfe00ac3e4881507c620164028af2902b126c24884971e424214402c1e31b8d1f2604b809511ed1f1e18b832104ae17ac3e580b103da291c51d8a2f146e078c11d838d02ba057c3d8880500563c7c04c87888f63126c02483ff012a23e22f5c7cb0bd602c40f6832102ba0c5c0af87c70e2a095c3d88a3b145e28dc0f18409047623ec3e4809500551ec618b83210e2a095c24d87c7061e1f2c11585eb016207b40048935129e0ffc3d88815043a025c4a4481595763d9c52c85030812027c11d8ff88f6305740af802b0f6225d440a494f862e0c8412b893502ba057c024802b0f6a253a4bac21d081229624a7c7c3013241fc3c4493582ba057c1e28935009200ac2b890750f421f2410e8cc4926b2b1c5338aef043a102411d893492670c8418b90728f8f1c54190800909360e2c1ff81ed062e1f1a3e5c0b103da002424d832102ba0c5c0af81951e5e011c1ff802b0e2a1f1e12b87c70f6b15c483a47a3881208ec3e5471581de02c233fc0b103da03bc1c68af306420c5c12b8a6b04761f1a2f5c0b102ba057c2f58b79071a19fc0ca8047005519fe57b8a49016207b4190830f062e08ac002821d03c603bc12b8a6f0476239404a87a28bd72bdc05881ed02ba125c0af85eb0cfe078c0028b411e5e1bee65681f9087119fe52481ed0012140c035815f02b603a4537809f1a7e10345cd8573173d17ae190831701de095a058c0b1001215dc5cf41dd9516051c55640b1801207b40ee815d02be02c44fd867f14023cbc5088571142a0f1401d815f02b6289420384fb17663d7c4fe86e10dbe03a47848703046a17ac1cc467f83da02c44fd81dd142a0024190830f0922125c0ce821d045619fc0f0907d141a077c22989ff08d228a4222857112ae101c512467f81620c3c190819d045627ec0f6821d03ba285418b815f02b6197c512840711de41c438a80f28cbf15c400440b1801207b40ee849b02ba124424b815f0cbe0f341e98a4716ba3cbc6e381e9043a02c433f86b58ae22e1233fc15f02b624cc1348f9514d502c601780b10d31197e0f6800903ba05740af865f148e017c33f81e9146e3cbc83b8a450ae212cc2038a508cff017c0f6815d02be19fc51b8f2f20ee291404786530caa3c2435783991ebe12c45288f61081236e4517467f80be0024019808f0caa1abc7af8f688cbf07b40ee8009005e197c0f486570cfe2d742b88ca716d919fe33f865f061e0c840ce822b0d6a1bec3d846b587160c3c190819d0456126c0ae815f074e00ac7a487aa8cbf19fc0f681dd0012126c190815d061e124424b815f0cbe08ac6e386b503c241f47a6819703be114c54c846915be11143da8951129e00ac8468f528d6b329c783465f83da077424d815d02be3cbc1ff865f0d6a21360fd8b3c8d6b056442681e71bba2bca32fc67f005e197c36880b18cba02c232fc67f03da002402f815f02ba3cbc0178aa90cbe1ad44ba8b2d1ee20ec480f8aee965b101c204857109360c842488317092e057c0ad8259210125d6656805f02be057479781df0ae22cb46a1840712e92cb66ed8a848d6b32b4554805f02be057479786cd0cb2023c0f38b2d03be114c5c48aa50d6a2dc2596c15d02b629f40a3814d15362bec7f4813d161210f427f8b2c9713017c0ef84b3080e15c44bad09712e9197e02f815f02ba3cbc0178b391712079c5758bb90dc23cac363865f0016298c06e8b4d1ebf101c2084f2b82be0574797839716712ee6784865d0732002c2588a63076203742038b4c9713057c0ae8f2f073a2ce2554c05f03c207c40fd8aeb1f42140c6e98a628cff00bc0f6800903ba139410a821d0cfe194c32886551e123d543578f2b0ae22e240f081fb15522cf25c4c15f02ba3cbc5dc8411080e2cf45ae906f1f4e2e225dccb6d169a3e9c8378bb89e57126c24884971b8e2b0c02f8f2b03ea077c2298a990d6a2b7a795c05f20fa2aec7d085031ba6) (ReplayFast.packedGroup 6 0x20465ae83cd16c113b600780b109da204402e804b009e00b4007800903f2292c49d8a37011e194435f86650ae22a4251bc04f1496017401681f90012023c32986511e121afc3328a371a6215c45d34a37809a00242718f06927724ec54244ed946e28ec51e84ed08a7125c00780090922114a51ec00f016228dc004804b1476124424b8a8108a707d40ef857108a6118c7874a3b801e204251bc00f0162012c8494a3583ea370249dc14d12762d92517c195009a00aa510c05901da29aa4fdc3fb16c127060ac815f14ce29641fd8229019524167fd855c919b29647c18ad8917310347b047c780f203ca299caf7047629ba0fcc00903c2270414480b103f2197c29989fb00ee03ca299c8b90a0e14cc0f084e513820a24058800f0372015c0fc865f09220c5c24b85710be640ac2bb8453120a1f1c1e1862505c6174c1db8461119a06c451081e7147a2c6458e8d431629288651d8af715e6350c57748b9917214ce0fc81e113820a2432f80b100f601f403a8571011a241405880571442079c51e8a5f0486027c2998b189443420c573496385ce04fa45cc1e113820a240fc865f12c6142c4fd8a210cf622e2510c9630a1627040f084e5051202c400781b903f2197c4fd8297195a125c21b49fb95d6079c58849639382078414480b1001e319c27281b9003e07e432f8317063a27ec16d896306420c5c03b81d90ae209724fdc19509ca0c7424b82970b0a40ca144c04d051127060fc86fd138215dc57149c183d206d2229c321062e31ac80a8452937b41f45738abf03ca282234ec3fb019513b60a68b44851313bc11481b683f307e403788b083f30a244de81f903c213b41f5842d0dae01b403980f10bd62d045318aeb167a2ce41e2869c89db01140fc81e109da026c0368073168a2d045888a6315d62cf41e5869c89db024c458428989ca07e40f0830f09220c7424b84ed13820fac04d806d00e201cc078828908560a940dc89fb08f611a42838fe093f7035c58881e315d50a262f58a811682298c5758b3d14822ce41e28289154127060fc8aa1150205245a249bd80e222c249ac0eb0161215e121840d089b408c45d41f983c2125c22688b100e201bc54d8a9d03c62a6472e8cad03f2215c21c482587c60fac22f444d889a13b6007804301611136412811903c2124418b831d092e13b4458806d00e201cc2728935089a0fac302902b05c211a47dd82fc889b0464248849708c229fc22681e301ad24d62b884e500e601c4036897d012640aa458c0f1016113b641281e109da0fa404d44ed89da04640f0832109220c5c24b806d00e201cc12b83e90ae240ac23480d712fa078c83a8af714ba2bcc5848935116125f62488119092e11a418b832104ae2c7452f8b1915ce2ca45988935048622c62228984904b078427781b9036e08a441280b10126154c7cf485787d2154c8074825852a07e445845eb89360ffc058806d00e62c7452f8b1516321024517444d8bd62bea004c009172d07ae1e18398838b1bd47a8403f87920ec2004c03f001203c4526403f9442113401f8ad5164a07a40e28a7300b200cc04781eb0ca91e8e0ae815f032e01fc015467b82b2056c42b43db8cf63d4201fc009149a05740af8195009a00fc57f882507b63cbc0158b69071a2e040358503164a1e8c0758a21006a079c6e947a3801229340af804d02ba0f6c592819500560e345c0803f15fe0c8418b8a7304ae1e8a1edc3db155e25f459243db87b62e04412803f15fe04640e28a730d3a2c924bec3db1702209401f8aff00ea01bc5398a2103ce047a34ec321062e0334204823b0102095c049897687b7015c412803f15fe0024526804d093605640af807300f2288453983db16d20ff401a80cb042a2c9411d81e70d3a023a1edc07d155e01e453980731442209401f8aff06420c5c8458b2504ae08ec0f388f707b6052c5d14825904a2884226c3d307ae26f45b48ba3155e10b42264825904a0f0c0048a4d009a01cc5c083c516d207f463380c5201d20960048a4d009a06540ae815f1e5e00ac1c68b69078a2e0201fc03f00e201ec5578a21169232b4226c147151d00fe0e281f102be05740ca8009149a0134015838d170229cc2048b4908a600fc0ef838d1702124424b8469155e111441241c5801203b45264009815a113453989c113f625f4510800903ce2c92004c1c512fa28842268a73015a0024017805d011e19447aa86bf093602b4200815b00f201d45c08aaf1692140c2ae83b303f604ac45441c5889a29cc05681c513f72bfc03b80b0838b2b5451a8b69138225f451081e5038927064be8a21015a27ea0e2c97d14420174274802f089a29cc24d80ad0802023c32886bf1eaa07144e083a8838b056c1ee83e517022e8c281855d19520ecc0e282ad155e10f411a8db2946b25f4510802f0cae2c92500c1e5011d25f62268a73015a25f2226c0ad089a28845008409170201cc0044a0194022bfc066832102b20c5c59282570476218a517c3c501262752500c44d144202b40388008889b0334056844c93f7126c20083cd07a62e045b484e91b6e27060078008937b0f341eb8b810e0a2e8a0e1c24309fa102c76c4127832612d435f81c50386035425c81270c7525f60368008902b405c1cc480580ee03a23e3c815016201b432f807500ee01e418b831d0f8e)) (q (ReplayFast.packedGroup 6 0xd54308478b83963df2389c4a106c6188a385c3390dfb03040b346b58ad218a47a5469b861208b2347c12302dd1a1e77b83848cf70d7c751465f894e0da4311465586360c2c0d3822c8143096412e80a1200517ae2a982308a6715142bc44ed86ce15a431044d98b6e1362258c369094e3d2c311856509b1125e1b48fc885770fdc24e42b985760c0c15c445387d21b9a226c07103ee1c2a1fdc5070be214c21dec47308e2276a18ec15d02be28ba0fcc27f034506d60078f1e828701d4074405980120c8418b8059028606d432f8a09143a0ef44fe8a19096228547df8a1107a2114c502825704760c740fc8976863b102c3da41f980b206d450483bd13fa114c502823b062e0c8412b84b1142a0e3432f81430012057418e815f02b6125c0fc8195051207ec015807d076e27fc16b844c83f301640a181b50962285432f80091f7e0c5c1de832108a6095c50489fd140a08ec24b869b03f2056c1fd807d076e27fc45d812313090fee18b832104ae0fec53f8200892f197c7df8497009610d2229c14300b206d42588a15071a1e8c2298a0c896306d402c8a19077a27f40a18a1d1412197c0fc800902ba124424b815f075610241e5811f140a065c2588a110716013c6e1802b00f627fc23084410a5a247a258ca1d14320f2c1d5839307da41c448843bd80b20ef40dac1b500da24d20dac3170642050c458807104ae024403981f9036a2df45908a7115f608ec3e58b92836b06d44588071012201bc0398491092e050c23083170642095c1e181f900120e746e184ed16f212c4556844111f913b602b81f900120f2c5358a4715e6027c2b881c317090e761ce8b7d16f20f445ae439d873a2d941e58b60873b0f1c1e28b92836b050c0fc88b10642124418b849702b601cc049807100de024412b846111ee3e5c54e8a9b0476295a0a1c143036a01cc458414382860f840da414380b2197c0768059001206d450c870513fe28241c68321062e0c744fe8571144a0974205823f1e42050c03f8a2905c20e7450244b18a662c720dac059001206d41f586fc877b03b432f422981e208020eec04109c63d420dac05903f200241908491062e0c7424b85770ae218940da850b0a0e147412c81dd0162197c036806f08d20b84114907512fa2a72114c15b1146240447e88a711e907760da850b001215c402c81f91b8608a20dac0090ae215dc02c81f9036a02c46e183bd1266077458c8b1d16522b9c58a8a5f00d60f1438941dd83ba02c21fdc15d02be1e243c5802a877b28ac0588321062e03ac0fb825d03b506d6004857100b207e41908317036a370c114807100ee282450a8a19144a28444fe825d12920f1411f8976845307740788a0883bb03c450a8a19144a284450283c509f106d60048571062e12442bb862509ca01640fc865f00da01c40da85eb20ea0c5c038832100da095c03780910a6224042f8860502b60c5c190825711460c3c18e82d7070a24c447a847f114e23f20dac01d001e007c18e849708563e7c83685850be202447f0405980b206d44aa800900b206d41e180831022370c21680b101e601d40ee83cd150d06d604181b50f8e02c20dac0ed001215c402c83c31f460e3427687a3036a41d418b832104ae01641e180091b860c7484a8a4b211e050c170822907a6299c5528b7108160e76158896484532d0433d8b9e80b308a40da84ed03f2002435a8059073a28dc5658033147a2e141fd83bd16b90fee0cb81f9001205740ac815f07160fec01580cb00ae01dc10a808f14d6195411f868e877b2884466439d8452016435a8009073a2134144439d80b208a4579805d036a00240fc8acb0066023c32886bf0961016635a80ed071a13b43d1839d00ba016452e439d871a13b43d181b502be05741ce802b032a1ad40048fbf03f215c41de439d8d6a00247df838d09da1e8c0da81f900ae01e42b883bd051207ec59c803507390ef647c868716c2268401a83bc91f32b644668b6c8d0f23e433286870d161abc7ce8411011e102c01a8a6691f32aec57788cd80663b447c846b5810602c43e381f9036a08a405880570012020c523802f011e194435f80f300ee2bcc258c6650d6908a6258802f006208a47e08a31195a2902114c00909da12c40198035000606d4114800501da27042048d331e0d08a600484ed096200d40da81f902b2057c1148a3701960fec4fd8aef023e03b453344b1947a241402f83ab036a13b40fc8009127628dc076808f0ca23d5446684b111f225247c18b9a8963017c0fc808f0ca63c24004815902be3d8425884fb042a032c1fd8f9116d928de0f88288927703b449d83ab1ec223e44a48a3715ed28ee00f8f72927713ec2818b02920b017c0fc808f0ca21afc0588083001215c4079807700ea26846e28f550d7e017c5818ab10a06241245cc1cd04ad13b627681b5836a0022276c00f005a07e4190831709da28ec2858a3d1276292412e81db03ea2cf45a68a6309f622e2258c6530ca23c8c7aa83b1096213ec7a88ad89493003c522c0ed016128f62b88008947728ec276800903f215c400780b1009e2bbc57983c9005a2c0c49984fb1172297251dc4ed001207e449d8571037a00b40078933146e29ac53784f914e928de02e81bd011e194435f8f550cca26847d08b849277003c058804f102320441e483d316f1) (ReplayFast.packedGroup 6 0x1e241318786914b065c10048a3914622927ddc32b06e129361a38a4c8dcb181c13786e49cb313ac8154e1f80ea01dc5654c7f847e08ec70f48af84863962452c8a5116e098445748ad98fe088c6d348a3915a228c13188a0915b099413388ac9f5b38c4607814d1a293ea61318e30941b006450646958e5e19bc105835f0d293e461a88f908b2f16442cb4f9d86920d1c4714f9786a21a3a7cac47102a3048c0a8868e9f2319bc352852702d609041594b6188322042523cb61148d2a2e1a68a8a9efb0bb40e58f170cf53de627781ba9eef0b2c17c4c6b868631aa095c34d02553b4e0cf890c9b8f3f1c2f14a63867a298a3e3c1211b8d031e19e80c70f8d3b162528fa494df0d7c53744039da6410c7c3884d1d8a100a7b9c34f0242053e0a7816e9ed316fc09e4ea386ae3a8a7b3c2431bfd3d8617c8e3a850b0c9c1424f5d8b66107c22f4f53846e0aca545c6730d522a2a7a6c34d06aa26e279ec205065a190a4bec55312f92a2e1368a8a9e5f020c0aa4f2b89963eb257fc35515fe402a0d4c1a9045d2ad62928ab49e5309042934f1b814e0fd272ec5b91cb93c3e24e83f908713c1e0ce8545045d3bde0d48555045d3ba60a38c0e9dcf0d5450a4ee584ee0b6276cc1cb06be2a4259ec349167934b66238d2d028e35fa768c66f0e5e1a5275bc3271bb93a8e1758384848b0c1413582449b7304946dc4e5d88f63e926eec34906e1376e35b872f20150ad62d3834f04da1e8c7fb86c10e66033410186a9056a095a6ecc57f0ba12a161b18a849ba7142426a4aef86c22bba6e0cdc10cf5371e1a686a50cde0acc0b581bd019a095a6e0c31b0f152a3e3148a8e848b0b640de82449b730d3c2d68f7711f136de1a3836c99fb13bc67e4db383a6095a166c2cd04ad350e1168d3f809a34ce27581b89a6309dc686c5911ee933f602381b894df19bc3978a6f06361a52654c4eb045d329e5a484931e9131ae772906b06d91a561aa869498c312fc2cf4bdd8b163a2215bc05518b104ae09582b7203205ba5dcc19f1b7d2ece273859e97470d641c245978b2e13525cdc04d1a712e5e026804b054126d65cb89b513712e5e5cb89f90b5227d25cbc5a70b5a27ca5c4c133092d2e162e98e8a97030d540b74b7986aa05c2201c403092610e25b8c04908092db61e18c508173084405c8dc8843308643064b69881239325b2c34906e20dd479f4b61824a048446e4b4d8ab2033412d44d189a213242ea4b49873e10d25a2c5150ba92d0603d825a967b26843094b398332065c12c4b3183a640dc03a825a965b128c3134b299c66367c1118c769623044c5884b25a0960d547fa4b21883211e41cf8432963b04cc096802a943b182450e4b1984ba095c2888fd68843108424e4b1586520dca0a8c6730cd6054240fc81b103e00aa584c59b16112c462798cfd054129be1aa866f0e5e29ba279c2a109e60a92586c07d0281255613789549613044c57b43078cee0c1a0a7c6730cd6053a581c7350c292bfe39a86770d1d2bde23d8ee095e712940be45bb8b760b6a577c4a5026e05f2573c35d0c620e1253fc56114fd2b7e24a8434956314145584ad99faa0e1256acc1b1bfe07946d84a9b867206b454d4a31946219ca568c7330c96177a539c35514e6412a4dac9b70b4a26d2548c35515212b2e13782d684bf168412f4ac798362aee68d81471ac128160a48bdc8c33175430c8a04956b147426a4ab18a0e189a557c31b04552ab628385d095530d5447c812b14e50a361468324954b09bc2dd82d8953b01bc0a04a9b808608aa548c20b04ae3c0c0668559152205c254cc0711fad2a4676e904a951f16ec32f49338aa224ca545c121056d2a1e1a18370950b172c3134a7f8a923c6a53ec1a7045d29ee2b68f3c94eb154c11744b19e96158425849a193421cda539cedd02dd29be3d18eb702dd29ae10583670ad213b451285151e051a56825869502e1299e305820f0649166619c81af0b320a8a531c0c902cd297e3148f3894bb05741388ee894b30e7c832410f80f6076a084c109021e00aa52bc347129e1a3a528c39f0809293676f817094970d141a388bc94930c6c1868321145d291e4da8123118929061398584947b0a8c1528051036d28de2dc8d0c92930e7c4a48432848f3d0c1a88246946319ac0aa49c18b922702512c259144a0972517cefd18c20c92515c34706862312514c04d18cd28861a28a20944b01dc7eb4a21868625a250ec2730649130e26184bf0ba919f637f867c94330c9477e820f09a928564a78f4494233b7c1b64a0d80420502504c39f07f9281623c900493ff129c1b4862693fb04640a749fb8226059a4e0c5c309a926863278370930b0d1c0b8497d867a0324118495586c20c9232ac339034e1954154494989260ff249dc48502260e7c21d49358b6a16f426a4933867206bc105822c9263158c2b384d492230f146a1472980d61ca2343c3590d0d070e03181c2920b0f3c7ae4901865a40ea3dac59b0f6907e627081f88caf00cc32b403f80be00fa0d8c4e903611cc6031873091f30d3c7d448f580d63762466c3d51f79116e287845a91770cac7734683881a13ec11f8682914f0154568472187d2403a03fc07f0e41213602a8f7890230d54337872f0f4605bc2d0811908c51f2e7938dc304551f1e08881668f6b09bc0898fee8f47))) (q (q (ReplayFast.packedGroup 6 0x15d45bb479d8a52146c3ce84d4923f24942d2891e8f2b259427582710f8a182c3048195121e1e547d7c51b09a9342e2bb8ba0972b180c83c45158c12181c28a82c90ba12dfe0288fae955712542194857961e079c59b45eb847a23da138c3c304e217ac793885715560f341e48b629557286c1e28a1290af09c41e185eb1e4e41cc50b8b5f07a62dea2f5c8570f8a014427581b7018a17aa42bc4eb07861f141888607063e125442b85310a0a17ac1448d3f12ca15e45558437054a12b47ea4aab84e241cc14b842b167e2a9e5538a1b0796287a553c3cd079e2e524b2c7c50bd60a2424c83fc8bd71f1424c85eb114e0ffa42bc27120e61f1424a8857056e3ff4835485786220c7c24a859b086e181415245eb86460c442f542718f8a011c6998b7f00da41cc0378071003e0f0c3e2860b0646182418c831f032a095c8418b6704e22dec5368af515562c6c11d84eb07f613541708b8d0a0a0ac44b28b8684e32dfc839908300de01c4036801f07861f143058609092a065466384eb09aa342c13884bf16ce0c641918257091e05f41e1831f092a0b5c5a183c5154e0fec282846910ad420e1e190818f8a229c7938d0b86460c447ff485794ca2bb442b8b4e96ff0f0c6854b6796ce42045bf83c5172942061e883c716f52d9e5af8b6307962d9a685c7c51a15408e21690228f8b07c43e2507f8c12181c28a85cea0fb182430385f50a2611542e746598db2196468450798706175a3e2c1fb0f8941de2d28bc2a0eb11642e74dd38c1618241c68dd2946700bc0188a328f8b1f1459d851d1f411f160fe8a0f20e62cfc1e4819509d614745898aed0c160c8c304831909aa41d412c8b4f047a14b43e250758aea2d6a839c60b0c1206541c684eb1ba541be5bb83c9145941ae8358a1f16fe0f245b3506ba0d6284c1e78b5ea0d70f1c1ea8a16a037027c0e14965881625927d0c60b0c1206541c584f509a9205626d8815082d1bd628181e30e621bd40ee4f91843e3d42636c21f18d9364e2788ee0973718d41788ba280030f1426d83b100020e62581c5350446151a54ed01b087128061a3832704da0db47c886b68de30d4c7a1855b0cee2c0a166c31b05991b362a985788c930bfc16d41a589c6069231fc297173517a62f4863f1d6a0f34761463f879e0f5c75745e9989a311c1e58c3e89bf137c7578e9307a23ad226fc4df1d420f1476144df87560f2c83743958186101208fc5f30be217b473f8395023e137c61584531cea0f2c73d44df87860f3c73a8acf0c91047e1ca85f30bd217b474485f109be30ac2298e750d9a35b4037863f03c207f40fb8dbf1c76381c27086f101f2047c6448d930cf21afc7aa855d1ede0ab421e8a9c823f114c73a80eb1cf6047c66f46f19d12348c21b8af703f210740a08679055a1afc2ae463f80de0fa431f46cd8bda17cc1ca84df1856114c73a85f11cfe17a474483e900921104366809b00da01c466f8e071ede1b4c3578e7b08121042366c44103c207f40fb8dbf1c76381c27085031ede1b4436c8f230d1a364c3988c8901d6337a26fc5f10bda17cc73f8649072a17cc2f684df1cea0f7456744df8bda17cc36684df1c0d1b362958cbe89bf17cc2f685f11cfe137c36c8e7b1ede10f47d08cdf00ea05d40a68f7b1a45137e281868d09be337c3788e3a8a5f00cc50044df80ea1a340ba84df03ce38ea26fc14d0aba348c1568f14872b17b42f98e3b1cda17c473f85e91d120e5461588cd0d9a196401a906b1a12381c26f805f00b639d46b68acf0a5e32fa26fc08f03c2137a684c05d03ce023a324c14b1ad9137e0a58cbf1ad90e6e0a68d22872b17b42f98e3b20d617cc2f485ed1d1239b426f85f11cfe141c73d80f119120e5436186c70d9a3d54357864920e641d46848e7500e60e6a684c03b1ebe3a147b78e07197e01c40ed80dd1ada08d466f8069081234227b7c5031edd41d621e8ded1cea11046b68cbf1c0e3e840778cdea0e707840fe8d931b7d1c0601d87010d8941ae2f985ed1cda17c473f8507078641aa838ce6f078e39a2837ce9b078e3aba4d0c9a1206141ae1e383d51856377c73a5065892610ca823c49f200940ee2199037891612ba56cc33515b13b8623b8ee09b7309b46dc4fd986ce18827e8c509077137e6193837099af01dc8434aa585ce2a9249dc59b1275333e1a98fd88f6b0cec3da41f9807a07e222dc07d08b51b0619080590a8a0c3c11840a196720282093c061024d0d3e1a786c08977177425d44b3878a12ca07ac07501e91c76035871c98ff0e8c094802a97ef2fdc7e848af915e333c67c823d19ad22be63f88af1bf140ce00c800f019540a660a81e51bed380670081e71839408e21582a4a03f0d1c3475015914a14c2806c437086a1674801c04f07513f267e484389ff7124c21b4ff983c607a46024fbf832a3fe24fdc33b13f504a620e8128828b10740a2427384e63efa4aac15b12a93fe60cc822c9feb151402c4c9f843e087464f4fef89ce13ac1514b159dbe2c527eac3830c713f466d38df903ca305a5fbcfd1180e078c5fb4fd183d2079c6cb4295886a10dc2ce83a884e30a5413848a5832a22927e4cf27054d134626884c30aad3f1e05f802a84e33c9c7e3412984e204a2711c4ef1c4517ee25f85fa9f8f0a5c21c4fc1804e13527dfc5951ee9286619c8a189f7b) (ReplayFast.packedGroup 6 0x2dc7e340b3802e02ec059431d802e0c740584b7580263e225b9cccf1dba3d0a5b7c0e706ca3c425b1c32b20f52d3e55c844517852d2e2068ec0964b17fc31c4a7986ae29e2578c2e31e692ace66c8f671cbd2a9676a8e27047a3982549c0c104552a262068eae94f30b8c785468f86aa1a3a53bc35d0c411c06111821d1ca1136e26d8700873b0004002821f163d0e360028ff92051005e00b8189002e0e741c64a6d9b1e367c0f38bee9423284480f442f885e0a8242bc33310ad29a610f8c7094a703345924a43864e2a1a1c5c3330715009619e802494270d9c509494d86d2415a3b1cdf31cc6078c71445478aa625321c5c2f1070900a61718546804b030477d401f833e099c6cf40178ec6005c0148025003e0e2c40f438f84c6091e10280d3048d0e2e1c7838b01860ffa519c0c313f5286e77f904a942715a412e49d581e227ea4bbc0c302cd25961938a56924b0d9c781485785c6364240bc32b14ad202606089fa8b7709bc1b185ba8edf376c6ee412b84da16a409547699b5a366c0f38bfa8eb70cac543475184de0b8c3a5c35705ad0e761ce84810ea11bee5bb83c5174113161b18aa4871b06241c6818d0e950e361c683918c5e1284257438d8ede0d241c687370c9e3eea1c6c4c50a521da41a4838d072240c480585a10df61d6a3cac1fd0371131626281890ea11bee24f845e8dc3127c23044f99c96368c1118c7a899b0d647ad44c58dc213e41e1838d07161e5426683cb098a41c2266c6fb0f2a13e41e1838d0716399c262c4cd098a202237dc6e109f20f0c00f8017078e0f4437d809a901307fc3e2c6010a611e7626e8f908f2b0e341c584de8e63127c25746e187161b8439884f903fe39ac1e28e768dc30e3439886e109f11cc627c83c3003e005c04d471d843a328a386c18102751a0e251849c8a8f0ccc57344f989f2151a0d2c0410349151e1c6838b0a8e30c461c83c51881151e1c6838b0a8e0f341e98e8e8a8f0e341c58e9507923aa21cec70d071a0e3c1c8839d0d0612b425483c5171e2e4424e439d871a0e2c38e839d0a8d1c761c6838b16cd151e1c6838b0a8e137a386c38d071e0e2c1c8870d09be12ac5b3839d09391c361c584ad09522ddc5ba8ef08dff087437a46fb89f20e340ff8e6e8d8f087c3d844f989f20e341c586c68dc307fc73846c78d8e30b41e58c2e8d8f0f441e38c3689f30f5427c46af86662e6a341c4ad09522e7c5d08ef08c7f12b474d454789563bc228bce011c5513e61c6838b07ae0f3c7464003880e000a160c5fd0b3d0af616082bc896f1cc425b854689eb01c436b43db80be00cc1ed44b5914a1e42075c2210f61000e1e28cbb18a100060018b43096a1f1400082b709ea125407544b58f8a000415b8311063e408c31e8003174112ce1ef901085132e1c5dd843f175109c658d8b33087e2c8a018c06b0afa3ee4386858e8007000c00083e921020002001c00109ea1f1427c828916fe12cc83980011f4213dc1388a890a0a142c0188b1b170e000c57a44b389f241cc50b4289941e13e40008fa10512145c59f428989f212cc3e28b4b05122cfc0008fa109ee09c428784b516262d3c0018aec89f300047d0850b09f103ae14b80ea8c7b12b45ca44f980023e8413884f915d214145958407200d13e613880011f4218fc282805f00023e8427b827109f22c1420383b10da61abc7af44f9896600047d084f50f8a229c138860b0c1206540f384f9175a0a24283863d177600bc38e879d0aa63c9a31fc3230632282c503850504b2289c203823d0a3625da31eca3f09f2294a25ac00109ea1f1401788171465113e22788a6896715143e28001114e0c8c18882311f42146c227c0c51e4d0e6602e81e70f6103ae5bf8436800341cc0004003847a1042000c00300022d7c01a8271096a2e0c26d83990d8e1bfc07582151f9618f45c340eb80022d7c25a8b83000600d413884db07321b0c27583870f8a182c30481951a9e319c00b84d5089e2e2c14b8b3e8007000c4b2800104e2182c1918609062206542759073142e331c25a82310c7a2e1c34180eb096518f62ba8b90896b00048398577172112ce2058a6c889f13dc28285070a162e1c5c68af50a6a15f40c9863c8823079c02e8dd11a11000e000907316f500060008d0b09d600043ca860b0c1212540ca800309aa142c57c8b1f03ce286c37d8b4280071f1400b8c6700020c8c188849504622d0c656863e8003113c3ca82710f8a182c3048195101213ac28284d5002e319c2b88323062215d41188003166e000453c80dd10ae03ac51640038aea2eda000c4db00ca102420884b30dc21b7c00186611e123d5425a800101b212dc1308546922301942048910901320244928bad0aee2ef2492c8090f2a24945138b2b03ce2d3c5828cad03be2a4c0a38ab2924b1514404896504e2182c1918609062206542758cc70d06102453b80eb046118fe31f8438902f2dfc521444f889e2dac2bb8b76889f2d8c2278b6f1013101c275896504e2182c30481950d05113e227854509d61f1430583230c120c440ca850509aa005c0db82310f8a03745788795162e079c0758a128d07275440b8fae889f13ac5b1827114d2102434186d3089e2c5a341c0650c1618243038f7107620ebc7c18af109ee13fc21e8b6f1ed62dcc40485290b9d113e227868316de)) (q (ReplayFast.packedGroup 6 0x147e247849508c607b42f542fb8a3e0bea2f5c319063e0b5c55183230632095c5ab8a65168e2c4c576844304761c522d5c5ed155914be02e852e8b47000456045158ee21dd41308772873b0e745cc44f58002145427a8ad68a2b087c10e8a4e89eb088451c41ed802e07b428581f500d21824305819709aa13a47cc863d155512ee02084ba83db01a40f685750a12180424a863d09ea3f8c7cc843289eb18f4300800106460c4418c81ff0aee096411685150b46289c5d48b9d0bd60f5c3d584f48b4700042d585a315a62bf450f84d7174916ae000800515f216ac5cc45a38002168c5038a03144616ae11e821f0f4213d22d1c1e100020f5c2d18b0115ae08f427e805d1ba214ba2d1c4f500021eac3e1821f047a2af228ac1ff03c200043038b2315d22c7c5608b2b14162c9c27e805d07ae00cc29a84dd1baa298403c83bb087a14545678b330b56168c2fa85dd0b4e2cbc40984e71ba517d640784f48b47064c0e387e71352269c34285a31fbd16ae0ff8a0b00ba078430482ad05ca071c5d98689165e1ac42d545159646052c54f44f58a4a374a26bc21f073107b6034863d03d9000e5748b1f1656000c58b428980022ba456081e5141507b6034857500d207b426b827103fe0c8c18c8259002e1254247845f0c161824303851d0a4a2a9c26a880b1026201c3e1855b051109c624a848f08be00041918311063215d42bb8259045a09c427a8af915fa2c2c58283cb080e10fc4eb4271892a123c22f8b2304e22c7c59583cb080e275a27ac4f50a2a17ac11e88f711f60eb447e45eb80022b6c10f8bac8a2b00040f1826115a60014570843f079625e227ac00109ea078c5698adb15c210fc11e893689eb23bc47583ad11e1135e000832306220c645668af509ae15d42bb8259170e08b45c18b1b047a087c0f188e489af000456681e103fe285c58d803300ba15dc5c184dd043e3d4433c86bf0cca15d45c341ed8c02123c24a8aad0bb20b2c31e846080d32d6c0f6806909ea07840008ae5092a2cdc0f18b0f0a163e6421c41ed80d207845ad800115ca07b40d8850b09ad07b600b81ed172201a40f08b5b09d240ac5e184f5152e0004572860b0c12123c24a8bab08be10fc28a880b09aa142c58781e5145a012416f8149157114565d5806903da2e440008ae51736135e58781f983c62cda034c1ed17222d6c247849500d207e42f986050bd6117c5d58659079e0f1c5168b7703fe012416f41f980d207b45c881f90cda135c5ad81ed172201a437d84e9091e181c24a902b1786145455c8469088a24aa0fcc06903da2e445ad848f092a07e42838aad0bb20b2c23084d70da107e603481ed1722123c24a81f908be11a426b86fb0a2b34f428a44d783da2e442fa806883f32f0c26b806903da2e445ad81f9157219645d5879303fe28b48378147172d1e4e5ad81ed172201a426b8bc303f219645d58319063e24a42d3890705c2142c368c1b10df5196655c8bc306320c7c1e78b9b145a2c3c17081ff0562241a0fcc4d700d207b45c88b5b03be2c3c32c89290b4e15743428f2303f219b65ca8baa83f301a40f68b910df600040fc8ae48cb307b45c885f596b607fc28aca2d079a2e8226bc06903da2e445ad800115ca10f426b8b0f0bb22f0c21f85ad0a2a2eac2ae81ff0d0a41bc79181f9885610b45e081f9152d176630486070a0e173a28ac1ed172201a41d685a51245135e21e81df20fe2d3a034c1ed17222d6c3038069087a17ac26b8b0f03ea41fc48c9077122d135e00b8b5b03da2e4403485eb0c1618243038515177a141426b852509aa176440945eb8be618145e1843f1755176621e86090c0e173c83b880e89af005c28a8bbd0a0a01a421e81ed17220004572860b0c12181c3c9891909aa135c2748b770cda1a142ae82ad0b5a17645e145158a2a15640de832306322cdc12c85ea8a2b005c2ac81bd0c160c8c3048319166e096411e87c3156901a60f68b9116b6244c32c8bbd09f601a436c868d0a2a2c3c0358665166d1456247849503be11a423085f50a2901a67b783b3161e01a40ef8ab88cb3005c48981ed17222d6c0008ae50c16182424784950a0a19643c984d509ae13a45bb866d0da23dbc58781df08d2148428a465980021964572491383da2e445ad800115ca244c32cc1f503fe2c3c5168b371ede00cc32c41ed83da13d40f08b5b092a14247cc8439092a06c421b41ed96b6268c5d581ed0a121c1421681b115722a5c0ff814714592e5e2168a968cdb3c2433641ed83da28b45dd800115ca2ddc271804113462eac3828ab900b63baa0f6cbbb16ee2cdc0008ae503da2e5a5ddcb77177628b41e98ba0977714244d18bab16b6125403981ff0dae3e6c21c49a397762f0c2478319063e12542358bef16ee3e8c55c8463088601fc58782e10562268c1ea8ded14592fbe284860b0c1213a451d8f1e9777144c5dd8ddf14592eee5678ab916b641f40a58baa973f182418c8607063e0b6416b850720e910be000860906220c7c2178bb2955b18243038aac9737005c0cb860b0c120f1c5bb850b09d213525cbc0f114a92e561e58ba089eb2cdc0f0800115ca07a40f18a2d09ea2c3a52ec41908ee10ca129c01706be082c137825314ba057c3608b970056387c6d9461d8c3a173a5c6c31b061a0a825c5c055114e332462c4b7b802e) (ReplayFast.packedGroup 6 0x3c40ca874b14d2320c3a5c195044608846d845f98bf2088c1108dac8bf331bc10f8c8085830cdc3b482c106fe2294478833306fe22942fc874b032e066449b893501da246412b87bd04c238ea3a5c4c709a6167c0cb81950f0e23ec3a545f986fe229419985f90f0e24643d245f9866622940cb8199003a009c4788937126a03b40c1891904ae17e43ea87770f7a04ec09081bf1a9524de0cb8195044629b249ac197032a24d410f8a6c926b065c0ca8c73178e079463149179cc6087c6f942c18ed20cdc26381970332134c0cd8195064a0e140ac89bd122e1cf417782c1032a2cd45718bbf043e23ea48bc15905ea1cf23b4c19903360e041928383032a065c4de8159114a1cf219bc059066e3bf23a5c7690e9637ec0f28c189227039c12b49039b7638cc10e8c86866f0cdc1998015003a240c0f0837f122624d407780f101360f0c1f18917032e06540028cb91b3e36d46c7894b18c924d61998903122624661bf8337123124c6536892b981e07946fa4919832e06545368917833e1cfa489c18d0fb5240e47883370666131c269837f0702240c487c52b0b3d240e3a18bdd0a561d92478c3370e7923be0cc819b066a3efc7fa83248eb720bc2c587da8e9707a40f18c0a8e37333c1ba871a8c57065c0cd8f588bf3065c00e802703360d5c477819703361d2a2f3cb4902c23d221efc34706921e1211bc189031a06143a187470e72120c19382370e6209f652b8756846f0c9c241862b095641ec52b876b0d6e2d843ab417b92061d0c01380151206045c47883df02f61d1c11b8b5b1df908de1368197003a009c0ca834106b60d6409d87390e8204847a28d011a9634dc338827d0c8608dc6aa417b87be009c4788197033200740cd8b5b064a05ec3b5836906ce04ec39c87410242352c0df852b0e7905ee1938ee70e720c9c136819706ca05ec3a083430eb6381c66f8f290d6d0f7e01380151206045c478819903360f7c19285f90bce1daa2fcc35d121d179e6dc87570bee2bda1efc4950c0e123c541851f00d2179c2fc876b168e2b7c6dc814d0eae283c1ef845e921f0da4315818e920f128c72e48f1802a0074013815b02b2240c08b88f10276241c487877702422a82487c027003a056c478813b032e06545758ac315422a04158827f16aa2d442f38b58920f23c40ac874491e30c5c0ad8197003a009c0cd88f09207066c0ca859b054523f6267819709a6066c16b82dd06c6173a47dc7b90b161e9247bc4a1209d23c616b88ef9ed20b62475c5690c4d229e02580cb07fa10c445382a291cb359c68f8147184114de12e853704ad202e2df8f7c900f253c0b741d783ae096a3f3cedf1e851f66131871a8f2f171c2e084d4844f156453b41c78946187a0e2c03303ca01740e281c6844b089411383248f2b1e5c3d9819f0fb11e4e4538e2308091a6e105869b1e051c5603c83ba8e1b101442680048df7127c77646f78baa1b942e74017802e378a373c01718fd1b4600b8a188213005c0844597802e165a358c01716391a2600b8a2e8d0b005c52444b1802e12c233cc0171381028600b80a089b3005c26c4537802e14da336c0172069199600b89308cb3005c49a463d802e41a22f5c01720d9176600b8f12816b005c05a40f5802e03d226ac01709a900ae00b802a8baf07ec72c44c99e3e13241fa44b5896a33e42048eb2896b101c2058cea885f01cc6f0439d85ce3cd218cc0470f290b6e07684f4858b10245d7427181f21bda0f6c5e7058a10d2034c1ed00d2000430583230932182418882db085e16ac13885ff0aee08b417d8b130632283c1ce851f085a0ff45a184b50bae0f4c59d45d7922e23ac2c5821f176112d60008ac907a6243a1cec00106460c44116890311ce0e741e983cd096a087c5648fe3159912d65b58fe317050bee00b88a5156909c6304806903da10bc2d582710bae0bea18cc5d9141d0bee304860b05f600041918311063215d431e8197167215dc31a822d162612d42f585d9140512d67de84b48c7b005c304860b0a3213522ecc00103d22b1217dc017114a0bea138c06903da182421785ab04e2175e2748aaa84e3005c305860904e110be00b80010c161824188831f05463fbc2fb842f04e3175c6e984d50a16141c28e8271167d175e26790148b5717dc5d9451f80022b145a9827f150513d600084f5158228fc1118b2685b701a4191831905b6147c28581f7021e03bc2ba825c8a3f01a42ba806905b607b428f85ab063e0c6416c85ed0bb204c409b8acf0a0e01bc19180f10932181c12c80ef0bae15dc200872116ce1df440987c316e6201a2ebc01706461264055860b0c1200ac26a804909ce2aaa001c003163516ae24784950b5618f432c85d71f46117c0c1813e8cb3182c3048659002e01bc04d8185027614742928fc08cb306147c5463d8b5601bc24784950c7a004c00a814108be14846e9463d80de14ac04d45f5804e04ea28fc06f01e2000424c83110c0e0c7c24a85ff095a10bc5928577054610043908439008a147c07c8f85173e1c3216dc06903da03c424c848f06320c7c24a82db0bfe3ed4217857708021c8421c851f05ae16ac37384688a3f01c40fb86d685b707b4034848f06320c7c24a82db0bda16ac2ec82d71e32118216dc1ed06320c7c16d851f0a1607dc54c451f81de147a2f5c1e315d9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c0cb8199033605cc08c81f90652086c0c2817704ae0a8c16c882f08e6055433586bb0602098c54387be85470f0c3e6826305460b5c41742a388b2122210dc3290232229400e80ef01e2065c0cc8027033604f409d867b04360b6422c85cb07be201c15142d788e638c2151c7830eea11cc7d4421b832a086c3ba8263165215dc71d421b86820ca440341f982e60464452801d01de020c0cb8199004e066c4008473054604f409d877b0cf61f040fc82d906c6200c5188b8083f316842e5821b100505ee4ff85750cbd05ce45280ef01e2065c0ca81f905ba05cc3f1817b02421dec151c1850ff905ce0cb82dd0786065419482a308e605ec16b817305b60d3c09082630eea15a412d42db832a05ec0cb82dd099e00743bc81230fd6128c78f906682e705cc3f681890e8905ce09087850b4e05ca16bc19705ba06640c287ed069e098c3e6836504ad0a8e0cb82dd033206543f8834f04c605ec3e8812104ae0d943c141f9914a03bc07881970332066c2d081f90cf60b5c47e85cb06820d8415182db106a1e0c3e886f110510b6e194847302a7054c1b842a38b42200c3bd87c104371bc43fc41f98b42133c26981950ba2125c0fc87e304361dea0fcc19503f21e0c3f8821b824205ea0fcc32908e605ca0bdcd551a6e087462e41738bc61c7c3278a8720f61de20a9d0130bc5000e001835702e6054c18482f103f2061c0bd415383f205cc001835906ae0d741ad83410612133c00e802709a6174415187bb0f0a1f4c41a81530276065c1a782ef06fe1e7a0a9c785040a065c0cd819504c21e7c17788a501320a8404182db1026040c09084731a9634dc6b58153055e086c33586ac8547134c001835d06ae133c2e881f902e60d641ad8341032e007401382a305de04ec1bd851506fa1e243cd85a70242354411d823d20890df60cb819506fa169c0908d4503c635421bec7b904c21f421bdc19706f60df42d387830fa20dfe0df81211a910df60cb8dfd1abe06fc090877486f71dc43cd85a70242357a1a7ce391aaa0ac46fa42db803a17d2151c19500060c240b9819b05420a8c2c381f90682044c3b285a715a218420fcc17300060d5c184819b032a1e9c0fc878f05de0a84089874483f30d5c1ac87bf0612066c0ca826103f20bc415185f71c7507e6184819b032a07e41bc82a2851315c46d541f986ae1fc4269835d099e17441ac87bf04c207843f9835b032e0074013819506fa2b5471d8e650b4a3e6409d87eb07c60fac232417380060d641ab84c709a60654144817305b6167c0fc87a70faa1efc3c78261033e36b20fcc17300060d641ae81f90fc20d3c3dd41f9898e134c16d859f00060d741ab84cf0ba205cc1448359032a07e43d087bd0fa21e240cf85a71be107e626384d30b3e0dec3c3879b0f1a0cc40fc437b832e06fc6fd8e2704c2169c3dc434f8fa60d3c3cf41738a56000c1ab835902e61efc1ae87f30f4e0dfc14484c709a6167c24a837b092a06542bb8dbd1c6e087c74044958662065c0ca8e631c52245c11e8a1b0c1905ce144800306b20d5c1ae84cf098e134c29585d10b3e12640b987d10b4e3a1c1bd8ed682e70dfc24c84c709a614ac2cf84950512000c1a084f50fbe1ee41368f3d0ce21a9c09082b3047605ca27ac4d306ba0d5c267852b0ba2065c2d38ed70aea2a9224cc00306ba061c3b544958512000c1ab835d06b614ac26784c709a617442cf8e61032e37ec00e8027056204ec6ae437f80060d6c0c38738869f065c0ca8261037e067c6c643378ab22acc11f823d19a10a2614482db846e000c1ac835706b60d043db877f0fda1f343ed826d1e7a19c47a24289800623ec1ae835706b20a242c5874303161d6a144c2db06621f7c144883485b71fc42c587d48583108c79d42898fa208141a0858b04da1acc39b8ccf105107e6102834e80070b0400181f9031a061c0138015022e0a2416d84c709a6167c24a8015032a008c5728b37043a087c52a8bb70d3a10e216dc027002a061c08b84c709a6167c1c1851f0fb50a260ca8003098e134c16081f90b3e23ec56e8b2f032e2c1c0f187870a5a01a20fcc2c105b6000c11b828905ea1e640cb8195161e07e457242db87060a2616083110c6a0e12001c2c10622066c0ca800305e20e142fb82a280070b04188819b032a000c17788a5070a0a842bb811301e213d439f400385821264188819b032a008c001838505460a842bb84310226229c1fe84f50f5d000e26784c70a620b042478607092a065c26982e30ba20cdc1bf80030f7220d43f885ad105a0b6c412828885b7065c0cc82610fa2095c12c857105b50dfe0cb819516662b840f18b0a80070b041bf86070fe61eec0cb8199003a009c00182610fa6095c12c80e70aea04ec3c2812115710dfe2698607099e17440cb819500060dfc58781e315c90dfe0cb8199032a15d42bb825906fe2b6c55e8ae1047a169c3df437f832e078c5858b010b4e087c3d34003899e131c2988197032a2b041448b371fc20f8c2ba8002866f0b8c3cd878f09a6181c26785d10f3e169c1c18bc285830cdc1608199003a066c1bf874a8703065c0ca8762866f0b043b483370666131c26987770b3e23ec1c047778a5614a43bb438187023a2219bc2c1066e1da23bbc015003a026a3b4c199003a066c3a5c8b106490cde1c082c1066e) (ReplayFast.packedGroup 6 0x36c13383e307d611943a642a38062133c26985ed0aea00f40fc8b3906be174201ec0db00070a8c01e82150005036e01181e10a2a065426784c70a620f8c1f483c3006215d46cf8e2f1c6a38ac71684070e8500f606d803c84ff00c400183350aee3efa123ca0909262d22114c55b048d066e0f48c0c82e7079c5fe40318062000c10a876b00460a8c24c4031860200c406dc02304ce0a8a01ec0230f82098415140318046078426784c7032e06640ca803d006238ec06d82ff05fa0a4459a8b3715aa0afc7e7853107d60f8c1618464806300c401e802303c2133c26381970332007401384d3032a0f0471d80db05fe0bf409e829905220ab459a8db11bfe2b5472683811ac21bdc28185311fc239941e183eb1c8a111425d8e5a81b700f401181e1032e00740ca85290dae2b52018ce3b02b600f401181e1033200c459b8fdc806300f406d8031032e066c1b085f305c1036e01e802303c2065c00a8027032a036c17382c3059604dc08b8b371b622b5473287650c0a37b43ca8e5b087e393206dc03d0063008c0f082f7053209ec2ed802303c2065c00e81951b6237fc56a811f0702138430286d707c6399472d83c30062393201ec02303c2065c00a801d032a346c6d88e3b15aa00f406d85db0bfa17cc1c08e6504fe13842be858f0e223c9404d83c307d23e9c72240db8046065c0ca8ad51c7637fc6d881e1099e131c00e80270a623f841e183eb07c6391472d8e4d18a201ac28186c31eaa036c1d98fb91ac210f47f58e648047008c0b98773066a3efc2bb877300461dac3b78197032a2cdc25e837904511dce3a3802302e606640ca83de8ee306340c487468edf008c0b9821505451d3640188010e9a1fea011c02303121e6239eca510135008e39e80230f211cf60c3873c8ed706640ca8fb100051da63f38f328c4b0c5c2488624815f027c057474780461d1a3b2c159067a3bf23b1c26d0c850efe1b383be8ebf19bc3978b81204e1e8a3adc41908ee118a28ac197032a29b428a892a8eaf165c3a946878c6a1a1a3aac32b1dcd1d4e2ec8af68e6318cc398474d8b4a402c2388dc68e9703dc030863a801b018404f800c8e8b09d482647439fda31423a0c79d043e23b239fc2971a711c8e009800f028119f60238722834313740d0867d16051ce635b8df88e6f08bc38fc2b708091c06690814718451bee3808c7c844b000411242cd86260b32359c00118b51ab623b86fa8d4f0cd45d1469d86ce23aa342c35715e109c602582708b770b9c2dd45f5862a17d218cc4eb0631186630c85d0848b0c0c122461186762c422fcc32718d517d61918684896318a425845e384ee16122cfca6f0d6d1636105897c8b13031453a42a3854616342c44337866e33fc11d8e248b1b0cd40cc8195045603040cc8195066a08ac06287528b130a8c2c482a30b1a03043a3458d854606640ca822b067a1d1a2c4c199032a0f7c011451f86ce0c921efc33d15250a8e00187a902e61e1c13287a105460dfa179c2f320f50dfe00187a903f20f7c3dd8773032e066428f87b906fe0d7c12c82570ab2294a28fc8170f66065c0cd832b1dce201c3d381190b7e0df2057c039015e3d4228ac197032a13d653681e303d22ffa25ec8ef00050a1613682848933065c0ca80f115a9121e14c82f8877f1284312437d86be0b8211bc58d0b1212f2011c32b00461d9411b876b06920df43b7875686fb08dc3b583490ebe0cac24f847708320dc435b872f10221ce41be81371d8a1684308437d804608dc3b5876506560d241b886b70e5e3cfc3a24237846e1d5c3af82db88ee0e4211bc32b05b6295c39c40238ebe133c0cb801d004e008c11b8633030a1ce41be876b098a128447b8745027612bc3a0812108fe121c3ab874d077e1d5407480d3075a32c21bec1850e720df43a08b730ea90df60cb8b6305e71adc337872f09290ac631984ae82ef35841588e6482e705cc0bb85fd02ee131c269859f02e605dc14982f3053225dc0c48015003a009c011881e85e705cc1be849905e61d9224cc177098e134c487437d82ee05cc00184c709a6176c2cf82e509320df43a3449985b61ce224acb79169a412a1bfc7a70ee619fc3dd437b989a36040a38d2e82ef05dc0bf82db830a1d7a0bbc1770e7206243bf427d88ee1cc20bbc27d05b606241bd81770a5641ec35c8727032a1f6c3db875b1e9e17e4061881a85b709f419d82da84fb05cc13e82e506f60df6195907b0d6e19bc7a2874484fb0dec0bb8027002a045c001818f1dc209f21bdc00306031ff40c4874685b7066c0ca811305510b5e121823f1bed0a8e0cb819906ca244a0fcc19703320d9c2b4825882ef0c9c19487a482e72294001817302ee02643fa417783f214ac0b98177114a07840cb8199013203c4077880f0546098c3e1825b0c56095c2b487e506ca204c33f877c8547065c0ca8df51c5e31dc5948cd3013e15c40e18e3483f314ac0b98177114a065c0ca809901e203bc0fc87c304c637d45948cd3048615c471a41f9832e0664269825b0cf615a47804177914a02643d541738a562294041800302e61ea43dc847303f20a8c0bb877285471684151812102461e9c3d985cb0f76371c3d142a3868e0a8a0fcc1770ee60d1c0fc82a382aa19a410dc66f02dd07e60cb811902420b743d34177830a1eda0b9c8a501de)) (q (ReplayFast.packedGroup 6 0x12426f45d98cde1762210c15d0841147e303820b0a3d1ce66108e0503ce38ba398c0751e291c4629e8f1a8dfb04e409880228df703742aa45438a86009a2aac26f05c115362aa854d004d1bde2e685c514750a36000828c8dcf39fc6b6814b18551b9620f84628dc70adc69c84328db739b461583c91ce91b0e0df82b2876f0edc1f6419b8336367235ec1471a450df60ea837c8d630b942e941418282095a34dc1f91fb119f6193886884eb09d401143d9883a0f622c1c35f207d0b3e167858316890dde1bb8f3e8cf318c4827466d89022522332c6091e6d001e003874a801b001c0064237800e08da323c0070c8d18ee003863a8c8b001c3224641800e1902326c5191449062e19a818a8c7b154c064902c8bff12144a445f98aa6032452845d1819229d22c7c635071501360db804c8adb19c433986430d523d4a2b5c1bf04ca37d225cca8b1e89050607e81408933156c59e446986920ca4667826306ed050603d814088230d1c1318b151e850fce1958b6487b3042c5a4418b8c6a3a8a09bc5cb026e062a1d0c62912990e262908d31004d062e4ff8419094e125c23484628173172c34e4007831602e441883d90ada062c24c883309461d840ac8607083212741ec846b0bfe1e0400385cb20be04642b587ff070f0d1c1958806800f15ac0c580b910620f64239880d000e29643264007831617fc3c087ff017220c43f7812107b211cc40684991066128c3b081590c0e106424e846b070e001c25c83890222044c3ee82f9074202d41db845f200a1684037807b002e17e460f8e0319b608ec20843a1894600641f98f151f4a358c1d083c08adb11c44154499831618f40c580b9106215ac3ff83d908e220ac20c8473101a0d5424c876108d60e1c195864d100e2d241cf814b022639b461a809905fd12660c580b90c1e126431c456b831612660c387608173062c3b085d1031602e44134171867a1bf205cc18b103a02e40c5876107b211ac0c3897701861ffc184830d06761f740b880d30f9e15ac4198499105611bc653880c8ad70d1c6fc8ed10d6d05c60c58761017225dc19d87dd030e1ffc1a381710cde1ce205cc18b0ec205840c587610b1e062c3b080b9068e174205cc18b0ec202e42e840f5894a03d40be44998832056430385b9120e128c51b845f00fa12742b5856d093102e60c58761103a044c3ee832f07b211ac6fc89650d6e20ac33786650f9e201c7a2817102321fbc0668fab017203cc03980b48ccb062c7a188268bff062c2ff4659841e08347654447818603ca1ecc6650cb2111c0c5882b031605fc3c081870ffe2d8c19586b70d7a2cf440e866f0db62de441380cd0ab2062c1c383891e86102c3e780c30172096c079808300e20f6405a8a591019199632c84470cc911a623484791b051996332818b105519960c588330ba2062c0c3864d104e1ffc19584a3068e030c4fd87dd1bf2201c35b81210cde1fbc7a185cb0d3a1f3a24cc36107e2126232cc18b0ec119360c5881c81bf038c06f8022888f062c3b0818b0ba2062c223858e8c7b1e042ffc17f0ec117ae0df82b88ba305fc3c0458f830e1ffa0c5c18b031a17422bed04b08162de2225c3ef004d062e0c5844b03121d3a207c64d081d112e0c2844b0bfe11cc2c7847704fa18bc2f5857c8b1f06242c7462b893e1d6a2f5c49f0bd517fe2ff81890ecd17fe31585ff031213642c7462b830a112a2ffc18909b2062c3ac846f0e9d179e034849c8b5b0ee41dd84bf001e0ea22cbc3a914b9163e22387588afb06243b64447888e3d0480f418b830a062c225c1890e75062e2ff8481031612bc245848d094215f20c5c62b0316048c2c7418b86aa18ac2ff8481170219dc39a84af091612342d6900b031614a43b3418b8bfe12045c086730dd218ac1aa84af091612342d6844b0cee1cd4805818b0bce165c3fb45ad8eb2179c40c444b871216b4225459792ca20842cb87d68c5709f42ffc18d0c5e17440c4876d065612042558a570eb217ae20c88110bb31adc5b145d183121d222cbc7b512761fa22c7c1890eb1111e1c48123088d15f641185e70ed9145625290048a270ccc7b6442f8a2610ba026c20b061609d41168efb009a008a26cc47f0e6113561058a130c5213b407685b70b6206dc11844d3993e1bea267c35f05d24152263c4e50a6112f610880aa8977014469944b181ce096a0f7c1ef0cf9000e00187568933000c3a943c180061e5a129c00304a502ce00180b28703000c5bd40178006005a1bfc0031ba50de600186e68213000c08443618006165a180c0030d610a8e00184b084ff000c33c41f9800613620dbc0030cd906660018664832f000c32c419580061f2207ac0030c79036e00185ea816b000c2ec403d800602d2018c00301e900ae00186e2804f000c26a4023800600aa00ec225036d005602a873e800709fc3a380030046078413f80310c020bfc19d80310006180401181e1033209fc17f80150ee205643728638802b000c13f802303c20bf43008030800700c42ba803d0006065c01181950062009c2ff82a303c2005400e85151c62367c6fa8e3901360fa41f183c31c5638b4628806b1f663ee201ec1970046096c0778514804f0a8c0cb8023032a00c40f084cf098e00740138531007a15dc2ba81f90c562ce434d834106b20d9409d837f0a2a) (ReplayFast.packedGroup 6 0x171c53d482f833217d412e460b8c12182c013482d9a9635540f38be090570c2462a48299206087c1108c64904f37d48008e2c904b251c76989928f3b15c43a7470d92de1e744644665933e273c09588c8803f180400f422d8a923b6a026c20b06be19940cc820b06be199478181d5009a06dc116447983c21c321dbc0c3076d118e314882488231bf423143d9908a2194447841110b50ede7a483f114b211e41cf83d90f2a0edc05a48258a56043a25dc50b05b90ade24582b7097610d2411c7110939208607780d6903f036c2bc481d81b640b240dced910311f463e889c89033154c2c487df018a3322409c35f20a5150e2908542901f0c9c81e47ef81ca1fba406c04316e11f7e39b8402817b02f43ef456d869615b22a1c5750a85134e26980048e3b1c74456822118d91c766f2871d1cad201e03b87f2865b0cb40cf90490506040c135904c90070cb40cf903c900319bc397857c8fff04643bb469b8ad218a43fb84e50d351ff61b182e08e1b067c38647fb820610da1bac8f906ea290a268c4d10af11fe62a2805905751fde2b486290af11fd621182ba8fe7142c7eb47f180ea2d02253c4a70d390a361af820b02b20a3239fc41d0e7d02de0728a448157084407083f1016e02aa3edc38101611f6624680bf0fb50ff621990650fb20ff23f7c091039a02023ecc41b01b503d6073836515e604d409780f507021f623f6c25b04ae14142fa47eb9fde28f23c3c36502b6082c49983390f0e2dba3f4ce5516d233623f3c047176913162628b188fcb084c12e41d78ace075a3f1c2e51b81050618d81408fc33e4c0e447df84160ce444047dd99f63ad42048ec28fb703cc02483fe8fb308446e447d78f6a063a3eac33b12ed1f4e28c80da85df0ccc17744619e1a1182157c2af04911f465b989d28f9b148401342ef85de2b9a265c4cb18c1197e3e683810cbd0d6e1ad858e8f9f038c5c4465f8f86197c4ff85650ae610042ca8cb48f9b04b409447cb8b6a34c211cc10314c505ae090856d02d608ec11c90408e6f03142a987368f930d1c50847c38b92170c3e0c0db08011efe1a89008843309b419686b904321a8481e47bd8bea096210cc6b70d72149c39382188e1b0014821870c889715148164401880a10041d2844a8f7701d479881428f73014c1d44791916a1e4446046c380221b0a3cac0970126008a1dec795077a27ca3dbc5050a611ece244900c8f5f1c8c7c247ab801e045a3d4c5a508e23f34805479d8f3a27423d3c0e120c510862108380842f0cb435082170c851e9609f8d6c8f43099c13188fe8f3f0e043c7479d96e6271a3cdc84d080911b62368fb68d07106434147999a9e367a3cbc12314e51e56237847113b91e460cf88aa8f1f101420083a707e2008a13ac35f04e91e367f882e08b3f167c1b845b78ad213b42db8a248ec704fc6b04307860e3d0a263c5fb098d1b4601e822e87731b441dc41a785ae069a37dc26f055108a613182288da31c54287c50f1e32096a361c00f01d10c161978762844f0c142d08227049118960928123118516ee1638128898b0844011410f9e72131408785ba8b3b09b40d7451f8212059a26ac4a701ce15a434e849704b6416c65f44518aca009a167c6290ad214ac52f8a6a85470f0c22841af86961b0a0d6c5210545069e105833506ba181c2b48631124a189431084d5059e147a06fc0df034e06b206fc60706722554106836304de056c53380df055216542ce86d104fe15944ff40df822a043418080df092d06b6303833912aa08341b1826f02b6299c0d781ad04fe0c044ff86fb092d1e2606082e5034e3bd45c6820d021202440e8902e8f0f28740cc451184220c340b3851101ca02d23c2c34714291e0e79780f28e8b1c443a283f48f030264079470b82221c2c288477f8a4217d23bec57909ca155a3a4c33d041603043a4422584160f7a063c35f02b20cf410580c107be3bec29b80c704491d1610982588e17042c33cc0e101ca008a13ac1cb128619ea063c0c701c2039413a404d8002013229bc35f02b20cf410580c1004a19943a485368a230d7c12d906303a602d2146c70b051a0f7a24ac35f0cde1cbc7688495061a08440e980b50e8a059a16bc4a30cf10a6e14d82d719aa08f466644ef89de0fd2087c511021d1dee04a80f28ef30454011446188c2117a2a0d03301e513be2a08324847f3b04727823f19dd0a6e7298e19047633ca00ec4ef00390a3614d828c8a270d5c289461d8a1a18723bbc347100d094e19c82528eeb0f346e24773868a0d241a388be8bb317647a147458e8a02ca3b8c0f30182063a3b7c3290fb10136105804c8edb11e47d2476b808e01145c68a9a8ecf396c71081e31bd51d9671d8e0703ce30aa3b0c5c51dc91d6e79387cb04591af635e8d6c866f0cdc55947598a060ed2026c1d3009a0c74192404d84ee075402646838c0e1a0a3abc4e519511d4e2518a848e13029c82c45e380de01cc802441f883e178a230c70908c11d1609887448bc717142f141ed83da10da3a7cd4304610e6e615839b1cfd1d367d1845e8d030574340474b9a5631040a38d7a8e9308c4277822a8e8f15e428c81b68e87083c53f45438aee14642a1473f821a2d2239dc41908be01f47d245b98a5216e205cc4a3017116e623d8419094616e44838629038e3bbc22f44df8bd2))) (q (q (ReplayFast.packedGroup 6 0x143c0bd450d86560c7a0bdc32b02f6233c2a8817b119e0d1c286853313be0cac05c897b12ce2762286c2a10a1a0cac0bf8785119d14ce0bd832b119e14cc2a8ca5713b514ce19588cf1dce14341a4837105421adc24a897b16e627620bbc1771bfd144e18583090c91143e0c482a1910a0a840c688728543143c4428185107e127c289888706560a8483d450f910a220c40b850e8a2722143178513107e205c13e88828a270614442450f830a20fa286c9a5031221b2279c3f50a7a1f92278cd93075105ee0c2817a899f0614044447989e200ac21383ef0751111e07689fa85db39d473683c51cf50a16285850504b6261c66f8e7b08163a1211cc8bd149608644c7832f12ca219c4c5907b0b7e1adc23d866f02de04644838fa51f5626444c180c3130e200413d85291e3218f43af893908f20bb447f421984f613cc267896f10ce194445e8551070e262c10c811909461d4c2e5876d20ce260c2b28ddf1b06111a10cc4cf12de28844b488670b160cbc54389830d721a8410c8285047224e2279c867030e26442ed858b065e25bc31c8eb70d722cf439385590a661832267c18710cd04ae4358871108e04ac44d44cd91b222f466788e2899724844cc819f12b10e8603c8666870b21ec438889d11360cac1bb432d933e27442d389ce837f21c40df8866863b0cac198894685f721ac193887a85d3203c7798a42815302a419242e3869a149c10187c684ab300c38a8bce822b143c6ef40e1874218944d54001831a0002026c60b0d110006000818710d6095408a818703060384026800105d6062c2df85a1113a211c0ba884f112e0d540cf81230d1e19dc39a86150ab21a1c6a782d51a6d09560c3800110d6060c0c38847030e038444e8187022a16843d187330c96226c2c585de83773d3c2c589ea81c318c40c381150b92170c2b4881f1115013602682e9039600041ac83850d4e0c2c18681830f1619ec81f80ef040213ac0dd8b750ec20662026c2e906b20454070831b0f16084c0e5804d030600042ba905b01de080417d85250b8a2dd40dd40e18aea40fa026c335099a03b4070804d1e09066e078880d0e7905ce0cd8ad503c605ca08ac18d022a09540c384ed113a00040c3886b05d2213c175889b05c605d42c58183108e2bfc44b88911116067c3ef80051be62004265869f2092040c52c8f9885c7061c40c888a84ab0e0c08ac18d0306045440981d3099e061c12a86350c620b8c4278847113a226c537858b15fe1a7c3928f4f112e222c2a2881b0f3e05d4098832c85c706340c3800110d509560c68115099e061c00086a71a9e05d44358bb9109d0456000835f030e15d4353818d070a0c2c16c81cb04aa213c0ba8115177221aa126c829165104560d98f87008e03ca05bc5730f3d000642b857500021a140ea811514f1000600082d50ea215d442b400190ae0b8c1af8acb0aea09bc17181830002045428685cd16623dea000c24d0a0e0ccc137824d05c60a942bf84f300020d7c34485f50e2602dc6d9424d86660b8c66180010d0a29e40e981d5063a144c126811584de0b8c598833306be1c1c13782e31662060c1af87a71ef6045437e475184de0b8c598833306be1e9c3a881d50e2604a43bc471384de0d7c383c00119860a94279831d0b2a1a2237dcd4f1bde332c20580048b2f0d7c3c6456f8a9615cc2b7405380a6165a36dc4fd17e9014e52e80531dc119667388d650296307a1a9c65912de0d4c4e8465986920d144c8419b833637fa328c17f10cd1866420901f1111185e46587d112e116966b38c21029639da13fc27f05b115ae4b788bd12d21456195878489b70ce437d42a9855209bc17e446d96ea0b7a1d0c6250242234a1b4c3210cb10c7e2d282db869226820b5c16b05b50a8635b841908ee20420bdc17f110905d60ba8837030a21720bac85d02ea0634429417582f6217c150886115fe216c42e847702e90a8642e862f10ba05d40bd847710be2164150885a85b7048450042a1868e2174091901f0ce619dc374873520162184240885508da16842d4871310a105ee0ba848310b905d60ba8853068e21741958a5706e2216c35b849f0832204416d886082eb063442e415397c235a40a68d0080030c7c00082a081c705fc44d408982f60da4252808902fa04d4097817f0b8e1704445838101b61e3a044c18307420da425280e301ce03bc3838ab102f6170441a80891e9615841e082fb0a4613a432882ab0db502261d0817b106a17042d08369094a2ac407380e30e0e05d407680ef030605fc30b85770a2a15ac427882d0112054c27486190a61054e39c85a10a2e417426d814b02a5022639c82ab1fc611541e1851709b602240a588151cf9136e6078bc9184e136c612451582ea03b4073818302fe14b41558514906b060c17e85c70b8216840ba817f01da039c296852505560f042b08f4b0aee145628a846b080227ac0a9c87b14420cac0a948338ba618e44da8d8a8ad7273c4db898f0ad624b23e2ca2b06e119464df897b122a15ac4d245af92de06fc4cf45438af207ec27587c48a5f0c2c55744e196e622421edc5f50a85068e4b78f43138d00ce1e7803303ca14bc270890507b6194c3288f230d7e068c47a85af0ab920561e988148aa325844b78965117906a62a881a8809b15142a88059009910462e584109063) (ReplayFast.packedGroup 6 0xf946d08389007e36a427d8288807f0f141c48da90ae236ac20383d31ec600fa115ca5b000a1c1469a83e104550a1e2ba8db084572fb41e681471b4210b468341bb85863f3a0cec20b037626b40ce8809111506761a1832b132e162c136837105d21adc445819d0a4e080c1ef41bb8416222c178828703760a343c4898304ca24720ddc2f1132e162c060832b0bb637e435c86a10e4e05c40dd810304550bc61a3834511aa0a960068982850f030419583730d721a844fd8171132e040c45d858b04573c1c143420b92a606240ba40bd8c720cda00ec26f06721b0410580bd19920d7c00e822a82a305443b2892d125e19fc48441518eca22aa0a7c35b031a061c4238529030e062c0c6887105e21abc31a838b030e0cd418a8151031614ac227818d06260d0423a8083024214640db8593054a040c0a744759ffe1d6c2958ee308e9113e0c6818b0c6a2b64771882b0a52113c0788475909e1ce4046851708e70974611446f84ba31220a8c46b0c6a0cd41c5818d030e0d0418982f106b6166c23d82a50206211c0a88896884b3aac1d18e96882f273c4e6900b13a10cc61988174882b2274208cccf11210f5e48689270f9222aa1e1c8bd0f92262a047c3c3011d0f561e1841687a70f0c20a439787860e5a1d9c3c308e90ec61e183b2875f0f0c1d8417b87860eba045c08b02f50f461ea817a879f11cc0bd43cd87a605ea043c08702f50f2e1eb817a879311bc0bd43c7879e05ea1e2c3cd02f50ee61e5817a875b0f240bd43a3878e05ea1b4c3c502f50bee31482fa86470c8c1b4427f86c609fa1cec4a308210e2601a881486eb018c36d4365894620c2193c3550b3d0c060f0879885f70d9c2db42ed814e1d12166c985167a15f454442c589d21ee200dc01b0f550a165ba8f8484bb0f440bd4257827203940e985968347068c4644239847225820bec7a11272099447941799f4a10643a641539e2e0e7416c830b0e9d05062d986e4826b08543cd824c8267087c26e823b04d21a6434b86610d7e12da097c4ef093904b620f85c50b02417c1f886fc823f02540488022822b004c00d809a821b054c380814902962f52073c74b01ce05240a68be48043008400d80e881eb312c5ed814917d1039e6958d0302962f62071ca471ab503461d6817a8197307c6b281471a39027627c809d18d2087c64c409d843a08846e7409797e608745e5400d86ca039c0c28183001a2bbc2528af3011204d4097809d070203d407980970ef60454024880d02f6153c06586391fa60bb2065c47b1eba146441740978f0203cc04b84c4813b06140bf888a801b05fc0c1818501ce08d404e8497023e18e400680cb05fe0a1431c8cdf1c7639ec06880f3185634fc42781e91b7d03460788fe11bda322473689111ce9032e0c280e7013a125c0c1811f0c7214b40bd83b90a9612246e081ff0bd10036073809d092e047c00687e30a5a152a006c185030605fc073809d092e047c006884f02821e1c1b2817d1452038c2459021145203c431c817303a6075406880cb105e148c3d940e3830a060c0bf80e7013a125c08f800d01e205043c3863906ca05f4247815b0096213c0b981d303aa04a406880230b9e08447e78f0a81a3074c09482730196168416480d11c7500360c2811f0306039c04e849701c605043c3863906ca05f4246848b02fe08d407984bd1bda331c410800d109e04b40868794825b05ec36b848908e601c43b3400d832240843ca817b091211cc6c08ca519f61f7469780f70072003208fc11f06ca039c04e849702fe060c0c2813302f20bec448889d112e21ac096837505b6156443885a11efa3c4437d884f033e05d20bcc185030605fc43d408d811a05ea099c36501ce02740be848b092e05fc0c181850f0e04cc12e852906360c3429585190a4220bc2c98a4120561faa099c31d0ab204b208fc36501ce02740be848b0a3214842ba85f7023e20bc12e831b0b0904b643d8b3d1139034642789c504ce0cac16d895e819702ac3ec8022813b039c1b280cb059a02745ef812d0a32034409985750961034628c80e701a20c040bd836502f2244c26f811f0c0a3c5a0bcc2cd02670b546868389098220ba096c0cb013a2f7c068830102f6061426a8183091218e426f40d182f606140bf80e706ca00443d382110cf6095c16f82c7109e02342ba8c2a813b032c09984d501ce0d941e180d1013a1e9c108866704ae0b1c16a85290306061407382350c720b12068c0cb025a04cc0c284d502f205fc0c180e706ca056c180879507461f9c07990610702121427986390a3614b4291884f105e182c0b9842505aa32d2065c0cb00f603442968fd70a3205060c18185064e0bf425340d1819603440c2817b028212242a583bd03be0c9c73b8e71079a07dc6114141819614ac0a043fd85763e7a0a0c07b0a323f5a065c72306ca039c0a08a0d02f205fc0ad84b1122615a42b185670646082c299854b06c214ac16f80f3019614843f6841b1a1a3cec2f883fc8a97060c0c28639136a174c24483bd1d9914ce29681830a6614a417e4533830a12c42b481830a52129e31c89b517090b1673d8e8b19be39d427f82c4864f039c2b484a7092e32fc12d416b84da0d1c193816a8a3f162c23885e486770cec28f42a1849a22d20bdc2a1031205ec0c389be8a1f152c2b0857882f7)) (q (ReplayFast.packedGroup 6 0x2a424e4183879a0f2c74e417d867e1a020b4ce7918520f14739415589820e941fa414f865205d209bc1371d360f2c61a413784ba0f44623412b9d863a841e68369189a296c75a410783fa0a9a02ec05d1c82393c1e68c16820b22ac490892f16e623fa06fc66f0e5e2614266408993c6254c46a838f130501560be896f128e098448640299306098c0ce400d820a2244006886700aa22742ad802910f60cac59e4055835a0ba444d802910f600344338345065601540ba8897011221c423883710d76037c325886b0b161792044c02910f60cac54386b70d4a1b7409285a9001a219c44885eb109e14b406883c908910156014887b00aa2274082800d10ce11a4448405580aa21c4014887b0112219c05c800d112e205c42340898112211c014887b04c61da44484089811221ac02a88710f9e197c4454089820e0154438812b10ce02e40068089108d04ae083805510e200a443d889102561d4c09b8559071e211a095c02910f61dbc35d864b020e015443888970112211c547851f1135041e014887b113a0d246fc86b70e5e0414006841110cd0416014818e811300a443d8965112d0156014887b065201543c2884680ab00a443d800d10ce098c1a182ad065201541b786b70d4a1b741c280891122225c44d85a9001a219c09284710bd61124427852d01a10156014887b001a219c131834306520dbc35b81ad0e5e1052014c02910e2053c0b48867001a211c1a6810510d60ccc0908107113619fc44e812b0cd23d1433986770d521ba439a856915ce0b5c31882ef1fb2225c09f884f0b423e5423882b90206055422481bd0252079c0f2828d04b619e414b805501da2a741ad412b869a086a083c16910ce0414357886a820b0414014887104f605a4433800d108e0d640a78331113604ac44b82b505ae2272082c02910e209b40b48867001a211c1a68359029e0cc40ba875d024212e47a282e30ce219cc33b869f0c861aa439a82030412081c15981bd0a0209640828559109e412c17a889d0c5a16e43d2410584da067c40181c1050208dc08381050c8d05a6014887102d221ac136814f02ea0d2c0c188471e7a19c40c5416982d2226c2c78183108e053c0ba8205005221c41a5833106ba22747a286710cea190c349889101a6156c15786f082d3176c0c18168829f060c0148871029e226c423867f113a06fc0d38866837f053c0b4c02902d2211a0a7c14f0052060c43581bf10ce089c295884e844f21c442383411e8a40642ce41bf837e0b3c44e41bf805221c40068847069a0d041ac886b04da3d1433986a9056606f4548418b9e862242014c18b0052226a0d7c3cf0bc9062e1ab8635071621ac0c5817505d60004433852b109e067c130830082d30d440b4889b10e20d0433f889d06ba18c444880d31e8619d433986930d5206bc42782ef10d604ac25c825f112d06be4388235037e17ac11381ae8053060c423800110ce138444e86311e8e00a4448889710d63d0c238858b1d9e19ca1adc89b000221c479f889d0c620b5c276856909a10d064388121108d0cd662383ad1d5d0ba609b84ce85a30984168419d938a06744f542d1833e00fa144c6391ec10a1e31c8e3a84872cf4471423389f6101c144421990563c0a0ddc161021906c62749002828b3b840a28436830327e42c5899c814719944c9408f8432263a03ec91f1245017602e83cb04ba304202ecc1507a238fa02dc05b182a0f1c723405b87720f2c609404b881613f41ba82430d9d00fe01f8da705d22fb402583cb0009012e05185db05d22fb401f8da7029a052c6838d351b3e012c6d1805b1b5e17741688db11b5a1b640ef838305321a346c6848705fe0ab40f0855c80b7028c01f8da705d22fb40a58d351b3e0b2c2ed8db1070614b417e404b807e369c1748bed029634d40a68d0701f2367c0258daf08ba0b2c586404b85d22fb455f85a3007e369c02d814d1a0e052c69a8d9f00fa012c631802f0146176c2ee8db11b5a0f741c182991b420bfc0f083971eca023a02dc2e917da016c02e8d351b1a077c6cf40a385d22fb40518d35007e052c6d340a385d22fb401f8da7029a341c6cf80a305d22fb419a8da3050e368401f8da7087a10fc6d785070be608cc6d688cd0d921c3c0d8813f0baa15ec38b827b0f5e06047bb40a3866a368c0ef8d8d0a060ba45f6805f007e369c1438da106820f42025c0f9009609c401180a31f9e06ec6e5433585d22fb401f8da7050e36841e8807d20c20ba45f6803f1b4e0a1c6d083d1006a10f419a428786b60f746d18d9f03be363428182e917da017c0028289080e0a1c6d5428985120eba1adc2e917da00fc6d383c71f46368a1a0c3b106b61b5219ac33507650ba61a0800505d203bc65b817b14b6368a1adc6ef076505ee0328409051205ea1a0c43d10410cd63768396836300fc6d3843f088206c46d742e9807e369c1748da307720012178c49f1e590ba6002803f1b4e09742298da0851b00fc6d384411a6a36ac21e814d08e2341c37980f91b1a1aac65b825b081a090c4c4422ba06e1b820d8c2cb1a6900fe01f8bed036211dc41041b1807e2fb41f5822b1b4606c46d08369000906c60028d9f007e2fb42268d8d00920fac1158da303fe06c404d850500da36ac12d8cb7198a090c4c3403f807e0012144cf6307a500fe1158da3078a) (ReplayFast.packedGroup 6 0x38bc0f6845908aa35547168407037104de1b580e3017a128c30384190212186c0bf832b018604dc21b815102921ddc46a41518186056420c8e3105f20594145812e826f116422a80b31aaa03c477440b385f20bf4223812901e202cc0fa808082131064251860702fe38ec7a38b35041e063c07881610186306c68d849d029a2aec0528e5b1fd2071a082c32b02fe023c1318959066a22d2071c36b0c1e0cac31c834902fe02ac1b880cd0d6e1ae43378727130a238412185590af215147ab800d0b16111c46040bd93e202f44c8817f11c60cac1ba800306e21adc3378985019a038c29b81ba81c7038c497895f13da099c0dd8a33033e0dca071c00313e202f44c8835f02fe238c19581cb01c60b943ff8aca81c70cac0bf88e306ea0dc43bb8a570d6e1aec08c89f5001a19bc325898513da03341db880b04ea27e40c085a1079e178205ec17f0bb2238a055c32b02fe02ac05e88d9117a156c12140bd817a02ac0dd800301c605fc29581050f6a08e43ef873716e6099415c40e393062dcc4f140bd815606ec1958375000618e41b88b3d05b61ae42ac85a10e4e15e42a28f570b0e32d405e8983033a08a44f140bd8c72207c519850b017902ae0dd832b06ea000c1af853701560c9c1b88b3d05e61adc2ac81cb03a63b443d3821301c618e417f81090faa1df2071c35f06ea0cac1b886b71da20cac17981d505dd02ae00181bb065605fc0558559048502ae29b817f116a0d7c82d825b0f4e22ac0e98267054a030c079879306761e4401f402591e623fc49782291241000e0bf8003133e2744464802515522732012c00313a205fc464899f01c6054401280ab068e023433f8f451ee6273c3388103001a1a84584899302e22bdc18289470b0e2402055c52b02fe000c46489d1133e19fc4e74025800627440bf88c9133e19fc29489ce8007000c19580e3037600940558346804b05fc1338265065200942b540ab837606cc09b8003065605fc0558329004a12642b540ab86560a240dd8003018628cc09a852b05f1000e0bf818f05f6151419580e302fe0b5c2a483290006098c2b5400381c6099c1a381b3026e0cac0bf80ab042e23145b1877705e61adc52381cf039a19bc39783b71e3e000c31c82cc842f28cc0718137065605440bf8785118205fc6dc88dd083209b41958a4316ca0ccc35c88e10c1a085c23d85870ff50ca60bf88b50f0a24fa17dc55305af0cac144c17f06510a1e0bf88b51e8a24fa071c0e303670a1c4e340e381c638ec0d98638826f05fc4e888e30a2a26e2071c0e30c0218e2071c0e30a5604da0d9c52b01c504de0a8817f1caa04dc6b08225065606cc47188c506ee2382112c17f05ae267a09bc289026e396c72a834302a205fc22b8fe91c9a3994196832b06de1adc39782fa83670cac6db83830d6d038e1a381b3200205440bf80e3133e271c4e888c9044a048417e8331069e101c204901d20950d3e0ef8d5a81c70d1c0d9900102a205fc1958287044a0bf41b786b70e5e0cc417d8e550c0617bc0ef846501c50cc60bf8e4d0c0617bc0ef8465148e356217dc17f080e184c4718785137108960de8e2f044a209a143c32b02fe0bea112c407081238d406e8cd2837305fc4d7812111b106ce0bf81bb066238bc1438df5069e267c46485af024235547c5836d036608943a481b886db05fc464899f02423554584813e836706cc412803e869f0cac0a8817f06da1adc397838311b2238c4628243099a0b6c47c8559080e168446e825b1c5a0d3c07784570e623eb21c1c32b02fe0bec3c2880113710cc60dd82f710120bdc0dd8a3302fe0cc21a3c17f115624244868755125d0d16523876285d3314c76383c51d7106ee0bf818e82a305fc1744137826e0bf431c817f031e27542358151100e1fcc079807b037505460bf8150826f18e40bf818f13aa14b409b89fb146606c21a1c17f148e04fc419410786d20f147368c2b085610b408341c184ca0702064c5530ba2032438f433f86ea0d1c1a28343067e1ad481c88c486eb05fc7ce4373880600fa1aec3cb04ba2fc40f18c0086b71c7410543578a620fec25d434d87960ee412e8c2c8503069c140434b9af2110c75e434187d20fac25780f1091a0ffa19fc17f11790cd61a2896686671cb432787250cde2a1c7a288c886630c744e2832991aa1e144d64301830e0032152c26713da278c46a81c105490bee4f889c7135e3b9c46c42f584ce2712177c7cb0efd0bae1108bc4841f063c4fd82f8832f083c0cb8f1685d33d347ce88c8817b02f404742e393a2271c2ad896e85af0484464408f811e25820bfc17f00190b3e17d853b0d350ae6265803e856b143c159c4510e8d0abe52580b914550aa6240842d084610ac7e4412f815204ba0cfc95f125e067c4ce4297852e109412e83b91d210a5e75f8e9d06d23ac2111c22304150a367348e7707a23082140c3351d3508f629a823d09fa157a035c06b0eb1097e12f8e95185e0f1c746425f84be0f441d68ea884bf30dc1d18c40846f088c5e342279c8a12b4720421b9bae12b46e6420984ba0f3462984ad1891081e526907a82ab1ee47c084bf02aa006478f42038aee10120f2c2a905fd0706195871a835b06b462441bf9aee35ec1e28be6835b0f1475841a7834e0da41e28c34834f30fc1e68e9283173e347ed86268153)))) (q (q (q (ReplayFast.packedGroup 6 0x7e00683010046007c00186290a1e14840fc82730565007e05b801e804b0c0400082e30145007e006802305ce1dac000846304de166419c800d060202cc011809b00e201b40cb8fff011e2712006c00d00460c0400f800302fe1f5a00fc00d01660c040008055004605fc31485b9021e0d12006c0b30602000402a802302fe007c01285b900520cac1e18d4f065605fc01f87910f920032012c0250053007c1808001016625bc4a389931a9e0b42012c30101660c7400083530006007c02a817f017a0dbc11c86b7038219bc46c8985019a023a00fc0b3060200040bf890d1156009401180b306020c7400080550b720c04059817f07ad00364ad82d11335000601185210a52000402687f70602000c2df82571e4200343e58198801b008c28c8521009a1fdc00185bf0af202ec592841f1fe60f6a000c023009a1fdc0288001001a1ed401140018166000400680c71a9e00a2000c023009a1fdc000817f067e02f41958371003e1adc0638695108d007e011804d0fee0cfc18e83710d6e19bc05e80b31a9e05fc0478b3d019a15644c28579115622d400f88c0805305fc00088c9139a048c011804d018e02cc4128947121a02d401f882100520bd411080c30bfe02345e240299b7635041638028816b013405d8563016a008a05dc0230bee15e205bc529004502d62b38360809b02dc05a802301660b3c00183590a8a01642b8864d06360c3429085190be6343402640b7804602d405982cf000618d41ac8ba3061a15c432640b5816e02d40ea8001004640e40bf80bb017a0cac3e580db064e235205dc001004602d40ea87cb01b6271205bc571004617f430086050a5202d416381d50f9602dc78c80db08761c84073837b07960ee461f40b78e16003205ac571016a008c2f980b906be096418d8023016a0b8405d835f0bfa107c05b40bb84b6039412c831b004605fc09e80ff0bfa161405b40b98a32008a05ac023016a16f42b38812816b008c1af80b5016f14842b887bc816b16d477240b38a56008a055c7cb0045029605e8a53011d028e0bf88c913a21e5c4e6408f815602f2014cbf903ce3662011c00d0052061c04780a5030e008c014822502fe23244cf89cf02b2264c17c832f04da27144e380a312de034c78e87bf139a15b43418d5519a60fc40a140a38052061c4c98023133e05fc46483670ad2028c25c89cd0b422cb2052c02300a30c040014023801a061c01489cf0376008c38c8725138a030c51989930b163d3c2a28a51035d008e0dd802902fe232401189d106aa1cbc20b84950e19008e180805100520c744a3800d139e05fc464802312de0d4410280b31326162c0528559138e068c06983070cea19cc13586930cd609244e281bd01861f0c3fe80b5139a3d1c09c8131016d02d608c817f087a11c43dd8782814b00340bf88c906c61d4c4e68f970ce21c9c4e280c30f86029431340b3801a023e51989c4804700341b185690f4e023c4c9826f088e27ec82d825b017618440e985bb0045023e05c89cd0ad200342c5808f138a030c3e1869d014b112c7a7408f84f605fc4648123063a1c94395866f0d4605bc0b68303019a0a0c82d882480a30c04028802902fe23244e7800d018e2024060808f02e20d440818f95139a128c3a984190aca15bc05a8151083e1002028c301005205fc00680c70e1900a6014832b00a202260bf88d514ae27a2028c00d011200a4195836b01c602f40bf80c31466163405280c90f861f1409f82f90166130c35b8c5d1efe19bc1438135043a34dc7bc884d00a22a72064c36b01c602f404480c309da1a742bb902c814b28cc061856902fe046452387c30e1614444bb85830a250226014836b01c602f4044800d018628cc052810501660324246902d1e9212241de85771cb503263e183630c4e15d431140b382fe291c09f82f91aa9029651980c302fe25f42fc8a630aa6174406487431dee18f4415831b041a12241de818b0216047c07987bb100a32b40df827f148d0226195817f11aa05fc52583710d6e19bc52b898513de034c4c5402986560dac07180bd02fe0abc1b886b70cde022408980a5016600a205ac0c1067a0c8c11840b386d6038c05e84a302b2181c20c849d07e2030c51983ef020a05c406485471dee02d421683c10e75029625180b906ca1a742e080a501861f02052c17f02210226059836b01c602f4084832b02fe0abc1b886b70d2210642518607001a0d8c3a980b90b9605642ac85610aca15cc24e80a513f6023c0448401026e0fd438882ff0032334c12281db0a4e09046fa40898ea6003425181590c0e106424e80a50ab20d8c0bf841f04ee0544097833d0111054620c83951b2a0e9c215839c826f05fc200802703520222059c36b01c602f405985750211029606180a481670dac19580e3017a05fc15783710d6e19bc08980b3018604464d68f4511a902ce1b580e3017a05fc157811301662cb418484a30d3a042419583710d6e1a944fd816705f2023c088857718ee38d40bf8e331056414401f824d0542068449e893f02421672089c36b037502ce1b580e3017a042430d85c70b821064251860702b202cc089827902c2058c3e0812e81670dac20c817f026e345417c82fd041e28cc05d80b30a5a0a52059c45908aa02ca09bc36b01c602f4084841902fe04dc4fd820f1c6a) (ReplayFast.packedGroup 6 0x1b40358577189901ae6ca806a80db15d42b8902d011d00be017805f80f23c82017c00b00da0f14727802f172607a40f380051c2a01dc359402f80da0f140768c9d010e00f4026802f00be07d473b405f878a393c75f805f1c2a03ac76085751d8500be1e28ebf193a393c02f800b005e3c9c5c5902d19ae023c70a857501d63b02017c3c51c9e327475f8221005e017c00584e9045e001445088e909ba1d0411a8cd71c2a140c07581c51d8204840b585750a0a35ec4738e7701a6258c29840878aee3b0a036cea900da06b42bb8eb480db39242a280ed192e00bc005803d00da15d4047902d1e4e3f0c6e686c3011a08d43a0406d9c9203b464b82210a8a00bc5be800b09d200f475985790732029470880f900ee142c6ca80e90d6614c411a813703c21d02035cc41182e31246258c390a6a13ec20384130dbe1c0c11e855f180e08d4402406380b6018c002806b078e311460286c7188501ae7558c371d5a135c707406387960ee412a8c3d17e61b1c61d403789c60874057400b818e00dc00580f90255017602e811b023a1f8202ec1930c8a190434586630392048406a40398812019411d872901b204947c786d300d500de0058185006e03c407680c102fe023c28485770aea059c78c88af0072078404340398016061407680370182023c2ba80f102fe15dc78c88af02ce01742a38a2902da022c071400b818e002c0f0804d079e0f24031825d015200e428c806d1f32030a054c17f01e2061405280a913c9018e0bf80f1030a0f241e7800b03c2009401e804d00c604bc1dc8127014a02a44494127818205fc08a810f023e117c037813b059601b2031c3c9079e07840bf80cf021e00e43d680c30b3610d400d809a8073043c0f080c3086a3f9c036400b804a00f4005825d077200e40c280c7079e0f240978063021e033e052889880c705fc0318d6f029201b469281ff0dae07cc00d40638d9610d2005c00b007303c4031403781e23f440bf400b818e054c0058c9507463232005c0cf01e600dc03881ef03ee00148438039043a08d413486990cba3c8c0ee800b19c5033e0778063818e05fa01bc0f3019e38246718063006e00e46938005195a296c03640638476027c0318127000a08743a087b11d2e15c474c41278476331c0fe8047042a0b7c1348d71024e1a5a067c3a30076033c0028cc703fa011c52d821505be383c6748d75013e08ec093869704d1033e01d8e8309c6033a0acc773029e0dc2043c05d011605640c78e0b18623a7c043804b01d633940768c8e82b300142a18158831f0f346038c4b00960aac5e8408b81161d020b3ce9d02723afa045c08b008230c2071c0051982379c6cb804b1bc9031e28480251fa2030406980e3018e059c05984e70a623c6452d8f2102f2063c00d8dd905ca08020c7c167018e0a7c00d418d8fe21fba0c5c125024221120c4cd7306d235fa0c3c0d3077505c635580e681f3007c07c817f1e4e3f0c2bb804f02e103e607c80ef01e2007c2ba84b50aee05c40f7825b115e25fa07cc0ef01e2007c7278ea9193a33bc032809f0e4215d474a823f1d82103406c86630cc21b142bb8296815303bc2ba80a91d522d2c67740a98e420094078808900d2061c059818902ce031c2f180c9026210640228f8501f20a3c14e8dd905a61bf405880a88313141c0644187879e009444c4163879212d41e480d11d51054e0b18152830b10141ff8577091a023a0c0c03d08d904be0bf80c116ba2d7c0b380c9018e04c420c85e3008a03e4233828f05a604ba0bfc25f069a097c0bf8c3106d230e20bfc25f078a0f347474171845e0d6a0b7c3d5202e2db20b6c05d071a0d745fb415f82be3be20b3c41908690596098842f020905661468159079a11ca0accc1d079639aa036c15902ca0ee403641659cd20e8c737416382c60ee412e8e3c82c7391c1d18e3e82b339c473b83691cd5054e7248e4f06d23902000c341000105463368000829b089c00041458552000209cc209000104de10d80008263411c000411f84560002089c2f1000104460a28000821f40dc000410b89e20002029c0530001042631f8000820b18ac00040ff92ea0002071c4d90001037e1df800081b70e4400040d384fa0002064c6ad0001031e52e8000818740ec00040c1893e000205ec477000102ee24180008173120400040b788fe000205ac47d000102ce31780008157128400040a58c660002051c6370001023e2578000811312ac000406d84ba399a02ac4a900010146000849f04fa17b40bc404d831a000201ec185000100a6000881d056100960c4800080470dec0118a0517d5008e0a6814b1a09007e2568000801b35b42208e74800713d44984001800603b4180817f031e003400080b300461b0c01280290b6220242c8801f1ee90096180800106a600941958fc500060334000817f01bd0096180817f00021c32001c003001a0c040bf877080070c04011800d009a000c3a38559005200040bf870d014a0cac121401f9a6614ba001c003001a008c0268029004a02cc006801f0e6e000c1958088800702cc0008051000601c484340038006008c2df804d001a02cc16e8139026200f405c81b71056054a028c601004501360558003803e003418080b30046000c314850f0a4207e40148d0d06160c4c18d879d0c4100a631485210569)) (q (ReplayFast.packedGroup 6 0xc4424e87110af214e42ab40178016007c05c81a7017202f47e8400b817202f47e8801f0016005c017c0b90501005e005801f007a02f405c842d005e3f0a005c0b9201e02e407881150076026c023800b0da2012a005c0bb0172002c27281aa801702e401d809b017a37b40c0804d0176005c05d80b909ca0fec29885fb15361dac18a800a8077007c05d80b9007603c42bc85050a6213ac3ab804b89a6082a024c0490446325462b86f518e901267558cf10dea385a01dc0bb017202f40c080ef01e2007c02b807109ca15c4298829b09ee386c0848d7f19ea328404f803b00b9005e07880ef009a33f417f80171042321466e8e691cde1bfc702402f96ea34b2015c073030d004e05c842d007a02f47e18b75009223942d680128043015400f83a5084602ec05c85310a0a15e42a283f700b2179a009c42d017602f405c803d004a13a47e18b750092032c1e28be106ae00842228012804313a47f183fb02d1006672583691c85005e17f8e2e8013008400b83c5078e3afc00480188043002400b8eab079606b400cc01f05d1005e0048c3b18860ee40d6801f18a500260048017003e006462183d11d7d00661c9818308dd005e00481391d8d00260108f19003200bc00b80090a123f447d182ab017a044c1fc802b01a63f8c2ba81e100960f2c0a58d7c8097387467b8ec91d7e406c651402b816e03040a083ef0f9900867e880171d2e02f40c14019805e005c00480111fa23c8400c8e97030600841fa853d005500462d680c102aa042c008800f1e3e132425f842700a500be5b584e906fd00ae74b81830053007c2bc402180120f9a00bcc3309d2142400b81b50751005e2848a2300123f4478c82ab018230245e980bd02260fe4621808f00a22f342ba8fe3013e313c0f081c2802b345c1b48d188027062c437400b85fe155417e4003800603bc00a80170042004c6f6800b004a00ba005c003001601246f48089066d00860058003009237a4077825a802f005400580030e4215c4078902c802b002c001804901de37a4047857504b600940098ded0055004e001800b01821c8401e85e3083206540348113002a05e47fd83ef0025005606085e30092057c0b286fd1e29000e00a80031fa2029400b4003802a3f44001801780ee3b0c62683c51d69000e00a8fd10016000c079804f1f8613a4044857500d200841c08017031a06ac12d40178016000c079804f1f8602240348021070215d400a8fd109d2009400b8029005700ac457802f90ca058c431402b804a01e2014c50b03a214c200bc00b000603cc0278fc3011201a401083810aea00547e88dc3007a04fc040850b03b207d406d808b0ba600f409f80170206043200bc0f300420fe400b86f908523482010c15d083a3cea00bc4e901e6013c01283810102142c013841b04e63cec08b8a8c802b002c00180f31b86013c012803d009a030420c80d300d213a47e1817900a215d479d83f9018a141c06d831702ba0c8402c86f9084214c405086f703c2118400a8a7117262e9c0258afa802b0f3c30b814f002e0054424401792d625044d8846913750056773889e8007017c00140138a0e00aa001c00b007a00bc00b8013002a154c00a854500b200f40018021004a03b401780170016004c036806b00520e9c02d8609083609cc15d81170112008a02dc00b007a00bc00b801300b600540318003001613a401383c9079e14743e9892912ba09844c64063802a00f40178017001615240094015807a000c010802501da00bc00b800b002601b40358029074e03346ca879f100a015c00a806700b6018c1c683cb077209540f18bf280cf00bc63381fb0115005601e8003001600bc00b801301da00843cf9025004a01b40358029074e08bc0338a7d002a32b40454015886e0054086406780361b8c0fd810c8007013401e802501da00bc00b800b002601b40358029074e13a406680e50cf204a404b843101f63dd4053806701520df4043800304322132001c06303c20bdc001408780d600f401280ed005e005c005801300da00a41d3867901ca025c07d84311eea002c01e802f002600943e9808681530094076800b007a00bc00b8013074e19e4036806b0052039404b80fb08623dd43e040339a8e35e46a98beb00663622053c50b0496094430584010a9a05f204bc41d02024084189831b04b2142c7eb81f5021900a600584e900ea04fc7bd813d0f76107421b80970a16072c29887cb0051025e40985fd010f0f241e7889880d703b4005803d005e005c009806d0a0e01ac03a813f1ef604f43dd835f05aa107412c8437042600aa035c03d00d600842d080ed001600f40178017002601b401280cd07920f3c03c80df011617cc4fb8ff711bd01ae035800b007a00bc00b8013074e13a4012811700f2023c0558087011716941dc8658810f40ac2f986b080f30f3c1e480ce80ef01dc1e583c71d5d01de61f83b9188d01ae076800b007a00bc00b801300da13a402d80cd01ce04341e583b90bae40ac0fa80f5012e078412a80670f61004e27483a9058a004c5ba817107960ee45eb814917c5005e00584e901da00f406080c90262106428380750c1602c424e80a70286005c00983a71f160b4c16a82ec802f030420c849d014e01d437e8479002e0442017c05f00d603e40178c4c80d7017c01780ed007a) (ReplayFast.packedGroup 6 0xa6001803f003200a201fc003000e149428e860b00aa009401f82c1018a011401780d106420c5c003804d01da22e40ad83d910f100fe0018007004a005c079804d007a007c066802f01a200fc0fd804f020e39ea027c8790cfa081c422403f802e16240ba800909a60f1401f821f046d00fe175803e802f000c0038055012a024400b8423085610b40ca85250a3a1c840ff81fd0c163c3c2c483fd004a05d41538134802f012c07780168097007c0014017800603c400381ff0096005c017404b8ae2101400c4017802e3a12018c04d0062009441e4031804a015c025805306920cac1b886bb0cd61ae439386b70e5e0c7c001884501820144027805d00b600c439d405d8e7e210202dc3811081013e20c8003009e03cc2c38083086e10cc08189fd02c9012e0298057004a20e42c5832b0692000c3d4884501a60dc435c87271eae013c420854507e62c8405f8a09107616ac24d804a80af000c00a80251095014e01680251091014601e8025065603b41a483710d721c9c027858716422102027cf570a8a2944420404b818204b2013c51b004d01261f48046804f012411680268093139c2728150808f001c001404582ba1f6a020c02510ea2594444403b83d6010401a8bfc80730d2c75a402f809a009401780d3111e21dc01e8817108500be052802f004a224a017c0b3014600bc01e8025111e00e44e58aff118d00e6286881711b500be01c801f005e000a01cc0a3004a21da017c089003e0054195802f007a236c20c88950eee1e144f3811913662d247d285c50b9a05843e0402f807a0d24017811906560dc435b872f0112007c7d280318b4240c2017c01f070e106442188d1073e2d240b08202803300c4003801903fe00bc28280070a4a182c02a80b9007500be01880070aea00640ff80b9050200c405c8fd0803300c405c8fd10072141401880070a4a182c02a80b90aea15c400c802f00773f0c0d88423001e02c441180f280331c8418c81f701e203bc06b822f007600640228e9b0092395201cc0470062001c2b88129009602440fe80f10da200e200cc4d3043e0062025c031028a001c05c8575004a00bc03f8d83077640bc2a040478ae215d401880b9000e1c14292803d16ea0ea41408d3b01e203bc06b822f007601141118ca0808b088c6498369193500ee7638eb906d23a92018c575009a00b42828003021e023c2968523091e124401d803105fa09bc0228fe5058609cc013853f064a3f3c1498436808b00ec0168575009a000c296803105fa023c248848f0a460054087803d0a0a01140118b7f05320a4406183dd008e2904013853f057a05cc02540478592173c15f8f2b049e08440408378808b0fa40f98434806300c400185751cf61b9c73f83e301de003473a817b19bd00c601d8575011e123c001852d002a009401e802d16ea04fc22d804500621b2c7bd80f300f640cc1298f2b0c3a39ec7458cdf0eca39d4204807c808b000c08780448077000c2968575021e0134012803d005a0bfc01d8285008b10d41f4839a807715d402680030a5a00b417f810f007610d41f4810c807715d4026802d000614b417f808f056e009400d86eb0076030c1f486e68077000c21883ed01de035c73d816f1cd900e6126820a805b02ec2948002804302e46e14017880e103466e4015816602ac07f4013831235e2005c0b90185001e0038021002a03bc05c80bd0302001c00583ff092610142a28013003e00f40268055017611ac27285710a8e14c41fd850b0c3e096c00b84390b0e00e401688a3066e185c4b98aff12d900e6012803d029e1834396864f02b100b672a817700a2393200bc01501de02ec05c800b000e10142b884e50a62142c12d80bd0a8e007c02a83fb0c3e020c012803d009a11ac08181570cd219ac33786bb066e056445b89730d1e25b200ac013003e00ba009c00b003e02f405c8715005603ca005c0bd01723f44078801f01720a0401080078172007c005801301e2403c00b8369192602e405d804d0016004c05e818101de03c4807803b008e208400b8369007a001c6ab8caf043a10240278d4d0a06078c6d240078172013400f800b002602f407780f11bda403c01d802d008a011c410801706d200f467380b906d2064405d80bd0812027c0038015043a00e4688804f8a1614c43ab804e800f027c20480070dbe104a00bc0bd002600ec02388210322011401680b9003e403c6f680f101de060405d801700a635bc6708c8b1a4a018404f80f70c76196a029c0b90176007c00980f1017a37b401d8047009a00f40c080171042014c02b81a504f60bfa00bc215013a139400b4057802600ec02380b9017a37b4078818101760d5c3ab84e5013a082a029c2fd01c2359201dc0130172026c038801f201e02f46f680f101de002c02680bb08d600ec3ab85310a0a075c029836900a20ab417e8e6c80a7015c0298cec80af0cdc4bf405388163aea028c36919ce05346498e0d0812027c394403b817202ec00f8017002602f400584e50075012e485891b102e22a201dd00f1bda03c46338821003200ec025821f0415013e4ab8945102e22ca025cc9106d2326201dc21d0415006601d8223003100ee63c836918f5005e3db84c70af1004e00f804d00aa02ec05c80170856108c2168f27002606c427482ff05fa079407984db061e))) (q (q (ReplayFast.packedGroup 5 0x422b800e8003000c00f8001050213a400180070a3a182c2118055000a151401085770ff20164000803f0939001602684e90006001c05e8029085610b42358009004a1954006801101e608bc415801f007a033479381fb03e21b340078559005e046403a813f027a03f402782d90b420012008c0c52005003639081fd0b110026001801f001a000c05e8029000215e4004801101da0e847268221193500462bc8003000e02f400c805509d21474305800101e6108c79d8003017a00a40288b8e801b00940ba4005881e1122000c00500060fa4087803d00220014001800101de0f8c0788099001a00d2002c3eb001e00740198005002e004a00ec00f0066004c00283690086007464d4017801e0e4c0378cbd0055004e0078033002e034c0094017801e00cc00280ef1d26339c032840908261b7c7aa8017087a11641da84ff1d4d001600280231d3500ce0378186804700cc0118eae800b3954007806f1a7600142718e7b197a077c0218e1b1942078c10e80af01de33d200ec0ad072600741f5800f00560da469d81df1c9a384c6eb81e301de00da00ec0ad01de007475a891119f5007600180ef000200f404c810f07260034008c43501a61b2a006c11f007a013400880e113c21fa400688d31236270c020826504ce26544c0801d12a100360088441024611c400680390be6235a01ac00f006a047c00880ef007a00043ee89e0806b0f8c007402b9cea0da4736400f806a00ac0074035806a003c069804701de07840fe80f101ae011401bce931c9a33b401b8c9a806b034c007803300270114009403381a612ca009c04903fe39d2007c00f00a2008c61f400f8006003c009842d1a59008e0698044801f003c009c0510501003e1e28011000610b400784e9017601a435e808d028e2a546948fe3146a01540fd8d13158e00ec6878d830ae232ac0998008801f3f0c00780d3028e0eec69440119afe004c6b9801107ba35e401a872101723604296802f080e102401186e71b0e32cc2188cad01ba00ca008c035002635cc55b8ab90e4200445f583c51af100d60098d73006a014c6bc83c517d601240ff8d6c80a700d4028c0d31fa100ee3fa8578806b004c1cf8d72802700d4009800307c600d40788c5f01de32cc4888d78802700d41c983eb14b6004a01acbeb079a00d41c48d8500760f840298d79010a08cc028405387c235e43ba80518ae2361a01dcd6117d600d41e680230dce32b46a3865709c607a462f80ed19660a8c3298f090075012e06080b5011d011600b80290756012c14040298006001c01480550846149428e860b0a8a016424e87f9002e008401fc70901e5) (ReplayFast.packedGroup 2 0xf441e8001005a21f400a887f15fe001c43c4003800a161c01e8001017200c401280030aa6053c2a2907b0d721c9c7ab400580020e7c002800a800f000402580058aee000e0128001017229440018151073e091c01385950afe09c400d810520c1000e00080930132066a000c0031fa20002001c003003e)) (q (ReplayFast.packedGroup 1 0x9401e832b16c60e1c16d86b70232168433781050c3100060018001002a00944464007800601340128874800b00f400080b90061000e012804d0006) (ReplayFast.packedGroup 0 0x400280070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28103 : (runProg 6 (evenMask 217) (s28103,get4 s28103 0) p28103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h62 h64 h72 h76 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s28103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4542,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u88 88),Z5974,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6808,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u116 Z3096 116),(R Z7578 u28 28),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z139,(R (R Z5148 u14 14) u38 38),Z139,Z139⟩,⟨(R Z1328 u28 28),(R Z6190 u28 28),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2279 106),(R Z6979 u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3496,(R Z7724 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z455,Z5339,Z455,Z455⟩,⟨(R u29 Z1468 29),Z6432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2590 49),(R Z7177 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3816⟩,⟨⟨(R u80 Z806 80),(R Z5553 u38 38),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1648 80),Z6582,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2927 113),(R Z7382 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4235 u48 48)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4611 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,Z6010,Z1111,Z1111⟩,⟨(R u109 Z2122 109),(R (R Z6831 u28 28) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3259,(R Z7617 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z221 65),Z5193,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R Z6250 u28 28),Z1354,Z1354⟩,⟨(R u109 Z2411 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3564,(R Z7753 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5392 u48 48) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1496 93),(R Z6466 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u120 (R u116 Z2665 116) 120),(R Z7241 u28 28),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩,Z3866⟩,⟨⟨Z906,(R Z5664 u103 103),Z906,Z906⟩,⟨(R u106 Z1752 106),(R (R Z6628 u64 64) u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2999,(R Z7502 u88 88),Z2999,Z2999⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5064 u14 14) u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R Z6058 u28 28),Z1160,Z1160⟩,⟨Z2198,(R Z6856 u104 104),Z2198,Z2198⟩,⟨Z3320,(R Z7645 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u72 Z287 72),(R Z5242 u48 48),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1391,(R Z6356 u88 88),Z1391,Z1391⟩,⟨(R u113 Z2507 113),Z7088,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R Z7799 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z562 u76 76),Z5451,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,(R (R Z6502 u28 28) u104 104),Z1553,Z1553⟩,⟨(R u113 Z2726 113),Z7315,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4134 u14 14)⟩,⟨⟨Z944,Z5716,Z944,Z944⟩,⟨(R Z1817 u103 103),(R Z6708 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3037,Z7522,Z3037,Z3037⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5101 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1202,(R Z6124 u88 88),Z1202,Z1202⟩,⟨Z2237,Z6946,Z2237,Z2237⟩,⟨Z3382,(R Z7685 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u72 Z329 72),(R Z5304 u48 48),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1412,Z6396,Z1412,Z1412⟩,⟨(R u49 Z2531 49),Z7128,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3690⟩,⟨⟨(R u80 Z708 80),(R Z5516 u48 48),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),(R Z6538 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2815 120),(R (R Z7342 u64 64) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4171 u14 14) u48 48)⟩,⟨⟨Z989,(R (R Z5790 u38 38) u103 103),Z989,Z989⟩,⟨(R u116 Z1852 116),(R Z6768 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7544 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4560 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1051 29),(R Z5982 u88 88),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1984,Z6813,Z1984,Z1984⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7589 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z5159 u14 14) u38 38),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1336,Z6200,Z1336,Z1336⟩,⟨(R Z2293 u76 76),(R (R Z6991 u28 28) u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3503,(R (R Z7731 u28 28) u64 64),Z3503,Z3503⟩⟩,⟨⟨Z491,(R Z5358 u48 48),Z491,Z491⟩,⟨(R u93 Z1484 93),Z6442,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7204 u28 28),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3825⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5563 u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6590,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 Z2953 62),(R Z7396 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4638 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z6022,Z1140,Z1140⟩,⟨(R u106 Z2171 106),(R Z6837 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u120 Z3295 120),(R Z7631 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z5199 u38 38),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1358,Z6258,Z1358,Z1358⟩,⟨(R u80 Z2468 80),Z7039,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3575,(R Z7769 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z525,Z5405,Z525,Z525⟩,⟨(R u29 Z1502 29),(R Z6478 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u120 (R u116 Z2671 116) 120),(R Z7264 u64 64),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩,Z3875⟩,⟨⟨Z922,Z5671,Z922,Z922⟩,⟨Z1761,Z6640,Z1761,Z1761⟩,⟨Z3009,(R Z7507 u88 88),Z3009,Z3009⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5070 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1174,(R Z6070 u104 104),Z1174,Z1174⟩,⟨(R Z2214 u47 47),Z6864,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3328,(R Z7653 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z293,(R Z5263 u48 48),Z293,Z293⟩,⟨Z1395,Z6364,Z1395,Z1395⟩,⟨(R u113 Z2511 113),Z7093,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3637,Z7823,Z3637,Z3637⟩⟩,⟨⟨(R u12 Z569 12),(R Z5464 u38 38),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1557 29),(R Z6514 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u120 Z2763 120),(R Z7320 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4147 u14 14)⟩,⟨⟨Z962,(R Z5729 u103 103),Z962,Z962⟩,⟨Z1822,(R Z6720 u28 28),Z1822,Z1822⟩,⟨Z3043,(R Z7530 u64 64),Z3043,Z3043⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5121 u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6132,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2241,Z6950,Z2241,Z2241⟩,⟨Z3432,(R (R Z7689 u28 28) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z352 u103 103),Z5316,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1444,(R Z6404 u88 88),Z1444,Z1444⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7137 u104 104),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3719⟩,⟨⟨Z724,(R Z5527 u48 48),Z724,Z724⟩,⟨(R u93 Z1595 93),Z6550,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2822 120),(R Z7346 u28 28),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z4180 u14 14)⟩,⟨⟨Z1001,(R (R Z5802 u38 38) u48 48),Z1001,Z1001⟩,⟨(R u116 Z1860 116),Z6775,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3080 116),Z7550,(R u116 Z3080 116),(R u116 Z3080 116)⟩,(R Z4479 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4580,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z5990,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),(R Z6819 u88 88),(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7598,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z173 72),(R (R (R Z5167 u14 14) u48 48) u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1345,Z6218,Z1345,Z1345⟩,⟨(R u109 Z2321 109),Z6996,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3536,Z7736,Z3536,Z3536⟩⟩,⟨⟨(R u106 Z503 106),(R Z5374 u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),(R (R Z6450 u28 28) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2614 113),Z7217,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5580 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u106 Z2975 106),Z7491,(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4699 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),Z6034,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2182 106),Z6841,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u120 Z3299 120),(R (R Z7636 u28 28) u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R Z5213 u38 38),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨Z1380,Z6278,Z1380,Z1380⟩,⟨(R u49 Z2490 49),Z7059,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3595,Z7777,Z3595,Z3595⟩⟩,⟨⟨Z554,Z5421,Z554,Z554⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6486 u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u116 Z2678 116),Z7285,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3881⟩,⟨⟨Z929,(R Z5684 u103 103),Z929,Z929⟩,⟨Z1788,Z6680,Z1788,Z1788⟩,⟨Z3026,(R (R Z7511 u64 64) u88 88),Z3026,Z3026⟩,(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5090 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,Z6086,Z1191,Z1191⟩,⟨Z2220,Z6876,Z2220,Z2220⟩,⟨Z3351,(R (R Z7662 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z316,(R (R Z5277 u38 38) u103 103),Z316,Z316⟩,⟨Z1404,(R Z6372 u104 104),Z1404,Z1404⟩,⟨(R u113 Z2515 113),(R Z7106 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3644,Z7846,Z3644,Z3644⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5475 u38 38),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1567 29),(R Z6522 u28 28),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u120 Z2773 120),Z7330,(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z4152 u14 14)⟩,⟨⟨Z970,(R Z5746 u48 48),Z970,Z970⟩,⟨Z1829,Z6741,Z1829,Z1829⟩,⟨Z3047,Z7535,Z3047,Z3047⟩,Z4410⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5133 u14 14) u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),Z6142,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2252 12),(R Z6958 u64 64),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3462,(R Z7698 u28 28),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5321,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1452,Z6412,Z1452,Z1452⟩,⟨(R u113 Z2556 113),(R Z7147 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5539,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6562,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u120 (R u116 Z2867 116) 120),(R Z7354 u104 104),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩,Z4190⟩,⟨⟨(R u116 Z1019 116),(R (R Z5831 u48 48) u103 103),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u109 Z1906 109),Z6796,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u116 Z3086 116),Z7564,(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4599 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5998 u104 104),Z1102,Z1102⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6826 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3243,(R Z7608 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u72 Z186 72),(R Z5180 u14 14),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1349,Z6238,Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z7004,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3546,(R Z7744 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z512,Z5381,Z512,Z512⟩,⟨(R u93 Z1492 93),(R Z6458 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u120 (R u116 Z2659 116) 120),(R Z7229 u88 88),(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5627 u48 48) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u38 38),(R Z6612 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2987,Z7496,Z2987,Z2987⟩,(R Z4294 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5060 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1151,Z6048,Z1151,Z1151⟩,⟨(R (R u106 Z2187 106) u110 110),Z6849,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3313 u126 126),(R (R Z7641 u28 28) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z282,Z5225,Z282,Z282⟩,⟨(R Z1384 u28 28),(R Z6292 u64 64),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2497 49),(R Z7084 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3615,(R Z7790 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z558,(R Z5426 u48 48),Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z6494 u28 28),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2713 113),Z7310,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4122 u14 14)⟩,⟨⟨Z933,(R Z5701 u48 48),Z933,Z933⟩,⟨(R Z1812 u103 103),Z6690,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z3031,(R Z7515 u28 28),Z3031,Z3031⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5094 u14 14) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),Z6114,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,Z6903,Z2225,Z2225⟩,⟨Z3359,(R Z7669 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5287 u48 48) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1408,Z6386,Z1408,Z1408⟩,⟨(R u49 Z2527 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3651⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5483 u48 48) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z6530 u28 28) u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2787,(R Z7334 u88 88),Z2787,Z2787⟩,(R Z4167 u14 14)⟩,⟨⟨Z984,(R (R Z5763 u48 48) u103 103),Z984,Z984⟩,⟨Z1840,(R Z6756 u104 104),Z1840,Z1840⟩,⟨Z3051,(R Z7539 u104 104),Z3051,Z3051⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5142 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R Z6168 u64 64),Z1304,Z1304⟩,⟨(R u106 Z2270 106),(R Z6972 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3488,(R (R Z7710 u28 28) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z434 65),(R Z5331 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1462 u76 76),(R Z6420 u104 104),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2586 49),Z7154,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3774⟩,⟨⟨(R u80 Z757 80),Z5545,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1638 80),(R Z6570 u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7369 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z4206⟩,⟨⟨Z1029,(R Z5867 u48 48),Z1029,Z1029⟩,⟨Z1957,Z6801,Z1957,Z1957⟩,⟨Z3090,(R Z7571 u88 88),Z3090,Z3090⟩,(R Z4522 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,Z5976,Z1042,Z1042⟩,⟨(R Z1975 u110 110),Z6809,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3097,(R Z7579 u28 28),Z3097,Z3097⟩⟩,⟨⟨Z141,(R Z5151 u14 14),Z141,Z141⟩,⟨(R Z1329 u28 28),(R Z6192 u28 28),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2280 106),(R (R Z6981 u64 64) u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3498,(R Z7725 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z459,Z5342,Z459,Z459⟩,⟨(R u29 Z1473 29),Z6434,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2591 49),(R Z7180 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3818⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5554 u38 38) u48 48),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1651 80),Z6584,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2934 113),Z7390,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4619 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z6012,Z1114,Z1114⟩,⟨(R u106 Z2164 106),(R Z6832 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3260,Z7625,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z226 65),Z5194,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R Z6252 u28 28),Z1355,Z1355⟩,⟨(R u109 Z2420 109),Z7017,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3566,Z7761,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z519 12),(R Z5394 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1497 93),(R Z6468 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u120 (R u116 Z2666 116) 120),(R (R Z7247 u28 28) u64 64),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩,Z3868⟩,⟨⟨Z907,Z5666,Z907,Z907⟩,⟨(R u106 Z1753 106),Z6634,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z3000,(R Z7503 u88 88),Z3000,Z3000⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5065 u14 14) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z6060 u28 28),Z1167,Z1167⟩,⟨Z2199,(R Z6858 u104 104),Z2199,Z2199⟩,⟨Z3321,(R Z7647 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u72 Z288 72),(R Z5249 u38 38),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1392,(R Z6358 u28 28),Z1392,Z1392⟩,⟨(R u113 Z2508 113),Z7090,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R (R Z7802 u64 64) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z563 u76 76),Z5454,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z6504 u28 28) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2731,Z7316,Z2731,Z2731⟩,(R Z4138 u14 14)⟩,⟨⟨Z957,(R Z5719 u38 38),Z957,Z957⟩,⟨Z1818,(R Z6712 u64 64),Z1818,Z1818⟩,⟨Z3038,(R Z7523 u104 104),Z3038,Z3038⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5107 u14 14) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R Z6126 u28 28),Z1203,Z1203⟩,⟨Z2238,(R Z6947 u88 88),Z2238,Z2238⟩,⟨Z3384,(R (R Z7686 u64 64) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u72 Z331 72),(R Z5306 u48 48),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1440,(R Z6398 u64 64),Z1440,Z1440⟩,⟨(R u49 Z2532 49),(R Z7129 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3691⟩,⟨⟨(R u80 Z709 80),Z5522,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1592 93),(R Z6540 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2817 120),(R Z7343 u28 28),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R (R Z4172 u14 14) u48 48)⟩,⟨⟨Z990,(R (R (R Z5791 u38 38) u48 48) u103 103),Z990,Z990⟩,⟨(R u116 Z1854 116),Z6770,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R Z7545 u64 64) u104 104),(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),(R Z5984 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1987,Z6815,Z1987,Z1987⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7590,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z156 12),(R (R (R Z5160 u14 14) u38 38) u48 48),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1337,(R Z6202 u104 104),Z1337,Z1337⟩,⟨(R u109 Z2318 109),Z6992,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3505,(R (R Z7732 u28 28) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u106 Z492 106),(R Z5364 u38 38),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1485 93),Z6444,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7206,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3830⟩,⟨⟨(R u80 Z819 80),(R Z5572 u48 48),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6592,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 Z2959 62),(R Z7397 u64 64),(R u62 Z2959 62),(R u62 Z2959 62)⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4675 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R Z6026 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2176 106),(R (R Z6838 u28 28) u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3296,(R (R Z7633 u28 28) u88 88),Z3296,Z3296⟩⟩,⟨⟨Z244,(R Z5203 u48 48),Z244,Z244⟩,⟨Z1359,Z6260,Z1359,Z1359⟩,⟨(R u80 Z2471 80),(R Z7052 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3589,(R Z7771 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z531,Z5407,Z531,Z531⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6480 u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R Z7265 u104 104),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩,Z3876⟩,⟨⟨Z923,(R Z5674 u38 38),Z923,Z923⟩,⟨Z1765,(R Z6652 u64 64),Z1765,Z1765⟩,⟨Z3015,(R Z7508 u88 88),Z3015,Z3015⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5072 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,Z6074,Z1186,Z1186⟩,⟨(R (R Z2215 u41 41) u47 47),Z6865,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨Z3333,(R Z7655 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z298,Z5265,Z298,Z298⟩,⟨Z1396,Z6366,Z1396,Z1396⟩,⟨(R u113 Z2512 113),(R Z7094 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3639,Z7825,Z3639,Z3639⟩⟩,⟨⟨(R u12 Z574 12),(R Z5465 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1564 29),(R Z6516 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u120 Z2764 120),(R Z7321 u28 28),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4148 u14 14)⟩,⟨⟨Z967,(R Z5731 u103 103),Z967,Z967⟩,⟨Z1823,Z6722,Z1823,Z1823⟩,⟨Z3044,(R Z7531 u104 104),Z3044,Z3044⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5122 u14 14) u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z6134,Z1254,Z1254⟩,⟨Z2242,(R Z6951 u104 104),Z2242,Z2242⟩,⟨Z3434,(R Z7690 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u72 Z380 72),Z5317,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1446,(R Z6406 u28 28),Z1446,Z1446⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7138,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3721⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5529,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,Z6552,Z1606,Z1606⟩,⟨Z2828,(R Z7351 u28 28),Z2828,Z2828⟩,(R Z4186 u14 14)⟩,⟨⟨(R (R Z1013 u28 28) u52 52),(R (R Z5808 u38 38) u48 48),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u116 Z1864 116),(R Z6778 u64 64),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3082,(R Z7551 u64 64),Z3082,Z3082⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5992,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R Z6820 u88 88),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7604 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z5169 u14 14) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1346,Z6220,Z1346,Z1346⟩,⟨(R u109 Z2322 109),(R Z7000 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3540,(R Z7740 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u106 Z504 106),Z5376,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),(R (R Z6452 u28 28) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2615 113),(R Z7226 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5603 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R Z6602 u104 104),Z1712,Z1712⟩,⟨Z2976,Z7492,Z2976,Z2976⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4707 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z6036,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6843,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u120 Z3307 120),(R (R Z7638 u28 28) u88 88),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u72 Z275 72),(R Z5214 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1381 u28 28),Z6280,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2491 49),(R Z7067 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3596,Z7778,Z3596,Z3596⟩⟩,⟨⟨Z555,(R Z5422 u38 38),Z555,Z555⟩,⟨(R u93 Z1527 93),(R Z6488 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2681,Z7307,Z2681,Z2681⟩,Z3883⟩,⟨⟨Z930,(R Z5686 u103 103),Z930,Z930⟩,⟨Z1789,Z6682,Z1789,Z1789⟩,⟨Z3028,(R Z7512 u28 28),Z3028,Z3028⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5091 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,Z6088,Z1192,Z1192⟩,⟨Z2222,(R Z6877 u64 64),Z2222,Z2222⟩,⟨Z3352,(R (R Z7663 u88 88) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z320,(R Z5279 u38 38),Z320,Z320⟩,⟨Z1405,Z6376,Z1405,Z1405⟩,⟨(R u113 Z2519 113),(R (R Z7107 u28 28) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3645,(R Z7848 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z5476 u38 38) u48 48),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u29 Z1568 29),(R Z6524 u28 28),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u120 Z2776 120),(R Z7331 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R (R Z4154 u14 14) u38 38)⟩,⟨⟨Z979,Z5751,Z979,Z979⟩,⟨Z1831,Z6743,Z1831,Z1831⟩,⟨Z3048,Z7536,Z3048,Z3048⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5138 u14 14),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),Z6150,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2262 12),(R Z6959 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3463,(R Z7703 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5322 u48 48),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1454,Z6414,Z1454,Z1454⟩,⟨(R u113 Z2557 113),(R Z7148 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5541,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6564,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u120 Z2868 120),(R Z7361 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4194⟩,⟨⟨Z1023,(R Z5854 u48 48),Z1023,Z1023⟩,⟨(R u109 Z1917 109),Z6797,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u116 Z3087 116),(R Z7565 u64 64),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4602 u38 38) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R Z6000 u104 104),Z1106,Z1106⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3244,(R (R Z7611 u64 64) u104 104),Z3244,Z3244⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z5184 u14 14) u48 48),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1350,Z6242,Z1350,Z1350⟩,⟨(R u109 Z2326 109),(R Z7008 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3547,(R (R Z7747 u64 64) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z513 12),(R Z5384 u38 38),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1493 93),(R Z6460 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u120 (R u116 Z2660 116) 120),(R (R Z7237 u64 64) u88 88),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5638 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u42 42),(R Z6614 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u106 Z2988 106),Z7498,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5061 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,Z6050,Z1154,Z1154⟩,⟨(R (R u106 Z2188 106) u110 110),Z6851,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3317,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u72 Z284 72),(R Z5227 u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1385 u28 28),Z6350,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2498 49),Z7085,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3616,(R Z7793 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R Z559 u76 76),(R Z5434 u38 38),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1532 93),(R Z6496 u28 28),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2714 113),Z7311,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4123 u14 14)⟩,⟨⟨Z934,Z5706,Z934,Z934⟩,⟨(R Z1813 u103 103),Z6696,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z3032,(R Z7517 u28 28),Z3032,Z3032⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5096 u14 14),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z6116,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2233,Z6918,Z2233,Z2233⟩,⟨Z3372,(R (R Z7672 u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z324 u8 8),(R Z5291 u103 103),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1409,Z6388,Z1409,Z1409⟩,⟨(R u49 Z2528 49),(R Z7119 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5494 u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),(R (R Z6532 u28 28) u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2807,(R (R Z7335 u88 88) u104 104),Z2807,Z2807⟩,(R Z4168 u14 14)⟩,⟨⟨Z985,(R Z5774 u48 48),Z985,Z985⟩,⟨Z1846,Z6760,Z1846,Z1846⟩,⟨Z3052,(R Z7541 u104 104),Z3052,Z3052⟩,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5143 u14 14) u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,Z6178,Z1307,Z1307⟩,⟨(R u106 Z2271 106),(R Z6973 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3489,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z440 65),(R Z5332 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1463 u76 76),Z6422,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u49 Z2587 49),(R Z7157 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3810⟩,⟨⟨(R u80 Z758 80),(R Z5546 u48 48),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1639,(R Z6572 u104 104),Z1639,Z1639⟩,⟨Z2893,(R Z7370 u104 104),Z2893,Z2893⟩,Z4210⟩,⟨⟨(R u116 Z1030 116),Z5954,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1969,Z6803,Z1969,Z1969⟩,⟨(R u116 Z3092 116),(R Z7575 u88 88),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4556 u38 38),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),Z5978,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6810 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u116 Z3098 116),(R (R Z7580 u28 28) u104 104),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z5152 u14 14) u48 48),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1330 u28 28),Z6194,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2282 106),(R (R Z6984 u28 28) u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3500,(R (R Z7729 u28 28) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z462 12),Z5353,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1477 29),Z6436,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7187 u64 64),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3821⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5560 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1654 u88 88),Z6586,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2942,(R Z7391 u64 64),Z2942,Z2942⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4628 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z6014,Z1128,Z1128⟩,⟨(R u106 Z2165 106),(R Z6834 u28 28),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3261,(R Z7629 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z227 65),Z5197,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z6254,Z1356,Z1356⟩,⟨(R u109 Z2421 109),(R Z7021 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3572,(R Z7762 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z522 12),(R Z5396 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),(R Z6474 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u120 (R u116 Z2667 116) 120),Z7248,(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩,Z3873⟩,⟨⟨Z908,(R Z5667 u48 48),Z908,Z908⟩,⟨(R u106 Z1755 106),Z6636,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z3005,(R (R Z7504 u88 88) u104 104),Z3005,Z3005⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5067 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1170,Z6062,Z1170,Z1170⟩,⟨Z2209,(R Z6859 u104 104),Z2209,Z2209⟩,⟨Z3325,(R (R Z7651 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u72 Z289 72),(R Z5253 u48 48),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1393,(R Z6360 u28 28),Z1393,Z1393⟩,⟨(R u113 Z2509 113),Z7091,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7810 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z564,(R Z5456 u103 103),Z564,Z564⟩,⟨(R u29 Z1555 29),(R Z6506 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2734,Z7318,Z2734,Z2734⟩,(R Z4142 u14 14)⟩,⟨⟨Z959,(R (R Z5720 u38 38) u48 48),Z959,Z959⟩,⟨Z1819,Z6717,Z1819,Z1819⟩,⟨Z3041,Z7524,Z3041,Z3041⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5109 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,(R Z6128 u28 28),Z1206,Z1206⟩,⟨Z2239,(R Z6948 u28 28),Z2239,Z2239⟩,⟨Z3385,(R (R Z7687 u64 64) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u72 Z332 72),Z5313,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1441,(R Z6400 u64 64),Z1441,Z1441⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7130,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3696⟩,⟨⟨(R u80 Z711 80),(R Z5524 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1593 93),Z6542,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2818 120),(R Z7344 u28 28),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4178 u14 14)⟩,⟨⟨Z992,(R (R Z5793 u38 38) u103 103),Z992,Z992⟩,⟨(R u116 Z1858 116),(R Z6771 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z3078 u28 28) u52 52) u64 64),Z7547,(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4571 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z5986 u28 28),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,(R Z6817 u64 64),Z1996,Z1996⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7596 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z5164 u14 14) u38 38),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1341,Z6206,Z1341,Z1341⟩,⟨(R u109 Z2319 109),(R Z6993 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,(R Z7733 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u106 Z495 106),(R Z5368 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1486 93),(R Z6446 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2612 113),(R Z7207 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3843⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5574,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6596,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 Z2964 62),(R Z7489 u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩,Z4262⟩⟩,⟨⟨⟨Z35,Z4682,Z35,Z35⟩,⟨(R Z1143 u88 88),(R Z6028 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2177 106),Z6839,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3297,(R (R Z7634 u28 28) u88 88),Z3297,Z3297⟩⟩,⟨⟨Z247,Z5208,Z247,Z247⟩,⟨Z1360,(R Z6262 u104 104),Z1360,Z1360⟩,⟨(R u80 Z2480 80),Z7054,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3591,(R Z7772 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z550,(R Z5409 u48 48),Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z6482 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u120 (R u116 Z2673 116) 120),(R (R Z7271 u64 64) u104 104),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,Z3879⟩,⟨⟨Z926,(R (R Z5675 u38 38) u48 48),Z926,Z926⟩,⟨Z1770,Z6676,Z1770,Z1770⟩,⟨Z3018,(R Z7509 u88 88),Z3018,Z3018⟩,(R Z4333 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5079 u14 14) u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,Z6082,Z1187,Z1187⟩,⟨Z2217,(R Z6868 u64 64),Z2217,Z2217⟩,⟨Z3335,(R (R Z7659 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z300,(R Z5269 u103 103),Z300,Z300⟩,⟨Z1400,Z6368,Z1400,Z1400⟩,⟨(R u113 Z2513 113),(R Z7099 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,(R Z7832 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u12 Z580 12),Z5467,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1565 29),(R Z6518 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2770,Z7322,Z2770,Z2770⟩,(R Z4150 u14 14)⟩,⟨⟨Z968,(R Z5738 u48 48),Z968,Z968⟩,⟨Z1825,Z6726,Z1825,Z1825⟩,⟨Z3045,Z7532,Z3045,Z3045⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5128 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z6136,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2250,Z6952,Z2250,Z2250⟩,⟨Z3437,(R (R Z7696 u28 28) u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5318 u38 38),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1448,(R Z6408 u28 28),Z1448,Z1448⟩,⟨(R u113 Z2554 113),(R Z7144 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3726⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5536,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6554,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2831,(R (R Z7352 u28 28) u64 64),Z2831,Z2831⟩,(R Z4187 u14 14)⟩,⟨⟨Z1017,(R (R Z5810 u38 38) u48 48),Z1017,Z1017⟩,⟨(R Z1866 u104 104),(R Z6794 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z3083 116),Z7559,(R u116 Z3083 116),(R u116 Z3083 116)⟩,(R Z4494 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4590 u38 38) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5994,Z1095,Z1095⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R Z6821 u88 88) u104 104),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7605 u104 104),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z5171 u14 14) u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1347,(R Z6230 u64 64),Z1347,Z1347⟩,⟨(R u109 Z2323 109),(R Z7001 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3542,(R Z7741 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u106 Z505 106),(R Z5377 u48 48),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1490 93),(R Z6454 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2616 113),(R (R Z7227 u28 28) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3855⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5619 u38 38),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6604 u104 104),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u106 Z2982 106),(R Z7493 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4280 u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z6038,Z1148,Z1148⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6847 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u120 Z3308 120),(R (R Z7639 u28 28) u88 88),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u72 Z276 72),(R Z5217 u48 48),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1382 u28 28),Z6286,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2493 49),Z7082,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3613,(R Z7781 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z556,(R Z5423 u103 103),Z556,Z556⟩,⟨(R u93 Z1528 93),(R (R Z6490 u64 64) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2682 49),(R Z7308 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3885⟩,⟨⟨Z931,(R Z5693 u48 48),Z931,Z931⟩,⟨Z1791,Z6684,Z1791,Z1791⟩,⟨Z3029,(R Z7513 u28 28),Z3029,Z3029⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5092 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z6100 u64 64),Z1193,Z1193⟩,⟨Z2223,Z6887,Z2223,Z2223⟩,⟨Z3353,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5280 u38 38) u48 48),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1406,Z6382,Z1406,Z1406⟩,⟨(R u113 Z2521 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3647,Z7849,Z3647,Z3647⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5480 u38 38),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1569 29),(R Z6526 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2779,(R (R Z7332 u28 28) u88 88),Z2779,Z2779⟩,(R (R Z4158 u14 14) u103 103)⟩,⟨⟨Z980,(R (R Z5753 u38 38) u103 103),Z980,Z980⟩,⟨Z1833,(R Z6753 u28 28),Z1833,Z1833⟩,⟨Z3049,Z7537,Z3049,Z3049⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5139 u14 14) u38 38),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),Z6154,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6963 u104 104),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3464,(R (R Z7704 u28 28) u64 64),Z3464,Z3464⟩⟩,⟨⟨Z406,Z5328,Z406,Z406⟩,⟨Z1457,Z6416,Z1457,Z1457⟩,⟨(R u113 Z2558 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩,⟨⟨(R u80 Z755 80),(R Z5542 u38 38),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6566 u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u120 (R u116 Z2871 116) 120),(R Z7362 u104 104),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩,Z4198⟩,⟨⟨(R u116 Z1024 116),(R Z5856 u48 48),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1920 u103 103),(R Z6798 u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3088,(R (R Z7567 u28 28) u88 88),Z3088,Z3088⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4603 u38 38) u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,Z6002,Z1107,Z1107⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6829 u28 28),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3254,Z7613,Z3254,Z3254⟩⟩,⟨⟨Z194,(R (R Z5186 u14 14) u48 48),Z194,Z194⟩,⟨Z1352,(R Z6246 u88 88),Z1352,Z1352⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7009 u104 104),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3550,Z7749,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z5385 u38 38) u48 48),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1494 93),(R (R Z6462 u88 88) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u120 (R u116 Z2661 116) 120),(R Z7239 u28 28),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩,Z3861⟩,⟨⟨Z883,(R Z5646 u48 48),Z883,Z883⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6616 u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u106 Z2992 106),(R Z7500 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5062 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R Z6054 u88 88),Z1155,Z1155⟩,⟨Z2189,Z6852,Z2189,Z2189⟩,⟨Z3318,(R Z7643 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u72 Z285 72),(R Z5230 u48 48),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1388,Z6352,Z1388,Z1388⟩,⟨(R u49 Z2505 49),Z7086,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3617,(R Z7796 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z560 u76 76),(R Z5438 u48 48),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1534 93),(R Z6498 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2719 113),(R Z7312 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4126 u14 14)⟩,⟨⟨Z936,(R Z5709 u103 103),Z936,Z936⟩,⟨(R Z1814 u103 103),(R Z6700 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z3034,(R Z7519 u28 28),Z3034,Z3034⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5097 u14 14) u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z6118,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,(R Z6921 u28 28),Z2235,Z2235⟩,⟨Z3373,(R Z7680 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z325 u8 8),(R Z5298 u48 48),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1410,Z6392,Z1410,Z1410⟩,⟨(R u49 Z2529 49),(R (R Z7120 u28 28) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3684⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5496,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z6534,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2809 u56 56),(R Z7340 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R (R Z4169 u14 14) u48 48)⟩,⟨⟨Z986,(R Z5780 u48 48),Z986,Z986⟩,⟨(R u116 Z1847 116),(R Z6763 u64 64),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3055,(R Z7542 u104 104),Z3055,Z3055⟩,(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5145 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1324,Z6182,Z1324,Z1324⟩,⟨Z2273,(R (R Z6974 u88 88) u104 104),Z2273,Z2273⟩,⟨Z3491,(R Z7713 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z446 65),Z5334,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1464 u76 76),Z6424,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u49 Z2588 49),Z7165,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3811⟩,⟨⟨Z776,Z5550,Z776,Z776⟩,⟨(R u80 Z1642 80),Z6574,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2895 49),(R Z7372 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4214⟩,⟨⟨(R u116 Z1031 116),Z5958,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6805 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u116 Z3093 116),(R Z7576 u88 88),(R u116 Z3093 116),(R u116 Z3093 116)⟩,(R Z4534 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4558 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1050 29),Z5980,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1983,Z6811,Z1983,Z1983⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7587 u28 28) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z150 12),(R Z5156 u14 14),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1333 u28 28),Z6198,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2285,(R Z6987 u28 28),Z2285,Z2285⟩,⟨Z3501,(R Z7730 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z473 12),Z5357,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6440,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7203 u88 88),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3823⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5561 u48 48) u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2946,(R Z7394 u64 64),Z2946,Z2946⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4631 u48 48) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,Z6016,Z1139,Z1139⟩,⟨(R u106 Z2170 106),(R Z6835 u28 28),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3263,Z7630,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z233 65),Z5198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,Z6256,Z1357,Z1357⟩,⟨(R u109 Z2424 109),Z7029,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3574,(R Z7768 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z524,(R Z5403 u48 48),Z524,Z524⟩,⟨(R u29 Z1501 29),(R Z6476 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u116 Z2669 116),(R Z7249 u104 104),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3874⟩,⟨⟨Z920,Z5669,Z920,Z920⟩,⟨(R u106 Z1756 106),Z6638,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z3006,(R Z7505 u88 88),Z3006,Z3006⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5068 u14 14) u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,Z6066,Z1172,Z1172⟩,⟨(R (R Z2211 u41 41) u47 47),(R (R Z6862 u64 64) u104 104),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3327,(R (R Z7652 u88 88) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z290,(R Z5260 u103 103),Z290,Z290⟩,⟨Z1394,Z6362,Z1394,Z1394⟩,⟨(R u113 Z2510 113),Z7092,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,(R (R Z7811 u64 64) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z567 12),(R Z5459 u48 48),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1556 29),(R Z6508 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7319 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z4146 u14 14)⟩,⟨⟨Z960,(R (R Z5727 u48 48) u103 103),Z960,Z960⟩,⟨Z1820,(R Z6719 u88 88),Z1820,Z1820⟩,⟨Z3042,Z7529,Z3042,Z3042⟩,(R Z4388 u38 38)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5110 u14 14) u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1212,Z6130,Z1212,Z1212⟩,⟨Z2240,Z6949,Z2240,Z2240⟩,⟨Z3390,(R Z7688 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u72 Z334 72),Z5314,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1443,(R Z6402 u88 88),Z1443,Z1443⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7136 u64 64),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3716⟩,⟨⟨(R Z722 u110 110),Z5526,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1594 93),Z6544,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2820 120),(R (R Z7345 u28 28) u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4179 u14 14)⟩,⟨⟨Z995,(R (R Z5795 u38 38) u103 103),Z995,Z995⟩,⟨Z1859,Z6772,Z1859,Z1859⟩,⟨Z3079,Z7548,Z3079,Z3079⟩,Z4475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z5988 u28 28),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2003 u37 37) u47 47),(R (R Z6818 u28 28) u88 88),(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨Z3211,(R Z7597 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z5166 u14 14) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1343,Z6214,Z1343,Z1343⟩,⟨(R u109 Z2320 109),Z6994,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3514,Z7734,Z3514,Z3514⟩⟩,⟨⟨Z502,(R Z5373 u38 38),Z502,Z502⟩,⟨(R u93 Z1487 93),(R Z6448 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2613 113),(R Z7214 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3847⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5578 u48 48),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6598 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2970 u42 42),(R Z7490 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4698 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),Z6030,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2178 106),(R Z6840 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u120 Z3298 120),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5211,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1375,Z6274,Z1375,Z1375⟩,⟨(R (R Z2482 u104 104) u110 110),Z7058,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3593,(R (R Z7775 u64 64) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z551,(R Z5411 u48 48),Z551,Z551⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6484 u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u116 Z2674 116),(R Z7277 u64 64),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3880⟩,⟨⟨Z927,(R (R Z5682 u48 48) u103 103),Z927,Z927⟩,⟨Z1787,Z6678,Z1787,Z1787⟩,⟨Z3023,(R Z7510 u88 88),Z3023,Z3023⟩,(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5083 u14 14) u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,Z6084,Z1190,Z1190⟩,⟨Z2219,Z6874,Z2219,Z2219⟩,⟨Z3339,(R (R Z7660 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z314,(R Z5272 u48 48),Z314,Z314⟩,⟨Z1401,(R Z6370 u104 104),Z1401,Z1401⟩,⟨(R u113 Z2514 113),Z7100,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3642,Z7844,Z3642,Z3642⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5473 u38 38) u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),(R Z6520 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u120 Z2772 120),Z7323,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z4151 u14 14)⟩,⟨⟨Z969,(R Z5744 u48 48),Z969,Z969⟩,⟨Z1827,Z6735,Z1827,Z1827⟩,⟨Z3046,Z7534,Z3046,Z3046⟩,(R Z4403 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5132 u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R Z6138 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2251 12),Z6956,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3460,(R (R Z7697 u28 28) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5319 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1450,Z6410,Z1450,Z1450⟩,⟨(R u113 Z2555 113),(R Z7145 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3729⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5537 u48 48),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6556,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2839 u103 103),Z7353,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4188 u14 14)⟩,⟨⟨Z1018,(R (R Z5823 u48 48) u103 103),Z1018,Z1018⟩,⟨(R u109 Z1905 109),(R Z6795 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z3085,(R Z7563 u64 64),Z3085,Z3085⟩,(R Z4495 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4592 u38 38) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,Z5996,Z1096,Z1096⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R Z6822 u88 88),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z3242,(R Z7607 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z5178 u14 14) u48 48),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1348,(R Z6232 u64 64),Z1348,Z1348⟩,⟨(R u109 Z2324 109),Z7002,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3545,(R Z7743 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z506 u76 76),Z5379,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1491 93),(R Z6456 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2617 113),(R Z7228 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3856⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5620 u38 38) u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6610 u104 104),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u106 Z2986 106),Z7494,(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5058 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1149,Z6046,Z1149,Z1149⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6848 u104 104),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u120 Z3310 120),(R (R Z7640 u28 28) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u72 Z277 72),Z5224,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1383 u28 28),(R Z6290 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2495 49),(R Z7083 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,Z7789,Z3614,Z3614⟩⟩,⟨⟨Z557,Z5425,Z557,Z557⟩,⟨(R u93 Z1529 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2708 113),(R Z7309 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩,⟨⟨Z932,(R Z5699 u48 48),Z932,Z932⟩,⟨Z1800,(R Z6688 u64 64),Z1800,Z1800⟩,⟨Z3030,(R (R Z7514 u28 28) u104 104),Z3030,Z3030⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z5093 u14 14) u38 38),Z88,Z88⟩,⟨(R Z1195 u88 88),Z6106,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2224,(R Z6893 u104 104),Z2224,Z2224⟩,⟨Z3357,(R Z7668 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z322 u8 8),(R Z5282 u38 38),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1407,Z6384,Z1407,Z1407⟩,⟨Z2522,(R Z7111 u88 88),Z2522,Z2522⟩,⟨Z3649,(R Z7852 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5482 u103 103),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1580 93),(R Z6528 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2785 u126 126),(R Z7333 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4166 u14 14)⟩,⟨⟨Z981,(R Z5762 u103 103),Z981,Z981⟩,⟨Z1836,Z6755,Z1836,Z1836⟩,⟨Z3050,(R Z7538 u64 64),Z3050,Z3050⟩,(R Z4435 u38 38)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5140 u14 14) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z6156,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2269 106),(R (R Z6971 u28 28) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3465,(R (R Z7705 u28 28) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z408 1),Z5330,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1460 u76 76),(R Z6418 u104 104),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2575,Z7153,Z2575,Z2575⟩,Z3767⟩,⟨⟨(R u80 Z756 80),(R Z5543 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6568 u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u120 (R u116 Z2877 116) 120),Z7363,(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩,Z4202⟩,⟨⟨(R u116 Z1025 116),Z5861,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1956,Z6799,Z1956,Z1956⟩,⟨(R u116 Z3089 116),(R (R Z7570 u88 88) u104 104),(R u116 Z3089 116),(R u116 Z3089 116)⟩,(R Z4519 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4604 u38 38) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z6004,Z1108,Z1108⟩,⟨(R u109 Z2121 109),(R Z6830 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3258,Z7614,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z195 1),(R Z5191 u14 14),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R Z6248 u88 88),Z1353,Z1353⟩,⟨(R u109 Z2409 109),(R Z7011 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3563,Z7750,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z516 12),(R Z5391 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1495 93),(R (R Z6464 u88 88) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u116 Z2663 116),(R (R Z7240 u28 28) u104 104),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3864⟩,⟨⟨Z894,(R Z5658 u48 48),Z894,Z894⟩,⟨(R u106 Z1749 106),(R (R Z6626 u64 64) u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2994 u126 126),(R (R Z7501 u28 28) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5063 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R Z6056 u88 88),Z1158,Z1158⟩,⟨Z2197,(R Z6855 u64 64),Z2197,Z2197⟩,⟨Z3319,(R (R Z7644 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u72 Z286 72),Z5234,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1390,(R Z6354 u88 88),Z1390,Z1390⟩,⟨(R u113 Z2506 113),(R Z7087 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,(R Z7798 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z561 u76 76),(R Z5449 u48 48),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1552 u126 126),(R Z6500 u28 28),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2720 113),Z7313,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4130 u14 14)⟩,⟨⟨Z941,(R Z5712 u48 48),Z941,Z941⟩,⟨Z1815,(R Z6706 u64 64),Z1815,Z1815⟩,⟨Z3035,(R (R Z7521 u28 28) u64 64),Z3035,Z3035⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5099 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R Z6122 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,(R Z6931 u64 64),Z2236,Z2236⟩,⟨Z3375,(R (R Z7684 u64 64) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u72 Z328 72),Z5300,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1411,Z6394,Z1411,Z1411⟩,⟨(R u49 Z2530 49),(R (R Z7127 u28 28) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3689⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5502 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z6536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2810 u56 56),(R Z7341 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R Z4170 u14 14) u48 48)⟩,⟨⟨Z988,(R Z5782 u48 48),Z988,Z988⟩,⟨Z1848,Z6766,Z1848,Z1848⟩,⟨(R (R (R Z3074 u28 28) u52 52) u64 64),(R Z7543 u104 104),(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5147 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,(R Z6186 u88 88),Z1327,Z1327⟩,⟨Z2274,(R Z6975 u88 88),Z2274,Z2274⟩,⟨Z3495,(R (R Z7717 u28 28) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z447 65),(R Z5335 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1465 u76 76),Z6430,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u49 Z2589 49),(R Z7169 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3813⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5551 u38 38) u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u80 Z1644 80),Z6576,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2921 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4234 u48 48)⟩,⟨⟨(R u116 Z1035 116),Z5966,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6807 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u116 Z3095 116),(R (R Z7577 u64 64) u88 88),(R u116 Z3095 116),(R u116 Z3095 116)⟩,(R Z4535 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28103 ok28103)
