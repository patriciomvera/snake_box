import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s37131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 936849887092736014) (lf 57349)) (node (lf 12416508069) (lf 109964249628744) (lf 12416508069) (lf 12416508069)) (node (lf 118210990497927) (lf 1135001672419475500) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 13154607172) (lf 1892515) (lf 1892515))) (node (node (lf 1677795335) (lf 3277145) (lf 9076770944255903072278) (lf 1677795335)) (node (lf 1071961176664227982) (lf 1008900880973791256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232104501263) (lf 1008905279020564532) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976939) (lf 1130512370469748792) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 94568939094040) (lf 129756868477016) (lf 1220629)) (node (lf 135802505339063) (lf 783712102304301084) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 138546787237964) (lf 119311441748119) (lf 119311441748119)) (node (lf 64329148440629) (lf 7969660047360073564168) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10478020865789331144716) (lf 963877533244899358) (lf 8560181070686570725444) (lf 10478020865789331144716)) (node (lf 12685058221) (lf 7822239229252087496734) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1130484879860072462) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 90169349013516) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3391803) (lf 101165002326036) (lf 1335435)) (node (lf 1400875) (lf 138551552344140) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7379517380278345973806) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 16509747227) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3228003) (lf 127554489745446) (lf 13624270987)) (node (lf 16308920467) (lf 963870381587218456) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 105565330604086) (lf 16309182611) (lf 16309182611)) (node (lf 13429788191944845590572) (lf 1130533261996294212) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087519248516) (lf 1335320) (lf 140753998184566) (lf 954862087519248516)) (node (lf 31339772813337) (lf 100066027552796) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 123159530176596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 134149546344456) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399822) (lf 107213927055404) (lf 1153035867104739398) (lf 10551960982613777399822)) (node (lf 516127) (lf 963857187447881758) (lf 516127) (lf 516127)) (node (lf 794719) (lf 972862741193359374) (lf 794719) (lf 794719)) (node (lf 3457291) (lf 8707601870102859120652) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 1044949472692207636) (lf 10000343173)) (node (lf 59926403915789) (lf 15033172035) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 109962840309806) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 1071946881670430756) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3244399) (lf 107764488110136) (lf 1171471)) (node (lf 103916265447589) (lf 123151745400856) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771155) (lf 117659958689846) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040943791) (lf 138003206504536) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145159) (lf 878307490923020316) (lf 8707836071577133973542) (lf 118209782145159)) (node (lf 11584834534455200006170) (lf 10469605404) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622493385) (lf 1130494775062216712) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072827) (lf 9445615746041636225032) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 7895990184446622285868) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585337444088922204) (lf 1130512368053829652) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490073) (lf 7969885229540465754124) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3440975) (lf 936849887629606934) (lf 4764852231)) (node (lf 1433647) (lf 1008892084880637976) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 138550143057966) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 1130538757541249062) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288457225) (lf 3441021) (lf 140750642741316) (lf 3288457225)) (node (lf 31339772698647) (lf 7895918118056491204636) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 8265096213702441074752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753462165712) (lf 1153059508886437992) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 48932092846089) (lf 1134992876326379548) (lf 1044953867785797680) (lf 48932092846089)) (node (lf 1548349) (lf 774706002561171486) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 16845471756) (lf 1810587) (lf 1810587)) (node (lf 8658018415) (lf 6124958620587021942796) (lf 8658018415) (lf 8658018415))) (node (node (lf 8412526040113556504708) (lf 12214362166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 9297978762848117375020) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 138002669158422) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 91268994875406) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 936857583674245134) (lf 548871)) (node (lf 15637880999) (lf 963880284506996808) (lf 15637880999) (lf 15637880999)) (node (lf 8486466154191170060422) (lf 8265096202707324796972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 16845946950) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143286557491204) (lf 3473755) (lf 107763145932836) (lf 9740205143286557491204)) (node (lf 4362477615) (lf 819750793317302296) (lf 4362477615) (lf 4362477615)) (node (lf 12322920480632667160590) (lf 1008905279020580916) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726091) (lf 1130531062167699512) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 98966985670680) (lf 140751984918616) (lf 46732801187861)) (node (lf 100617327796375) (lf 6715425576528734748700) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 14362001484) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781798452) (lf 936831194992132104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85837127663780156267462668) (lf 13087522846) (lf 1044949475913433156) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 7896071241543333707806) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 16845488142) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 107761535320076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1597518) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 7896026214343152943150) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 17181925504) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020136461) (lf 3178857) (lf 140748629475366) (lf 3020136461)) (node (lf 31339638464533) (lf 105558351282200) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 963870381587398710) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980484325) (lf 1153059506470518852) (lf 16980484325) (lf 16980484325))) (node (node (lf 47830836387863) (lf 138551552344088) (lf 7969822192339821985828) (lf 47830836387863)) (node (lf 106115288719541) (lf 7822284264148849655836) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 138552827412566) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986896951) (lf 891787497708060680) (lf 7986896951) (lf 7986896951))) (node (node (lf 855771350710796430) (lf 1008900885470511148) (lf 9076770970644182138950) (lf 855771350710796430)) (node (lf 12819292335) (lf 8265096195010743402526) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1130534357884059662) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 8707610877302113878028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 101165136543766) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 16912449571) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 1135002771931103278) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 137999849750566) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863536651) (lf 3195253) (lf 127555697705016) (lf 43433863536651)) (node (lf 134702591025317) (lf 14227767320) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 7896107289032050409536) (lf 134705007239381) (lf 134705007239381)) (node (lf 17248936173) (lf 138004682899566) (lf 17248936173) (lf 17248936173))) (node (node (lf 963870385950048390) (lf 85767007789084) (lf 114361557778480) (lf 963870385950048390)) (node (lf 1548443) (lf 8265096193911231774748) (lf 1548443) (lf 1548443)) (node (lf 123159866687688) (lf 1130511267736879112) (lf 123159866687688) (lf 123159866687688)) (node (lf 70926889558125) (lf 9445624753240890982408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10773348927599370608674) (lf 107214463926324) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922744) (lf 7379508371979579588652) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345490649) (lf 1130537656821645332) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440925) (lf 972891878117277708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 936856484699471894) (lf 9597689991)) (node (lf 61026184060967) (lf 783713199668314136) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 8264961099116549947444) (lf 42336231399437) (lf 42336231399437)) (node (lf 197919140266084) (lf 108862053597232) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 149536802717708) (lf 3359103) (lf 129755660517446) (lf 149536802717708)) (node (lf 65424633258007) (lf 6420241642551826022428) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 9298167925027583557696) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896979) (lf 76974940848136) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330573028832560988168) (lf 810734798842003486) (lf 1153040260453302320) (lf 10330573028832560988168)) (node (lf 8389140541) (lf 6641611579735509680158) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 1130511268005314572) (lf 1826971) (lf 1826971)) (node (lf 1720445433782452286) (lf 7305550241306580729868) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 10847144907794593103878) (lf 107215269232704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943859833552900) (lf 7896071249239915102252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 1130537656955863062) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 108861181181966) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 972891878251495438) (lf 1204357)) (node (lf 15637717129) (lf 1135017065582231619) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 123156845821996) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 14496784472) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3408225) (lf 134151425392676) (lf 1138699)) (node (lf 3691421747) (lf 11677319192) (lf 3691421747) (lf 3691421747)) (node (lf 15034097864) (lf 117659824472116) (lf 15034097864) (lf 15034097864)) (node (lf 9224444023324234301610) (lf 891820483057057819) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 105557613084696) (lf 140753058660456) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 1008922871206674510) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 101164197019656) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 990895282651873428) (lf 783720904101576748) (lf 8560262135479863541828) (lf 990895282651873428)) (node (lf 4362592303) (lf 109961766567966) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 828747553117241358) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 127552744914956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 140747421515796) (lf 2483101701)) (node (lf 15771984011) (lf 14228676692) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 7379562416274619760686) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 828752501791981604) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 3309929) (lf 1703984) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 1135012667535654936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 963870381587415094) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135037413930598572) (lf 1130531063107223622) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47832447049751) (lf 878296495806578716) (lf 9445705833427346587684) (lf 47832447049751)) (node (lf 105565532897460) (lf 900805692481929244) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287332377) (lf 137999849668635) (lf 53332287332377) (lf 53332287332377)) (node (lf 13798700558169410289718) (lf 936849886690082824) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8191210140077751713934) (lf 819750800632234030) (lf 1108004269548552280) (lf 8191210140077751713934)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 16845537300) (lf 15101321431) (lf 15101321431)) (node (lf 3391763) (lf 1107962482066325516) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 129752439291926) (lf 13221798021)) (node (lf 130304812884133) (lf 711654505045000216) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 11677581358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1130512369261789222) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3162487) (lf 140749837434936) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 15033171992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 954868679756578880) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248936145) (lf 1130533263338471512) (lf 17248936145) (lf 17248936145))) (node (node (lf 31337759301653) (lf 954852741669879836) (lf 972885277557686320) (lf 31337759301653)) (node (lf 1564827) (lf 9298122869240100470812) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 1130531058946473992) (lf 778323) (lf 778323)) (node (lf 14020088509751603462204) (lf 8560262102494514708488) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12148121765) (lf 13087703092) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 16845553686) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359007) (lf 81373390077966) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 7969885235038023893014) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 1008893184392282136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124496039062568972) (lf 7896071253637961613364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 197919140249672) (lf 118757658394672) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 14497218648) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 774704903049543708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003799) (lf 116561655005256) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662515) (lf 7969624018563054534664) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 900827138461597726) (lf 8560181064089500958776) (lf 253979)) (node (lf 4094009373) (lf 8264925058224903012382) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1130522263121756172) (lf 2056395) (lf 2056395)) (node (lf 8658067521) (lf 9002650696090946486284) (lf 8658067521) (lf 8658067521))) (node (node (lf 15503581351) (lf 954868679756505152) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 900814488709169196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 16845668388) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 129751902421006) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 6789077440436839301140) (lf 1204359)) (node (lf 127554490237064) (lf 1335372) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259986953) (lf 7379508373079091216430) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 15838961772) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3514795) (lf 101166210285606) (lf 9597722763)) (node (lf 12148170899) (lf 1008905279020367896) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 864791189248278582) (lf 16309199059) (lf 16309199059)) (node (lf 68726792429645) (lf 114362363895876) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 810733704834072708) (lf 13086867480) (lf 135255903092846) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 819740899323330588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 15033172046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 118756383326216) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 34636696838159) (lf 864785690951942188) (lf 9076843027138708570180) (lf 34636696838159)) (node (lf 4228309023) (lf 963857187447865374) (lf 4228309023) (lf 4228309023)) (node (lf 1135030266232471708) (lf 891797947900542990) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3211529) (lf 140746884644876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 33538393350181) (lf 14362001475) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311039013061) (lf 7896071250339426730030) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 891802896575283236) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3244397) (lf 15972810800) (lf 94567463469188)) (node (lf 101716973740197) (lf 117653516156952) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 8265096208204882935862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927759) (lf 1130537660177088582) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782145171) (lf 878300893853155356) (lf 936856485773213734) (lf 118209782145171)) (node (lf 516147) (lf 85767142080540) (lf 516147) (lf 516147)) (node (lf 12691760790363645214744) (lf 1130484879457419272) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135805928259766) (lf 936856483759947784) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 352291) (lf 1008901984982138926) (lf 9445795934007196483672) (lf 352291)) (node (lf 11806492703664705601584) (lf 7084333445201925619756) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1843297) (lf 137998641790996) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7969876222341210996748) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 7969741119849947774998) (lf 1543577607)) (node (lf 1062944631225090188) (lf 900805692213133336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 117659421818926) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1130531060959739942) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 3219847) (lf 127556503011396) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 6715326497336932417564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 954868679756595264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248886993) (lf 1130538760896692312) (lf 17248886993) (lf 17248886993))) (node (node (lf 48932092846103) (lf 10469269532) (lf 972886377069330480) (lf 48932092846103)) (node (lf 1400987) (lf 6420241643651337650206) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1130538755527983112) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 9445777875628221857800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15369412773) (lf 100066497511478) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 7822239236948668891180) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 137998776008726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 936831195394785294) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 1044949472826425366) (lf 13355901063)) (node (lf 855780147877691534) (lf 864785690750451736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197556295) (lf 7896107282434980642868) (lf 61028197556295) (lf 61028197556295)) (node (lf 1908965) (lf 138004547862576) (lf 1908965) (lf 1908965))) (node (node (lf 12013723795) (lf 89620666875928) (lf 16376266868) (lf 12013723795)) (node (lf 101717107957927) (lf 9297933718055750565916) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 138551887888456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 5534689829625983565832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 86866653634590) (lf 8781623057767711047736) (lf 1302683)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1130534357749841932) (lf 6510321749) (lf 6510321749)) (node (lf 17249050817) (lf 9445399575458545303564) (lf 17249050817) (lf 17249050817))) (node (node (lf 100617059360903) (lf 12886237248) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768226848834) (lf 954857684640301100) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 2056240) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 140747018862606) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 7305793436785970806798) (lf 548869)) (node (lf 11208532105) (lf 109956397858883) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575462789314) (lf 963864884029276204) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 16845930564) (lf 1990891) (lf 1990891))) (node (node (lf 4899020807) (lf 3359067) (lf 9076843001849941131286) (lf 4899020807)) (node (lf 8781505959233624260750) (lf 11543085080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 12080218164) (lf 61028197523471) (lf 61028197523471)) (node (lf 7181262891) (lf 114361558589496) (lf 7181262891) (lf 7181262891))) (node (node (lf 29139004497941) (lf 94562496643096) (lf 130856380121176) (lf 29139004497941)) (node (lf 101717107859607) (lf 7895990175650529263644) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1008922871206674508) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329300533) (lf 8707529810309797806088) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164980977407000588) (lf 10603487262) (lf 9076689904751377694788) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 8264961087021922041886) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 698140415144149006) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 91268860657676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3440955) (lf 107762072190996) (lf 1597579)) (node (lf 3154485291) (lf 117660831105102) (lf 3154485291) (lf 3154485291)) (node (lf 12101460469257547055112) (lf 819750794793762862) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6778560549) (lf 16510050422) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3260771) (lf 129753513033766) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1008906378532012056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 109963377180726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13429720636300764741676) (lf 1130534361507938372) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 548888) (lf 7969741127546529169444) (lf 1237015)) (node (lf 35737953558553) (lf 9297978754052024352796) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 9298167936022699835476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 135249057988616) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 86441664369572064459407374) (lf 94568939372588) (lf 8560262136579375169606) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 1008893184392675358) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1130522263255973902) (lf 6510338079) (lf 6510338079)) (node (lf 3490059) (lf 7231871351402665394188) (lf 3490059) (lf 3490059)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 9002983966861419020308) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 15033983072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 95662746730542) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 1130537657895387172) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154370575) (lf 3285391) (lf 108863999754296) (lf 3154370575)) (node (lf 103916265447573) (lf 639000) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 123157516910646) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911023) (lf 138004280246376) (lf 16040911023) (lf 16040911023))) (node (node (lf 819742003734659206) (lf 900805692213452828) (lf 8781623047872106397734) (lf 819742003734659206)) (node (lf 1564861) (lf 1134992876326453276) (lf 1564861) (lf 1564861)) (node (lf 1008925627905638600) (lf 85221278351368) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056435) (lf 936857583271591944) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 864790095440904244) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585337444088922200) (lf 114359612375060) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3522841) (lf 8560181039900245147660) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 7969822184643240591382) (lf 2617434119)) (node (lf 26941189349415) (lf 10469212184) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 7379517383576880857140) (lf 15772246155) (lf 15772246155)) (node (lf 9076870068535266164902) (lf 138001057775664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288440841) (lf 3473789) (lf 13960265798) (lf 3288440841)) (node (lf 65424767508519) (lf 8264852999531353325596) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 116561118134336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753327947984) (lf 1130537662727225452) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10330428896601853558792) (lf 1135014318951071772) (lf 1062968266563715120) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130493675819008012) (lf 1827027) (lf 1827027)) (node (lf 1720445434319454302) (lf 639588116121894924) (lf 1720445434319454302) (lf 1720445434319454302))) (node (node (lf 1368103) (lf 13087719478) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 864785691555921964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827459) (lf 1130522263792844822) (lf 827459) (lf 827459)) (node (lf 3260709) (lf 9529851918) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 7969885230639977381902) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 13422362659) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575395639430) (lf 116559775957036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 1704091) (lf 1990819) (lf 1990819))) (node (node (lf 13490004103) (lf 3539291) (lf 13959987236) (lf 13490004103)) (node (lf 4362477613) (lf 900815587817930776) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879339945998) (lf 12080234548) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726059) (lf 1130534360702631992) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980732527781374738436) (lf 100066497314840) (lf 129757942218856) (lf 83418980732527781374738436)) (node (lf 135801968418967) (lf 7084360458003596869660) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 15033172044) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 7969669054559328321544) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 103914386137229) (lf 1134996726899245086) (lf 1062963874422947908) (lf 103914386137229)) (node (lf 16980091037) (lf 8265006123018195828766) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 738675560569667598) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3350935) (lf 129752305074196) (lf 1089541)) (node (lf 15772000427) (lf 138546787237955) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 8264961095818015064110) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 1130494776941264932) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167620109) (lf 3211625) (lf 12348489776) (lf 5167620109)) (node (lf 64325255864357) (lf 954868679756480536) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 1008906378532192310) (lf 64327135158341) (lf 64327135158341)) (node (lf 15906676909) (lf 114362498113606) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830433718279) (lf 711654507528044572) (lf 8560181053094384680996) (lf 47830433718279)) (node (lf 12416639157) (lf 7896071240443822080028) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 138553498501216) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 972852292208689160) (lf 7986798679) (lf 7986798679))) (node (node (lf 999886538786652302) (lf 11544059948) (lf 9076843028238220197958) (lf 999886538786652302)) (node (lf 12819292319) (lf 116558836432926) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 1130538755930636302) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 828739301008605196) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 108861718052886) (lf 13221601413)) (node (lf 95119232770189) (lf 16912769148) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 954858784151945262) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 1130504672680280102) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863667727) (lf 3228021) (lf 129754720993336) (lf 43433863667727)) (node (lf 134702591025301) (lf 1135023662652096536) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 8265042170506912530496) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040960209) (lf 138005085552756) (lf 16040960209) (lf 16040960209))) (node (node (lf 963870386419851398) (lf 107212853313564) (lf 1153022668266995760) (lf 963870386419851398)) (node (lf 2056381) (lf 116558702215196) (lf 2056381) (lf 2056381)) (node (lf 123159866671304) (lf 1130512367248523272) (lf 123159866671304) (lf 123159866671304)) (node (lf 70926889558077) (lf 972891877848842248) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10773348923200854310916) (lf 954862087988478004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441906360) (lf 810742496027377708) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345490641) (lf 1130538756333289492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473693) (lf 8560262104693537964044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 7969876227838769135638) (lf 10134560903)) (node (lf 61026184060943) (lf 86866519113752) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 100067638165556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 138001997414448) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 149536802717704) (lf 3383707) (lf 134153707094086) (lf 149536802717704)) (node (lf 34638307581975) (lf 6715389547731715719196) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 138551351017536) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896947) (lf 7231754255613330292744) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330573028832560971784) (lf 819744752982736926) (lf 1153049056546455600) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 783713201815928862) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1130512367516958732) (lf 1728715) (lf 1728715)) (node (lf 1720439936224313406) (lf 7969633027961332547596) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10847144912192639614982) (lf 105564055650368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276696404162) (lf 8265006130714777223212) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 876611) (lf 1130538756467507222) (lf 876611) (lf 876611)) (node (lf 3211559) (lf 13959806990) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8560262105793049591822) (lf 1335429)) (node (lf 15637880969) (lf 1135017070347386952) (lf 15637880969) (lf 15637880969)) (node (lf 40136939708425) (lf 9298167914032467279916) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 16846094424) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3440993) (lf 135250937036836) (lf 2885804043)) (node (lf 7717953587) (lf 1135002771930857496) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 891820488761327684) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 5100822552) (lf 134156257230956) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 98966515908636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 14227767374) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461525) (lf 107761266884616) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990895282651873420) (lf 810742501865848876) (lf 8781623064364780814404) (lf 990895282651873420)) (node (lf 4362592287) (lf 9298059819944828796958) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1130504671069667342) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 129751768203276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 828743699055116308) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1135023665269669972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 864786791067549742) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1130504672546062372) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3342697) (lf 14496235568) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 954873077803057176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1008906378532208694) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 783715955829489692) (lf 972868784883105830) (lf 84023517546404981246148614)) (node (lf 516157) (lf 900805692616146972) (lf 516157) (lf 516157)) (node (lf 48933972287513) (lf 138001057775643) (lf 48933972287513) (lf 48933972287513)) (node (lf 135805995245751) (lf 7969822176946659196936) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1335331) (lf 864786796906020910) (lf 1099005866386817128) (lf 1335331)) (node (lf 70922862534705) (lf 9298167906335885885470) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101321375) (lf 1130493676355878932) (lf 15101321375) (lf 15101321375)) (node (lf 3424531) (lf 1152998479011119116) (lf 3424531) (lf 3424531)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 134150485868566) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 774704900767711256) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 1135002771931119662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 114360350629926) (lf 15638257863) (lf 15638257863))) (node (node (lf 86871016292486) (lf 3252619) (lf 108864805060676) (lf 86871016292486)) (node (lf 9002857885867424759972) (lf 1135030259721961496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 963875879145537600) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248919785) (lf 1071975468972752984) (lf 17248919785) (lf 17248919785))) (node (node (lf 48929945346069) (lf 954848888547205148) (lf 1044942872669356080) (lf 48929945346069)) (node (lf 2056383) (lf 123155772080156) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1130533257969762312) (lf 778315) (lf 778315)) (node (lf 141304224719085) (lf 8707836055084459556872) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11611185285) (lf 864791194952532022) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 98967589650476) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 738675561106538518) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408159) (lf 936830095883141134) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 96218744414351) (lf 10603446296) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 8265006135112823734324) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257865) (lf 138003205521456) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 3506559) (lf 15570960488) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7895981168451274506268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 117661166649416) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577880275) (lf 8559919828922833928200) (lf 16577880275) (lf 16577880275))) (node (node (lf 221203) (lf 89620801486878) (lf 9076689898154307928120) (lf 221203)) (node (lf 8389107757) (lf 95668115193886) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1130531059214909452) (lf 1663131) (lf 1663131)) (node (lf 8657838145) (lf 9445372553860781031436) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282290311) (lf 963877535526600768) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276495052932) (lf 8265042159511796252716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 11141341222) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 130851414065166) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 7969669061156398088212) (lf 1335431)) (node (lf 1044936279761125512) (lf 622659) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 7896017207143898185774) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 15973179502) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3539297) (lf 108862791794726) (lf 11476770955)) (node (lf 16308936883) (lf 12080021528) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 7822284278442500816950) (lf 14295916691) (lf 14295916691)) (node (lf 68726792429613) (lf 138002669535300) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954848892909928580) (lf 116559171977240) (lf 140753461313646) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 7822239228152575868956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1135030259721961550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 127552476479496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551816850382935736334) (lf 900814488306475052) (lf 972891882009591878) (lf 10551816850382935736334)) (node (lf 516151) (lf 1008893184392658974) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1130512367651176462) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 6125057699778824273932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 936857584076898324) (lf 4630683653)) (node (lf 26941055082509) (lf 14362894422) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 8265006131814288850990) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 1130512369127571492) (lf 7449944167) (lf 7449944167))) (node (node (lf 94568470126730) (lf 3260781) (lf 16375513136) (lf 94568470126730)) (node (lf 101716973740181) (lf 123151745384472) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 116560447045686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449927727) (lf 1130538759688732742) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488007) (lf 819740898585133084) (lf 7969876236634862157862) (lf 100615985488007)) (node (lf 516139) (lf 954848888547278876) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 10402988040) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805928128694) (lf 7969876220142187741192) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 417827) (lf 11678277678) (lf 9445804941206451241048) (lf 417827)) (node (lf 11806492703664705568816) (lf 783720898263105580) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 12987084341976450695256) (lf 1130504671472320532) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3375385) (lf 8560172032700990390284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 114359276011542) (lf 2617319431)) (node (lf 1062952877763674252) (lf 85767007469592) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302231115) (lf 9298122879135705120814) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1130533259983028262) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3375485) (lf 129755526299716) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 7084261378811794538524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 963875879145553984) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753462198504) (lf 1130533264412213352) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 31337759285257) (lf 10940022812) (lf 1044943972181000240) (lf 31337759285257)) (node (lf 2056363) (lf 6715389548831227346974) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130484879725854732) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 9003074032256896827400) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15369281669) (lf 954863182198366262) (lf 15369281669) (lf 15369281669)) (node (lf 1728707) (lf 7896026213243641315372) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1130504671606538262) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522847) (lf 7969669057857863204878) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 1107999867609726998) (lf 13356032135)) (node (lf 1071961176664260774) (lf 94563100622872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 43435743043599) (lf 8265042163909842763828) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638241481) (lf 130852286480432) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161207443) (lf 85766403489816) (lf 16510484598) (lf 14161207443)) (node (lf 101717107957911) (lf 6715398554930970476572) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 117653516173388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 81372987424776) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 107212987547678) (lf 9076770962947600744504) (lf 1269907)) (node (lf 12953559213) (lf 98966650126366) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1130537656284774412) (lf 6510321741) (lf 6510321741)) (node (lf 141304224555201) (lf 82472767504396) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005875364007) (lf 12885450816) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 963864884029259820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 12348489755) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 7969741115451901263886) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 7969876223440722624526) (lf 155655)) (node (lf 15637733541) (lf 109964249645128) (lf 15637733541) (lf 15637733541)) (node (lf 963880284776317062) (lf 1008900880974069804) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 13288128539) (lf 1925315) (lf 1925315))) (node (node (lf 1677795333) (lf 3391835) (lf 9076897045045469675542) (lf 1677795333)) (node (lf 35737416622125) (lf 1135001672419213336) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339946054) (lf 1135006070465986612) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13355938164705535279146) (lf 138002669436984) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46731190542357) (lf 107213926793240) (lf 134154915053656) (lf 46731190542357)) (node (lf 135802102669479) (lf 8264925057125391384604) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 14227767372) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329169461) (lf 82472499068936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606868) (lf 10940039198) (lf 9445624786226239815748) (lf 10478164998020038606868)) (node (lf 16980091061) (lf 100066161770526) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1130485979371716622) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 9395634188) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3473723) (lf 13959856148) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 123156241842254) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 819750794927980590) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 16846340214) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 130853024677926) (lf 7453250302387237781643)) (node (lf 1482805) (lf 12214255640) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 100060793241654) (lf 1744981) (lf 1744981)) (node (lf 16980484331) (lf 1130537660042870852) (lf 16980484331) (lf 16980484331))) (node (node (lf 30238247673875) (lf 1597464) (lf 972867685371478052) (lf 30238247673875)) (node (lf 35737953542169) (lf 864776895462899740) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 138552693194836) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 140746616209416) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 954857689941966892) (lf 8707836089169320017990) (lf 105014031999119)) (node (lf 12953575599) (lf 10603839518) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 1130531059349127182) (lf 6376054863) (lf 6376054863)) (node (lf 3375377) (lf 7305658327697637818380) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 91269531746326) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 1135030262339436640) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668971721) (lf 1008901980485681198) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301854223) (lf 3482023) (lf 13960151096) (lf 5301854223)) (node (lf 134702859493557) (lf 138546787237912) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319301) (lf 9298167919530025418806) (lf 134704470319301) (lf 134704470319301)) (node (lf 131407344877742) (lf 138004548681836) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963857191810515078) (lf 900827138327379996) (lf 9076770953051996094502) (lf 963857191810515078)) (node (lf 1548467) (lf 963856087936253980) (lf 1548467) (lf 1548467)) (node (lf 123159866687700) (lf 137997836484616) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056427) (lf 7969885227341442498568) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 98961147199523) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 95669054717996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585337444088905816) (lf 1130522263658627092) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 9076626829067826954262) (lf 4764917767)) (node (lf 26941189349391) (lf 1134992876326060056) (lf 26941189349391) (lf 26941189349391)) (node (lf 128656485138570) (lf 7822239241346715402292) (lf 128656485138570) (lf 128656485138570)) (node (lf 1908841) (lf 107762541953072) (lf 1908841) (lf 1908841))) (node (node (lf 1225005487863463944) (lf 3506557) (lf 118760544075846) (lf 1225005487863463944)) (node (lf 65424767508503) (lf 86871887822876) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 117660629778496) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1130537662861443182) (lf 1990771) (lf 1990771))) (node (node (lf 10330573011789929414664) (lf 878296495940796446) (lf 1071975465952673840) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 8264916051025648255006) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 137998104920076) (lf 1827019) (lf 1827019)) (node (lf 1720445434319454270) (lf 6789041407241773760524) (lf 1720445434319454270) (lf 1720445434319454270))) (node (node (lf 10846928735012479320070) (lf 105564055633984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 864785691690139692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 1130531059885998102) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 101164599672846) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 8560181040999756775438) (lf 1106053)) (node (lf 12416491657) (lf 13422362691) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 117659287601196) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 2056400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 3318163) (lf 118758262374436) (lf 13490004101)) (node (lf 1369129474381430828) (lf 95662746484760) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12322920488879339913230) (lf 8265096207105371308084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943819) (lf 1130537659237564472) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 100060054863896) (lf 130857453863016) (lf 99516339626131)) (node (lf 105015642742935) (lf 7379508363183486566428) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1135030259721961548) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 90169080578056) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 846763051944411276) (lf 1134993975838007326) (lf 1071971073677705284) (lf 846763051944411276)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 747682759824424974) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 13959790604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3375425) (lf 134150351650836) (lf 872488965)) (node (lf 11745452171) (lf 14228414548) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 100067235512366) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 90170355744804) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167751181) (lf 3228009) (lf 13153894448) (lf 5167751181)) (node (lf 64325255864341) (lf 1008911876090232856) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 12214435894) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980484269) (lf 138002669551686) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447000599) (lf 878288799225069596) (lf 8707836070477622345764) (lf 47832447000599)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 48934106505241) (lf 137998641618964) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986798647) (lf 1044909887320358920) (lf 7986798647) (lf 7986798647))) (node (node (lf 999903581552459926) (lf 11543273516) (lf 9076897071433748742214) (lf 999903581552459926)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 9932333076) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 114358604922892) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 13959872534) (lf 11074183301)) (node (lf 130303739125901) (lf 16912449603) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 963865983540903982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 1130511269750145062) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3277173) (lf 130854232637496) (lf 96217938911371)) (node (lf 103915996881045) (lf 1008923970718318616) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 109964048269376) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248936169) (lf 138005219770486) (lf 17248936169) (lf 17248936169))) (node (node (lf 7896026205551422750854) (lf 89620667285532) (lf 891820483057057840) (lf 7896026205551422750854)) (node (lf 1564851) (lf 9298113862040845713436) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 138002669043720) (lf 778333) (lf 778333)) (node (lf 14020102025498824769596) (lf 1044949471886901256) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10773348927598900822020) (lf 12080930868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 7822230229749414133804) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 10066550806) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 8707836057283482812428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 9076680872263355498518) (lf 11208302727)) (node (lf 61026049777679) (lf 86866653331480) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 9297978767246163886132) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1621353597059760200) (lf 13959913520) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 149536802701320) (lf 3408255) (lf 135253218738246) (lf 149536802701320)) (node (lf 65424633159703) (lf 7084324429206577840156) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 13422395464) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 7305541231908302716936) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 878301993499017246) (lf 7969876246530466807864) (lf 1269787)) (node (lf 4094074909) (lf 7822203200455068467230) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 138002669076492) (lf 2056403) (lf 2056403)) (node (lf 2105473) (lf 8707502790911056789516) (lf 2105473) (lf 2105473))) (node (node (lf 12282355879) (lf 105558351306816) (lf 12282355879) (lf 12282355879)) (node (lf 954873085387358340) (lf 105564659515436) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 942147) (lf 11006148635) (lf 942147) (lf 942147)) (node (lf 3227943) (lf 118756785979406) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 9076770939857856561166) (lf 1597573)) (node (lf 101166211170440) (lf 116553870311491) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745223) (lf 138550008840236) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 15570526312) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033517067) (lf 3473761) (lf 140748495257636) (lf 5033517067)) (node (lf 7717969971) (lf 864790088797028376) (lf 7717969971) (lf 7717969971)) (node (lf 5704933395) (lf 9298167918430513791028) (lf 5704933395) (lf 5704933395)) (node (lf 68726792478797) (lf 1130512371275055172) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670533) (lf 13086851096) (lf 135255768875116) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 9297969746852769595420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 14362001486) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 108860778528776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 878300894926897196) (lf 9076770969544670511172) (lf 8117414155484147122316)) (node (lf 532543) (lf 86866653708318) (lf 532543) (lf 532543)) (node (lf 14832803997) (lf 882790748645785614) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 134149814779916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 114359141793812) (lf 2483134469)) (node (lf 1417261) (lf 1135023662652096579) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 864786791201767470) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 882795697320525860) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 3506539) (lf 15570108464) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 13422362648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045637) (lf 12214452278) (lf 64327672045637) (lf 64327672045637)) (node (lf 7449960527) (lf 1071965573368102982) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615985488019) (lf 810737553593761820) (lf 1153012772662280230) (lf 100615985488019)) (node (lf 499755) (lf 7822320292945868685340) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 138005084799003) (lf 53332287234073) (lf 53332287234073)) (node (lf 135805189939383) (lf 9076626821371245559816) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 864786790463569966) (lf 9076843038133824847960) (lf 303139)) (node (lf 11806208975238779568176) (lf 138549069316126) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111)) (node (lf 3522835) (lf 7305739392490930634764) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1105927) (lf 3391821) (lf 135249997512726) (lf 1105927)) (node (lf 846771849111306380) (lf 783712100156669976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443769480) (lf 8265096203806836424750) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 138002669289510) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3449251) (lf 13960249412) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 16912449560) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1008911876090331200) (lf 121510330671253) (lf 121510330671253)) (node (lf 15906709713) (lf 1130534362850115672) (lf 15906709713) (lf 15906709713))) (node (node (lf 31337759301641) (lf 963856087936163868) (lf 1153029265336860720) (lf 31337759301641)) (node (lf 1466539) (lf 9298167905236374257692) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1130534357481406472) (lf 680011) (lf 680011)) (node (lf 141304224719069) (lf 8781623031379431981064) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369347237) (lf 878307492667850806) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 1130493676490096662) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440927) (lf 82472901722126) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 9002902903167637831702) (lf 13355835527)) (node (lf 131403384971407) (lf 1134993975837704216) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 105565196386356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908967) (lf 127553751547952) (lf 1908967) (lf 1908967))) (node (node (lf 12013707411) (lf 3539327) (lf 15839395948) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 8264916049926136627228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 9298122893429356281928) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 78074452492296) (lf 16577880243) (lf 16577880243))) (node (node (lf 221195) (lf 86866519416862) (lf 972891881070067768) (lf 221195)) (node (lf 8389107741) (lf 9297942726354516951070) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1062926485121359884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889394241) (lf 81373255860236) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503646887) (lf 1008911880586788928) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 109962706092076) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 16845684774) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 134149948997646) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 90169885884436) (lf 1597575)) (node (lf 127555698213000) (lf 1597516) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933166948361) (lf 8264952088618760306734) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 16846274670) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3162467) (lf 13960003622) (lf 13624254603)) (node (lf 12282388627) (lf 1135006070465789976) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 7896071254737473241142) (lf 16309215443) (lf 16309215443)) (node (lf 68726792233005) (lf 972885277557686299) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248530) (lf 116553870237720) (lf 135256305746036) (lf 954862087519248530)) (node (lf 1515577) (lf 7896026204447548293148) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 16912449614) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 129751499767816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960965571011592206) (lf 900827139401121836) (lf 1044949476047650886) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 10603823134) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 114359612325902) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 8560181044298291658772) (lf 4630814725)) (node (lf 59926672416805) (lf 15033172003) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 105564793733166) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 1130522264732368932) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 3342701) (lf 16509747248) (lf 774704907278172292)) (node (lf 99517816152213) (lf 622616) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 9298113876334496874550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449731119) (lf 1153059506604736582) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171532423) (lf 864780749122306076) (lf 936857585284857894) (lf 118208171532423)) (node (lf 516123) (lf 963856087936237596) (lf 516123) (lf 516123)) (node (lf 119311441764553) (lf 16845438984) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805122822326) (lf 8560172030501967134728) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1351843) (lf 11677491246) (lf 9076897081329353392216) (lf 1351843)) (node (lf 11806492703664571351088) (lf 783720898397323308) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1585320401457348696) (lf 882790749048438804) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408153) (lf 8707745985290935238668) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 972859988790083606) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 85767141687320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181279307) (lf 123156980039726) (lf 7181279307) (lf 7181279307)) (node (lf 16577781959) (lf 1130534359494672422) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739465) (lf 3391869) (lf 134153572876356) (lf 1006739465)) (node (lf 1499191) (lf 7379409283991684235292) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1008911876090347584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 130857723298000) (lf 1130534363923857512) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 48929945329673) (lf 10469531676) (lf 1153030364848504880) (lf 48929945329673)) (node (lf 2056347) (lf 7084324430306089467934) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 1130485979237498892) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 78074720927756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 963877534855512118) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 1130511268676403222) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178789) (lf 9076473702282449567758) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3178841) (lf 8560262110191096102934) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 94563234840600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197556239) (lf 109963242962996) (lf 61028197556239) (lf 61028197556239)) (node (lf 1908937) (lf 138005084799024) (lf 1908937) (lf 1908937))) (node (node (lf 14161436819) (lf 89620801110040) (lf 17181573248) (lf 14161436819)) (node (lf 105015777091751) (lf 7084333436405832597532) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 123151745400908) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415253) (lf 6789068426640514777096) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269899) (lf 954849988058832926) (lf 936857587298123844) (lf 1269899)) (node (lf 12953559197) (lf 9297969747952281223198) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 1130538755796418572) (lf 8389402717) (lf 8389402717)) (node (lf 17248821441) (lf 936831195260567564) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005338427527) (lf 13087801408) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 1008900880974053420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 16845832248) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 882783596853985294) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286727) (lf 3522863) (lf 8560172033800502018062) (lf 286727)) (node (lf 12416508041) (lf 954873077803057219) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 11543363628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 13288824902) (lf 1925283) (lf 1925283))) (node (node (lf 4899151881) (lf 3440987) (lf 11006246948) (lf 4899151881)) (node (lf 3288719405) (lf 810743593928343576) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423038629232654) (lf 963869282075787316) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040960235) (lf 1130522266074546232) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 95662008287256) (lf 135254426697816) (lf 46732801155093)) (node (lf 135802102669463) (lf 95667980976156) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1135023662652096588) (lf 135804250415303) (lf 135804250415303)) (node (lf 64328208916533) (lf 6789077433839769534472) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10478164998020038606860) (lf 10603749406) (lf 972891881875374148) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 9297978755151535980574) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 10403037198) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 101164465455116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3506491) (lf 118757188632596) (lf 1597587)) (node (lf 11745468587) (lf 639043) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 7822239238048180518958) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 17181139072) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3342691) (lf 135251071254566) (lf 1155085)) (node (lf 64324987412517) (lf 1135007169977434136) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610195) (lf 954863182198439990) (lf 64327403610195) (lf 64327403610195)) (node (lf 15906726061) (lf 1130538759554515012) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650343447) (lf 138546787147800) (lf 1153011673150652452) (lf 30238650343447)) (node (lf 1405154423445291032) (lf 864776895597117468) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348821) (lf 123159664394326) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896983) (lf 8707601867903835865096) (lf 7986896983) (lf 7986896983))) (node (node (lf 122606218043535) (lf 954870334929666092) (lf 9002983994349209714758) (lf 122606218043535)) (node (lf 12953575583) (lf 1134993975838097438) (lf 12953575583) (lf 12953575583)) (node (lf 778327) (lf 1071941932995690510) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 7969741114352389636108) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10066722838) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 1135030264486920288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013001) (lf 11677564974) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 1153059504323035172) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301985295) (lf 3178869) (lf 118759604551736) (lf 5301985295)) (node (lf 101716973625493) (lf 1008922871206674456) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 138550679928886) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960233) (lf 130855843618926) (lf 16040960233) (lf 16040960233))) (node (node (lf 963870386419851410) (lf 89620667269148) (lf 9445705834526858215462) (lf 963870386419851410)) (node (lf 1548459) (lf 10469621788) (lf 1548459) (lf 1548459)) (node (lf 119311374647496) (lf 1130504670667014152) (lf 119311374647496) (lf 119311374647496)) (node (lf 2072701) (lf 8560181037701221892104) (lf 2072701) (lf 2072701))) (node (node (lf 10773132750418740527108) (lf 98961147322420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922748) (lf 9297942734051098345516) (lf 140750441922748) (lf 140750441922748)) (node (lf 123710025179345) (lf 1130533258775068692) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391773) (lf 9445624755439914237964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 7305793441184017317910) (lf 4765048839)) (node (lf 26941189316623) (lf 774706000279355416) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 7896026217641687826484) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621353597059760200) (lf 138001863180336) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 149534520999944) (lf 3539325) (lf 127556637229126) (lf 149534520999944)) (node (lf 30239992635415) (lf 9297870667660967264284) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 123158187999296) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560988180) (lf 878297595452440606) (lf 1108004263508508720) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 94568603549726) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1130504670935449612) (lf 2056415) (lf 2056415)) (node (lf 1720445434319323198) (lf 7231763265011608305676) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 10847144912193109418018) (lf 105558217089088) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 7822284272944942678060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 1130534358420930582) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 107761669537806) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 9076689875064563744782) (lf 1138821)) (node (lf 15637880997) (lf 13423370312) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964805) (lf 9298122878036193493036) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 14496235547) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3375457) (lf 129753378816036) (lf 109960357789828)) (node (lf 1466419) (lf 954858784151683096) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 116560312827956) (lf 15101206729) (lf 15101206729)) (node (lf 15772246187) (lf 1130538758749208632) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670547) (lf 105564055535640) (lf 135255500439656) (lf 117108525670547)) (node (lf 135801968320663) (lf 810733699934355484) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 16912449612) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 9127198728) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990878240020267148) (lf 1135014319085289502) (lf 1153035866970521668) (lf 990878240020267148)) (node (lf 4362592311) (lf 7822320294045380313118) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 118756651761676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 135249863294996) (lf 1409359877)) (node (lf 15772016811) (lf 14227767363) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 9297978763947629002798) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 137999715532836) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3260777) (lf 13288128560) (lf 42334217805837)) (node (lf 64324987297813) (lf 12885426200) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672078421) (lf 1135007169977614390) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104127590573) (lf 1130522267014070342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832446984211) (lf 774708756574732316) (lf 8781623046772594769956) (lf 47832446984211)) (node (lf 12953526453) (lf 105563585773596) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332425) (lf 2056219) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 7305739390291907379208) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459918) (lf 13087637548) (lf 1044953874765250648) (lf 999903581552459918)) (node (lf 864796144030826654) (lf 117658348077086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 778271) (lf 10403086356) (lf 778271) (lf 778271)) (node (lf 3358995) (lf 972854491231944716) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 118757322850326) (lf 13221666949)) (node (lf 103915460010125) (lf 16913031292) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 1008901980485697582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 891803996086911014) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3309941) (lf 135252279214136) (lf 96217938911367)) (node (lf 134702322458773) (lf 14362001432) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 105558351380544) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040927441) (lf 1130531064315183192) (lf 16040927441) (lf 16040927441))) (node (node (lf 13745439023113) (lf 85767142006812) (lf 114362363183152) (lf 13745439023113)) (node (lf 1564843) (lf 117658213859356) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130522262853320712) (lf 761931) (lf 761931)) (node (lf 14020102025498287898684) (lf 1153035862943989768) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 88255274414894044026257412) (lf 12080144436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 7896017206044386557996) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 10403102742) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522845) (lf 9445705820233207054348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 936857584211116054) (lf 13355786375)) (node (lf 91276186993368266130636814) (lf 963857187447488536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249052438445024641036) (lf 7822284277342989189172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 197919140266056) (lf 16846028848) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1543675923) (lf 3441023) (lf 140750776959046) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 7379472334386467536924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 13422411848) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 936825697433911304) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 878307491057238046) (lf 7969885253729721565240) (lf 237595)) (node (lf 8389107765) (lf 7895990176750040891422) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 972862741059141644) (lf 1728667) (lf 1728667)) (node (lf 8658067553) (lf 8781289767206029213708) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745419399) (lf 107215269249088) (lf 11745419399) (lf 11745419399)) (node (lf 1026930679425286276) (lf 900814488574951468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106994141370981130044981282) (lf 11007123492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 127552879132686) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 82473304375316) (lf 1138823)) (node (lf 127555698213028) (lf 116561319460940) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166964745) (lf 6715425586424339398702) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 16846225512) (lf 7047258149) (lf 7047258149))) (node (node (lf 80396297311661228071944203) (lf 3490145) (lf 11140464678) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 900818886352863256) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 138550545711156) (lf 14430150867) (lf 14430150867)) (node (lf 68726792478765) (lf 114362363183131) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136348821) (lf 5235040280) (lf 140753327095916) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 819740899189112860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1135024762163740750) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 13959757832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 864785697394393132) (lf 9445705851019532632132) (lf 1302559)) (node (lf 4228309039) (lf 954849988058906654) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1130511268139532302) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 135249326424076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 7969822183543728963604) (lf 4630618117)) (node (lf 26941055131685) (lf 14362632278) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 7822284274044454305838) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 1130511269615927332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 85771370446980) (lf 3195245) (lf 15838576688) (lf 85771370446980)) (node (lf 93091568025198314593222676) (lf 116553870311448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 1135007169977630774) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449960495) (lf 1130534361642156102) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171532435) (lf 810733699330375708) (lf 7969822193439333613606) (lf 118208171532435)) (node (lf 499739) (lf 109961632350236) (lf 499739) (lf 499739)) (node (lf 12691792317210438565960) (lf 1130480481410842632) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805928259798) (lf 7305793433487435923464) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 319523) (lf 900815587818102830) (lf 8781713147352444665944) (lf 319523)) (node (lf 11806492703664705601592) (lf 6641611587432091074604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123160269340830) (lf 85222083657748) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195157) (lf 7305793435686459179020) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 140747555733526) (lf 1006706695)) (node (lf 1062952877763674276) (lf 864776894657298456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443753096) (lf 116559910174766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 1130522264866586662) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 3187075) (lf 118760409858116) (lf 95668115988618)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 12885524544) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248919761) (lf 1130537661385048152) (lf 17248919761) (lf 17248919761))) (node (node (lf 48929945346057) (lf 1008895937198424092) (lf 114362497417264) (lf 48929945346057)) (node (lf 2056371) (lf 138548935098396) (lf 2056371) (lf 2056371)) (node (lf 12765570287955020955674) (lf 1130537656016338952) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513900345131228) (lf 9445705818034183798792) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12148056197) (lf 900827140072210486) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 819749695282135084) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 1130494776001740822) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473695) (lf 7305586271203111387150) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 972891878788366358) (lf 11208417415)) (node (lf 131403384938639) (lf 783720896249823256) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601103884) (lf 7822320306140008218676) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257865) (lf 138004279394352) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 1335363) (lf 15973613678) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 94568469331996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 123158724870216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 7231763262812585050120) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286299) (lf 107212987531294) (lf 8707836081472738623544) (lf 1286299)) (node (lf 95509714830349899516968988) (lf 7379508364282998194206) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1810525) (lf 1130533258238197772) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 666609713886167052) (lf 17249050849) (lf 17249050849))) (node (node (lf 15503515783) (lf 1008911876090257472) (lf 15503515783) (lf 15503515783)) (node (lf 47834058006599) (lf 94563235102764) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1269808) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 135249460641806) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 9932505108) (lf 1204363)) (node (lf 127555698196616) (lf 138546787221571) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259970569) (lf 98967723868206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 16846323828) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3195235) (lf 118758396592166) (lf 11476787339)) (node (lf 16308953267) (lf 100060658843672) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 13429788191944845590604) (lf 1130522266879852612) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 954862087049461892) (lf 286744) (lf 140753863966836) (lf 954862087049461892)) (node (lf 35737953558581) (lf 8264961085922410414108) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 117661971955796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 130851011411976) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777399830) (lf 94568939356204) (lf 1107999870830952518) (lf 10551960982613777399830)) (node (lf 516143) (lf 1134993975838081054) (lf 516143) (lf 516143)) (node (lf 6510338127) (lf 138002669092878) (lf 6510338127) (lf 6510338127)) (node (lf 3358987) (lf 7969732107153134878732) (lf 3358987) (lf 3358987)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 972891878654148628) (lf 9463472261)) (node (lf 59926672416781) (lf 15033720928) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 7896107279136445759534) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 1130533259848810532) (lf 7047274567) (lf 7047274567))) (node (node (lf 94568470126724) (lf 3211631) (lf 17180917808) (lf 94568470126724)) (node (lf 134702322573461) (lf 138546787221528) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530437) (lf 8265105215404137693238) (lf 119311307530437) (lf 119311307530437)) (node (lf 13503516619794991923246) (lf 118761215713368) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118209782210711) (lf 864776894858919964) (lf 7969885243834116915238) (lf 118209782210711)) (node (lf 417835) (lf 1008892084881031196) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 1130493675550572552) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 8707745983091911983112) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 13087653934) (lf 9445831962804215513176) (lf 1368227)) (node (lf 141300197744825) (lf 7822203208151649861676) (lf 141300197744825) (lf 141300197744825)) (node (lf 12987084341976450695256) (lf 1130511268542185492) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3424537) (lf 936857583540027404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 7305739397988488773654) (lf 2617368583)) (node (lf 1062952877763625100) (lf 963856087935844376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167996939) (lf 9298167915131978907694) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 1130537658029604902) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288457229) (lf 3416479) (lf 135253084520516) (lf 3288457229)) (node (lf 31339772796967) (lf 711654508132024348) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 12885540928) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753462198480) (lf 1130538761970434152) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 48932092846101) (lf 13087506460) (lf 118761215164464) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 774706002426953758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 10403020812) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 6051171644292049518604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 12215148598) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 100067101294636) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 1130512368188047382) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195173) (lf 90169483231246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3211609) (lf 9002983967960930648086) (lf 1122313)) (node (lf 1071961176664260750) (lf 963864884028997656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61029271330887) (lf 954862082686812212) (lf 61029271330887) (lf 61029271330887)) (node (lf 1925227) (lf 1130511270958104632) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 86865915133976) (lf 127557845188696) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 783712102170083356) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 639052) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415221) (lf 936830095480487944) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1286173) (lf 963857187447791646) (lf 7969885260326791331908) (lf 1286173)) (node (lf 16980123837) (lf 819741998700740638) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 698139315632504846) (lf 6510321693) (lf 6510321693)) (node (lf 141304157438144) (lf 7969669056758351577100) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8486322024707295297670) (lf 1135012667535679552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 11543347244) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 13153894427) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 1062927584633159694) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p37131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e298cc63f0cd94c5e31a81e0a62b131c2ba53138dda18c438d41af86920d0c2d981aea6230b6419841ff87560eb40ff530f87520c42986c0f30289200e4018270a61702b459f5309905622ca89ec63f0c8244f20e5c1b5006a09040e541ad82f20e9c8ee81ad260f03cc08f5305822e0b52981c6e326031a1c35852ff8132035297ec09901a14bee04c80b88e7b1d043bf473b8e7617f439e520b82f2482c2ba52f9821e4bb297bc1bf25eb197c0ff45df874a496a2eec5df0ab21772979c2f325e323bc40cc8d510314bbe1ea863107e6165426b8190a5db16540c852eb84ae097c11480b6a5d31ce439b830f0a35064e0bb8192a5cf16cc2eb52e5813202da971c17d02ee02da970c4990df1232646c88c8a5bf026406952dd8576046296dc1c1045200a296cd1dd02314b5e17181eaa5ab0e941e052d380361832968c64d07f70f3c1fd52cf879e019c1fe52cd8fc6233646188cca5970a5c1af52c9837e196c30652c781f6140425152c580d24aa2961c20d04a91f7e3ef92c191b21e62406c8d310194afe33581e9257b2274454480991ae202295dc019003e034a95cc22704f14ade74682a91b9121ae46a886aa56b0f5422092b3808a0fc246ec60d0e861bcc2ba478d91ba1e3444885be87cb0f341f252b191ae2112957c1b503954ab6035808e8ddf1d0c3778574a5570aa430b80390399207630a841b0cd90c9e19387e911ae2072954c227013e0342953cf8d01be3faa952c7170eb54a8e079811a817f116c2bd846e817702ec00780bea52f4a5c2df52a182e20e64093819ea53f05c41ce80cb03414a261c89288a53b1c4c386860ca5370dcc34e874ea533170494bc3b9252b225c44c883488ef05e40d6447188e2153c23b475d89f60f2e3c787d482431d043ad875d0dda18ac306411d823a004409043c987960d0c1e45293809e0fb23c2c49f004e006428e851b0cba101a3c1c00b0f0a1e0a948c68d08c948d604e80b881b301e406c47bf8b82134e3b4840b91d2223a202c8d50f7d03661eb85170cba102a041c62707d5001602e80e3000a42ba004c617039500160718059000a411a003c3d72469001600280e300b6015c02a8fe3212e42e413b8006800b038c00290b0800f495433083d701b204fc205400587ae038c040808300b6015484b866124ee1014205926f216a42cc27284250c7642b40038009000a421c25284b1203e1f9c85d44c589a215121f1c4c509a615d2004c00900020f8a947c29f06bd4a3614b8312a517013c08f528986d20ee2943d1c3168202b457b528581e60522202c3d708094a0e1ea81bd00a200a2940c62d07d549fe93e866c919f089c12a47898f12233a6d3cda91b4e15d293ed279115549ee31a805107dd042e4468840800b12cc0028001021549e646c87de880b14242168404a4ef10bc93ac65324dd48d6284842d081121fe07a835e8fcf03cc3dbc04d059e047a003c63b0c2a001c00092350cda02b445981cb0f171e2c3f340a582fa02921f1c6150cda48c41f3410b8a720f8c43f88d901561edc085488191862202939c0a101a549c61eb8404a4df0f5c203526d8cb2198413d526787ae499a92fc1d300511e563ed85c10f2a226a3e8d25f0fa149ae359827ea4d3121c8f8c7910fad218e8f88862a4cf19842035265837e07fa931c0f9028549860798142a39f16448e7485d90ba497e475888ea4bb04540878028a4b7089c13f525987ae102a92bc3d70cc2102a92ac1bf0cc207fa929c37d078d49461bd83c2a49f0dfc1e352358c7648d291ec17724794936475885c9173234c45c524b8dda1c62924c58f070a491e3a0875ca48b236441e487391d621ca921c7ab11211e463c888628ff3237c3fc5241a3d2224291fc67d08ad21e644c88788f1f1e3c43b522d82ee48b291ec37d032548ee420888d0fc948e61bd921887c7002400083e30a7220f446c887ea46f204c46a87c8a45b165c91652358012000430a83e5246719b4918c83d11b222aa917c17902fa034a916c38b032548ae40988d511c148a6113827aa44f17c439c5225a3922392911c0a70d264862910c6570e71487e1bd83c0a43b0c6c1aa8282a43707040e1835ea433089c12d5217868e09ea90ac07101a5484e8fd83b68f8f20bc3d5c8df0f8d1e4e41a80e90f261eaa908c3312155483e0e8838104a9483606781aea41703ec0d65209856a481e417881191be2042902c3d907b615d2901c49309f5480614b91ff844e0e041af51fd82de162c0c251fba3d220ba8fcc193031e0e0c08f51f78b161d328fac63107e147ce3ee889d91ae1fa206bc0d7002e036241bc795106d201e3ca88068f031e0444e85ee9007200c3b451f1918a23c2401c8f1118a200a400c8eb100147be0798028a3db05e40d751eb892e137210dc1d7043547a646f88dca3cf01a406951e5905a478e47587d0a3c323cc3ecc8990fb123a647588e8a3bf0f041a28312a3bb0cbc8edc3790781476611391d78702095a8eac5ef1152235c44e51d38772474647488eb1059473e1c38192a39b167c2d18ba4a3970e441b3816f050a0ee40548835030e47263c987cca38f05bc054818701d247163e388df0f4d470e05480ab17fd0ef62cf85c0832305dc0c843bb877a0ccc1dd45c582de15fc1b381848b8705c42d18393033d15362e2854d0b854706191838f0775) (ReplayFast.packedGroup 6 0x128e90284a2918b197c97448c388324cd245ac1772635229e0bb91f8914b0dc48e348a38c824afa450c64526a922661b9931c912f10549c4488d80b64d5a445c3cf266d222603388d6910f03d496e4009836a0022442c741254906160b78184833705c40cd41a182e206820e4c1b50391073e0da81ce838f06d40e341cd836a07320c3c16f030d06260b78188830305bc0c0418382de060a1f4c3cd07d1068e0b881a2833f05c40cf419d82e206720f2c1b703c90ff61e783fc83d306dc0f441e7836e079a41cc3ad24191ec641c87b08fb720e43ed47cf90721f3a3e1c8390f851eb641c87ac8f4322643d0486f9132225a42cc89910dd20ae44c88588f8322643e0422590560892407c82b101d1e76415879c801722340054849911a21223c3c8c50f0d215e462885690a3231442847a9918a1ea23d1c8d50f45213e46a884e9027235440947f591be1fd23d7c8df0f5d1e7e46f879e90ab237c42a482191d62082078c8eb01e1025e4758096902b23ac40a437791860dda342c8b50d0917be45385ee910722942f74829914617ba413c8a10bdd155e4458556904b221c2ab48239112155a410c8830aad1fd6442855686ef20a41bb4341904e0d023dac82306811ece41283408f5f20841a042258fea0892078c7af01e11ec63da80f08f471ecc078479f8f6203c204bc79f012d1e863d180968f0f1e8404b400b8f0e002a404c17710114efe32c8132a6ff01849bf52e78b224b9a994c53b26514d6e033935a913f105c44f42db87ae0b6a0ffc1bf03fd4c5e0de9316a5c31d0c97041cb8c3a072a963c3db258d4b4603392d0a5230f64948529f8b5a4a7a949c3d52525487e1d2921ea5030f54940408387aa020a003c079000d473e0bb91ce81ff05ec07f46f98e861be2119c1c1046511961ec8464831b05dc0c6418f82ee063a0cac177032907860de81e087db0f541f643f387aa0fca348c7450d211d6e3a0875a8eb31d043ac47578e821d5a204c3d708110a8e0e182a2835705e40d541b182f206c20d4c17903511d7e3a0875ea3ef0dd48fb43ef87aa0fba1f5c3d507d54e0632e9380a4ab01ec92a527b87aa49ea9dec355069e0c4a1fcc63f079e4d141fc53a1892e146212fc41b274107ae32081b7273e07aa12cc259068e097a9ddc42b24dd4ee60379258a677106c99d53b78cba49ba9dac119003e02d29d9c06f0a0f19649374319886a0f5c2838318a6230d341a19310a76318b49ba5201875248023e6c7cd0682226441353af854a047a9d6c8910b791fce41587f2a757156c28c53a985f20d7a9d3c28915214e9632b8736a57f06dc13492bea747028406a53a180762074918933aa73f4af4336539d801e03529cdc61526314c9632e9324a7272244434c8df10d14cee1e6861526754c563e383b48ddf0f3c9c944a38dde15d407d84a2a4af01ec92b44d589aa4c521f3c3cd07cd4e66309866ca72f06dc0f55377836e19049bb5355836e4dfc1369354a5eb01dc0df830f25e94e56017815d01114e4e27483fca68306dc9a048778aae21dc46a8886a72319049ab538f813a15d29c6c07524b14e2e30a863b0cd54e263099318a6134c243ce536b8a264daa9c3c7f30bde20ac45353858ca61034937443380f210ca9c1c4c30ae94e061eb80790a2e1022077c06301dd2366329840787ae01bc20347bf8b421efa297c52f1591234e34086be916f236445b48c191a623029acc627099e4d6240fc8eb103e0d029abc1b726ad4dfe322848307f5235e170935a90fb01040474845908a235c43e853889c70f5c3298437080d137e26f855b09c54dc60339370a6fb0dec12a43f187aa0fc2404c595031d1fa640487e8a6f70d1c13c53798bea1cda9bbc2e103d54dd61ea804b07dd4dce16182bb06bd4dc69a9934d25af06dc96b532b8d021a8a219c65307ae10cc995536f85f60d7a9b6c26101a94d369a68848a6d714342ba483d91b220f4959489f80ba4d4a420c8d9113e17ba3c4c78910814da639888c7918e234646b88d0a6cf06dc02d92d78c964b5a9b2c3cd00660f9a9acc3d526b14d8e3d587d2a6c308bc1af52c1a58220f29afc03325654d7632983d70866101a9acc04f26b14d6e0db864d03d54d6621f83f0a6af099c0f4535590924d340f45353879e192427383fca6230eac98848b391661fca193c2e1055a0c9c2015351836e031c0f4534f89a20b2c08f534d911a1fc29a5c6110cd94d2632b873f268f180c36245058a0a14042ba53458cda4d0e95888a8a68309a40f452b3879a187c25883e68a430f5c21592b28a3f147c2b18520a67f01ec933533d892e147299dc4b307cd4ad631884cd256947d61ea91f4a6730bb420148b3905622cc33453378c9213d41fe5335a6320174999c8b1266302243cdc88d0f350c6632e806f08110c5e18b834d06314cbe01f92faa55706d4955532d8e320a6c38e4403836e100a995c50908111fbe008800d02851ee600681448807190403181ea82670f5c20140ef836e03bc0a882e103d604cc3f788c30f710b6e03a840685af0b6c1a282d6a6531634993c5b10bad4c9628384028297052c810815d218d052e0ad8161204d051e0a58019028d4c8e0798118a6431c145a547238b1a15042eb471d8e4617d438e531f8b1e123c3bb85daa63b161c056929b0d3a091c47187fd918a1ff298dc18f01e6)) (q (ReplayFast.packedGroup 6 0x684124c7d10b7d091612483350489551e1b880a9030d55168c48f4d08264672aa1c1ed04f955063448464aa7f0e2c3ad5507892614a425e48e38b0e238ca8355058b2e5412a98c5972a6154ee1b282852a7554f603a8522850318cc0f0427d85020d3c13e529b8af61e3494d553b8446091aa9cc693248d54de2498820aa6b1604a26553383da4ef69de827aaa630e2c0c8552f8d7a09c2a52c221294954662c79518aa5b0e9413d552b900209baa94c223050e2262a93c76d0791549624f80feaa470c741e0552186fe491aa8fc37f0ef60f1aa8ec55b0a3953ee9c088d706252386a7d88e0aa370e842d78768900f09c4403848aa9af0404a6b54ad86e252b438287cf11ce541aa8cc77b248d545e11b82b0aa2b0c0c03b9260a9031bd4a40551386f20f12a88c379297149ae060926a900b2014138550f8f5e205c17748058fb22012a53c58d294d54360f6827aaa171de41e455098c6618bc3af55078d3a161c3a855058716491aa7fc58725351fee12382b510261fea19fc7f9102253fa159c33f046e0acaa81c45b08e554062d885daa9ff091c19f82b4a9fb13442a354fb90d612f2a7cc1f9261d46fe38e91bea9ef1aac353860ca9eb0e543b354f386de1c143a6487990f213eaa6fc38929bd53c60e882d0a9df0a5c16a54ed8c5a0fc2a75c1f3062153a68fd874ea4570dbc915874ca9cf20643ea54df8b1e537aa72c63107dd538e2c88190a9c30a7424d80fe90e31f3c43854df8eee533a0d1c5ad0196068a3a9c1d129ba1d4c12b54dd83a20b4aa6dc37b2971536624b851aa9af1bec16a54d588b6122aa69c10105ad53460398028a99f1ab492351f1a3e2122aa66c3a10ece532e8f081a091e319740994865819616b435e848b10be21943c887f50fb623c40d184f10ed553262d5845b2981531e35e8768a98b040c0c2522ba4560ad2a61c32f079153063b48863091552fe16c835504ad52f61a78256a977045c0c854b9874a0f1aa5bc3a504fd52d62c893dea9671cbc3b354b18522207aa53c5b1294d52bea50846ea95b0dac2c080af02120622a55c58d0bb152a6a508188a94f14ec2ec54a583c609ea403c80710c9528e23994a190ae1f2a43cc87911e5527e32e8406a93b20ac472549b88ca15d2471c8e32933215c23954978f561ef2a4ac32d0781524e1d1832923b5524619683c8a91f134438e548d82461c9418a548b83da09e2a44c5912479521e2c88192a90b01e4938540f815a030c14381a10f0f03a4230c7a90fad0bae311943a85cf03cc023940e847300f4a23923b256504be0da83cf0f321e5c93c889d25624abc9ad83fb07fa08e411b82eb05ce04bc3d9878308c21e1a8f7c07123dd520e32681e8a90303d4151538380e64e0aa3fc4d10f6d51f62da8476800b0014044547b8c8251e630b866aa67701d428352c1805e4e54960933aa7d312dc9f453e789ca0b749f354778c6a10e49ba54758c8219b2a39c641103951c61be83c0a8df00bc20e941ca8b318d4a2c53af8c464ebaa36c5b523d951ae1af94698de20a8aa33c87509ed519602583eca8c7185ca1d54618c6a01441f954258f365092a2fc0330111517630185f30e3d516e07982c7023d516602883f08a07140c27e8574a8af10949ba54518c2a5142a2ac4cf2525514e313843b26e947d602791f4a8a30f9c1f2944f8b02124ca26c4731047215c41153418c8e4d02a23c2ab288d512e03c9274a893188c1f254418ca65102a23c62103995116038936ca88712cca0b5441885e0b6aa1fd39d011d13262648504a87b01a404c936ca87700d411d92aea87300ec15481cca86f018c1709396a86b14249e9543390d62092a14c03d082250a40e654318ab21472a17c5f124dd50b61c09218a8570e948ee5429a4f222ac98c54278cc24eeaa12c8b10bc1508e2c684db0ac6175aa10c03d0c465074154941f90861e2c0e6541d89660f9aa0dc03d0c2e48cc1f3541980860962a0bc623255e48ec1f35415869e096a422c68b09d22112a09d2ab2823185c93f44e380de138aa07c4d1023d503611a932ea75f00f41f381cd094a4ebaa05c81705e5502602d9394a7db22749b6935b003e4fb29b6c64d00ce22749b681e8a70709dc377c65b24c9132e26593828d17019437742338d1608caa03c3a3078550162df87f51121500e117860ca803135c1f94233813608ca9ffc3a7078d4ff626c811ea7f7163c3ab53f98f5617129fbc2fb02914dde0319376a7eb196492c53f38b1a136a9f8c63f07f64d1630a9344a7df22a498c53ed85ba0522088c11101fd4fae37693a4a7d3187c1f353e7a72e4d341fe53e5825a0ff29f1c34306354f862b285daa2571904326912aa7bf0df40c853dd874e06a29edd3430bc14f661d581a8a6370b8498d53d7813a02da338c29901fd19be62681311849178633885e10cdd4f562d981aaa3eb135c8fa53d380de49c29e8c045279f189c1f753cd9c7238ec2ba521d875248729e5c35506354f269189336a78f027494853c5a66e185401d88ab248a0f9a9e1c6130cd14f0631f83faa723017c9c853558c8207a299bc6150cd54cd632c8408a63b22a4334531ba5a24ba69a6935aa5bb1fa40f248df91be4b4295fc62d07dd4a961d48312a41b1df41e451f98756471e2d991ec91d716440c748df90961fcc0f448d78cc2102246ac6530811) (q (ReplayFast.packedGroup 6 0x9ec13f809929a138462c581869c0f139c7ed4df78156061a6f9c4ed0fe937be0e8821e9ba70e3c1428223076a0d0416f826e9187012412981e085ef00cc30a88c30c7e185498c8033115622a492292b107ce14a4ad942f585ee0ce417a41ff8cc249642da81ff08ed370e0188617118536f607a94689b6f016c9aa4da78c2a48cc9af4da1a48a49e49d74d99809e500246cc44311b1365601e862307cd364603592849b1b04a40968b8482db05ec0be816c9b174e7c0f44d839c0238442078e069aff188c01e8d7e80af015c69d95e51b79237e03388de9143019c4504d7fa7d20abca0f4797807a188c957405780ae36f22b9c07325bd0d4600e92d280af37dc00695c70092012c01580571c3215cc1a88d831afe57c41048d8b00ba36446cc815b1b2a02246c68797256239026ccc00d2b8e011c6db4d9181c236426c6cd9d02b64cc43f24d8b81c236626c1c0570d8e38621a8cd831c32015c363800d06a203846c64d839c32015c36a86c71b05237e32688de9b07078c00683511b1535fe00695c700961b5474c84131d5515ce00695c700ae38642b986d526ba011c0258e991b86012cae1805b1c3235fc3cc8797248a22749a08d8328de1b1c7694d838092386431195c49aff4e5475f457380ae003493b8df30ae6015c00695c70092011c0258d7f0412360a6cec6232871360e74c8dc321163a0ca108ebe9aff00349ae4573801a4e1402bc07f1c32572402b840d2762385420c841f1d264b8c006804924cd05b60de80490051015e70a95c900fe38640bb817d02da0f5c02b802b006600c401795db1b0602f46d095ee80af57246ce8d7f2b9205b402b8d9d07ae15ccaed804b1b4d15ceae4816d00ae367470c817b02fa369c9418da121163b1c7368e530c2e15ca6d3d22f1cca36560708d949b4318b4a2b4d9d801a4b8a6bfcd7f1c5a48bc6c54d7fabda386202bc0572b9201fc9718049043115ce02d88a280af05b41eb95c900f6576c0238df701c2015c9178d7e80af015c1eb95db0092198403d861501c215cc6f7863b115622c49e292790f3612cc6e98089245e369a02bc3d72bb60124023807b2b2e36dc02b8e6d1b1703846ce405782ee566c05d82351b16015c07092c11ce1362e6c594431b4136de6db80e11afd38b63658e189bdf4e2c2b94da780ae56f46ce45738ae615a42b0856f245e369a6e9cdd3020e07326ded2e32b91360e71a8dbd0c5e094c0f082c7043905b6ae48e3902da360c01592e29b0705dc0be80b72bb20124023800d046a360c93c80091bdd360e716817b02f21e64423808901c2381c31f83fd09ca48bc0a28d7f029e360a716c17d02f2017402d80571c9e56546cc416d9cd201740bb817d02da00ac05b416d82ee05f405b863f014e05b40bb804b009256bc7328e2d017608d400487dd0fca4ac408583fb07fa0f9422d85a528a138e6ae48e391cd239ec02e92e3005618fc053816d02ee012c0248e651c5a02ec11a80090fba1f94958810b1d6938e62b985690ac215bc0708e392bc2369c97195f1801a48baaf0c63f02ee578497180bb0056012c02482351c6a185cac155e18c7e0174053816d00664e2c45588a9248a4ac475ac3fb07fa11fc23c94509c7305dc75a92e32bc202ec01580491d2608d471c938b24fa0022af7c253211557b63658e6ca6ff18541f2488d8c9a2232720cd8b26fe3902af5c42524f557a6206927aabcf23343854b6ba5c6571a337c26d090619bc5b555e5801a00fcae353d188864f42af1c15d118556ee31895baabc3012c97155df86b20d240bb817d016e02ec0248256abbb104c1fd55db82f605f40df807b005157660bb80baabaf16bc0d055d58b160dd43a755d3a3ca0edaae8c7710e9d573e3fe8832ab9b4c249a555cba4624e62ae4d5c71bee357c06f80e31b0e01a469d55c79bee357c06f922f1b0d56363168045087a0fba9cdc41127355046a08946286a30d641a8958cab8b1b1c72055c39d7e107474c558d84f65632ae0d1f326810a060268280ab7f1394ad955bd80ae01646d080071b05499e9338218ab7710e426683eaab730c0c10f55b78c061ac2adac067114556ce02e83fcab631a1c96455af8c2a185c73280511c5956b631e866cab5713d451d55a98c5a569e21c83eeab4b0abc4e655a380ba56860b08088ab3f17ec358559d8ee2325aacdc42d0a0d566620685e0ab2f05f40bc959584ee036aac9d279101538c618187ee9ba705ec0bc815b029e38c46e9830302850cd62d18334ab23016c9a0558f8fd207a2ac6c17d02f2036aac5c67d08a156263678218ab0f0d9cac2c393076d560e93f8008ab0349e44558668aaff26840558930aafb04a40ce48858b260e14442557b815e061aabcc57b015e061ca50955eaaef07c43315575871e0bbc1db9573903220c2ab8c7450d1a15d2ab7c1c1037e09e2ab6c595014202642ba834b032555ae2bf94c4aad348b40239530aacf04dc09e8028aacb16840b7857f0fe9558e28f8523092e152a140c2cf05015586116827eaabf15eca81555d8d521a94306555b8e1e1c5430648038446031c4015559875616d409f8476aaaf17f42f8871eaaab48b42cb838b0322011c1f992ef0d521d7aaa9c57f2a8d200e143839f0d7a200aaa8c59f2a9f15fcaa3954da4861702aa5c0c503421f442a655498a9a03a43d6889a866b) (ReplayFast.packedGroup 6 0x23a4b05912722d6185c0e49279115619ac31e863b0ec95a1e47388372be23172b14c32b0702074414b82d1022e52cc37d96290e9957ceb058a4715a251442a58cf72be642cab27ccf72be714cc69055d186d20e543b883b9105a23a4a638d189c5b1654af94ad38b5e4a82523d687148e2b4c5d9c3a9044e0e040e8832b03da095c91486c7042d2b4e14b82890702317c58281d106560da416982d10df604048fe87cf11ce1dc48fb4a4787025abc1138e2d15a629145238b55198a34341b3838f03a237dc12b87c50d261aac35391e300ae3afc1d68bb29c5b5abc11383812ba21dc471683690d2658b43a788e511ce472441b964f2d630e3c19183b6aba30da4113838114c2162c0e8920f04ae029c3498e110f9e239cae856afac165a1a5d9cbb30b5e049c0cf56238202588a17ac12d0e5e0bd2b43c77f2d0e34aab56c0c50b5a3a0a966d2cd0e155aae3bf90bead530da43a656a78efe4342b52c73d1c515a8e5b2960717855a8611383850d5a1d7c1648256a38702ec8e18f84ad3f0d9c1b28af4ad3b4c540c04e358d5a38d2b4dc7250d661daab4cc1d104b15a5e0628786ab9f573ca9d5695ac8237dab49d3631bed5a4669087ab242d5a3e0548f84ad1b075c168568b81762d4c68580ab1f095a261b38df6a98f16aca6356878ee242fab42c0c71a315a0e1c995f6abbb577447a5681a67e147ab3fc77f0dc559f6969967ba3c2067aa46d2d3291a067ab3ac7ab051659d2b3cc28b182159de0e282d6aceb20bc1dc5673838658aab35c3952cd549aea8d926b2bad59c69128e10a85b47a43d5858b1c221d3c0538693285959be1a682d0acdb1d14115835eac0f16bcb03566b91b6239c76995dcacd31beca595667978656bc58256659a32031c62e56638b161d3ab30c39d0341597e8f4874eacbb012497d565b82f60a648ff56598b160dd4b2a8184ac6f033cb1b549da9fe5274af75657842e01b410f5655a44a47dab29c0a92b5e54ecb28c7fd0f95587641691e32c39593e58f8df7195559360ee92e4ac97003497d552ba3da0264aff528987224a24111952b1059592669385291a41591e0868113005158765c18cb30b5a5872b22c71905ad58765c1961d0341590e661832315a159063e383b8ac7f47941dc530587064c12b1ed1e5034157be2c3869d2bdd58eeab38476ac730d541a3835928052b36566813114e158de0668028a41711dc9058148ac6b2a8c65f8129170558ce14d86f8ac631f0441a562f97ba0c8c540562d8b0e162c59f562b853200a2b14c5870b06340ab13c50b0899201694f839d100958961b9858b2b5e48943a756238df60b62b10c1ef019e09f2b0fc1912c2e064aa01d21b28060d7ab0eccb3018a2e0ab0dc393071e2e0ab0cc28905162f0ab06c3912c19585e02380b8ac2b064c0c8804725f5584e3a490baac231f1c1dd433b85160ceab07c1d104314a9e95390b0a5534aa497e920eac1b0e3c615560b85123172b04c29b06bd581e06181a0ac0b2d246fb8d02ac07580c62780c516e1580e06180c717455806ae992a0abff11dc8f695fd80e20352afdc04b07e557e600f8148a773115c9dc844cabef03142d681a085730ae41af55f58e16233441455f3822e0652af8c28925114d562ca9354abdf02b4a8155a18d3a5682af6c0ad01d157963a795e1871e484aaeec837076d576e1c981a091331eac6fb433b86d253fc44c88e7067620dc1dc55c587560d7aae1c1d11c6a0b42adec22b0d2151461c19450a97f0e040e894beab5f162caa355a3aaf61b6aad0c0ad048d565e41587feab2b0e0c0c841df8702077cabec22704ad55ee36086c30c19503e1ce940e9cd30e9473442f788220bda6d3c4211b4d55e6320934aaadb05dcab6554b8b3e552aa9fc3712af1546602d95a0a9e7105cad142b386d60acaa14c62328514fc620893f0a9bb18c41f541ff80f607faa6bc6132b59534602e95dc900716ac40154cd8b5255f2a62c5af299952ee1b694c4800b00b400254b387025372a04c4212811505e01e9416a83b00eca0e53f781f24fda9abc05f26ad1ec60b987b08f4705cc3d140f182e603c23cfc1730f3d1e860ba87a0812f05d404b422583720892193c151064d50061b89400a5a716bc96952678736499a708c3751c21512601e9448a907019ca41548b8b0653ca9afc41d26bd4fa601d93e8a8df01ac98654518b2a52ea992c3d72649222e032888aa8870e9c8e348d38906191413588d2907305e441c48c38c5e230a6dec2bf1b7936663188d98a8730dfca8c541f8b2e54fa46bc07b11ad4c5e0289316a8031624abd53af8b124c54abd539f8b120edc3e3957aa70b49ec9d88254a6bb064cab480b8a6ab06440c9809924b94cc60f9806904314b8e08a8194a5a70e843b352c186ea162c3d591e9030a535c8fb52838b0604141ba8184a4ef07b498752678b4e52ca919c36505160ed290bc5852a8d3b4e2d791e311d2067c17287669bef16246fb450d8cba14342044ec78ee616842df4ebf9d6a18343a1829b23fd3ad60f886c324513aae09385c29d3316742bf85be9adf35c46b785748ebb1d740cf4e938686095a741c1a108c203aa73dc5a90252067a736c52b0a9939a690b83c29ccb1de49274e538b661df42ed4e4f8b7e102c3b34e418752522a71cc45b0b02155a71ac355068a38b60e882569c2b)))) (q (q (ReplayFast.packedGroup 6 0x56040e656a3acce34aab42c32f046559de1978ccaa61702a498556678ee2339ab29c49f0ae958be1c181132d195866b178beaac270d941dc53058e2e4c12ae2c7d5291b10140b351ff8df60404a8348798b4e1cbc9338529092604b443c42338e2a08cc3b68c5d1822200c68c42bf8b5e0e848f188e9291909be168863305a908ceae291ff04de507ca8287410e2a0e0c0bb96132a6248b4ab48c5d057e08cc97d835f0756590cb428fe4ac2709bc1c195c50792507c38795050b2e1d0438a81772a6248b4ab4935d05020afc11980170042008c1af955d075e07d4b7f55d187560c4aae2cc5d0e2a0f2466591ff2ba234aa8ffc3c919cd201e1cf80c70d7a16ac22d8806a3970eac8ff4dd3852e5712665d6192ca630ea62ac5a90a525b920b1c7d5080a058a3d9c8f30ed51d4e06194c481cb11840724271905611ca137cb5304de0e14138871502de584c62e8c550eda594cb8783710152088c6658dd3051e472c3af8693048e1ff43a983910f65472e111837102de15dc8e58752aca70a241438bea98ab3174137838504e222143ac869318aa5c3ab09c26f070a09c43bc88850eb21a4cb09965318ab0dc4054828704463154b28d651048d594eb09827104de0e143bc875b0aee1d643498715073e594c3e996f92d45594e38a8bfd01562154a818c04ac2709c413783850ef21d6c2bb87590d26221438a8bc3188a02a462a87cb10ae540c6274c5f827e5b7a137cb531a56162c1378c5f0e2a5864138970f2ca6584c8e54c5f8e2a58641b38c5f2cce1eac4178c5f242f0e543b883b884df05bc38a82a5242e33a461d8beb06ea02a4ad796eb04dd59960388142a42f485c6954ccb86e21f143fb81811996090a6e9c37105a60b540e281011ba5485e62e837902de09c41ba970f01520a1c11195af0f8a1f2c3fe8243038a0b4c147839f103d374eb88818099970404b3b4753851e0a5c40f8397193d09c65a982710e2e1d4c1528c5d2e1e5994054837102de3484137921693ef47ec1dc46b799962ab2138c7530df61c54b8b96cb2e3202a41b8816f054a09bcad78d2a84df0e7c11182870f8a1f2c3d591c91002207c3d487fd105e09c413781bb01ca091c12186bb0d6e016c30e8031039a1f7444e9397052a374c4fb8780ae331c5437d87532d965c5c0638cdd1a361dc4b2a56cb9876317c3b896caae2f2fac6098bc306ce58641c88771077258168fd91f6aa5f0e7c063952e8ea758143a983a706f21de41e15715874e47b25f9c08717e55a462da813f036158165a9970f0df60f243b696551a551d4eb8787530e2e0e7c5d88b532c0e5a443e94c5586e2485cb024753ae1e1c5c62a8b05242e1f148f18b7107421d4ab89c65f0e715956b2a95aeae235944121570f8e2a3042b6ec7cf2db95b2e62f8b052caa599ab2bc55909b5580e3e28a47873e478cb034753ac06575a38aca4707021c542cb87532c1b1ab43af560b8162595c0144753948e0e040e887531c6b1ab4abe40e9818e03a23a9c1d1148e1ab438a95050e8e08d41528753216e421c30e81c90fc222e4350868121621b4485c4753ac16291c38a875315770b2ca984753948e1ab43a94715948e1ab438a81d1070252fcb8596988e2b291c356838103a255f438a47538702074412b834f2d951c563a98e350656583418e8a470e2a1c3c38b81d107025a6412b92eb038208ac00a803f2ab619d410c92c90db61db45a9836715765c363e383b69c6b291c0e883811c6a5a64168970b808e4baa3aec4930b521d72a4bd49702d55c0e2c2970295770d9c55d85852c094bf697e800d25c95c262cb953105961d7a339c6730db953062d594c095770d9cb0281851bee041455d57078c221a8433588b911595c162c283672e0704140c2570180d201b413c475399ce0e04523832f0ea60f02b7fc217042a19dc0474753865e0e041a6834f0ea60f22b7ed4bd07855bee1c081dd2be55be61d383c4adef34840828b52adeb16d409e81b0ade75bbc5d856f187021c543578758addf16bc1d0829706265b7cb3ec725024659f2b66c7790d5a1b6a954c0ab0305291e52396cd25520e9467356ed86ea37dab75c0c719b95ba61ba91fca553291c673832f2d9a0e9c1a7838103a2095c1e486d30dae087c95496031fd55b9e10b86d307914aa603492a8adcb124c3ae567b874216bcb3d951aadc7157caca56e188223d0ab5bc3a12d6d50b61ba942cadbf0a5c18856cd948e5b3467356dd91ce1d42b66c32f2d995b6e05b8254adb311dc03891ecadaf0e0408980b303195b5684b8fe304da42e2b69c71905a55b460358142ad9f19d430656cd948e5b2e1c083c119cd5b2601f808ea5e3030c77a42f5a5e20bd2b63c35f0ae20292b62c6510e715b0e00780d0ad8316a41d09267026259eab5fc38103ba044c1684ccb810e332ab5ec06b02915aee01f8254ad731c943b556b7844e09e491480c10d6653acaeb56b583f609eab59c3a723b95abe206866cad0f01b497b46ef80da1bbab14c04105ad53ae8f0951aa3ff04eca754a478762291c6954bb3875a47fa0efc6ab03bd291e52382270702074412b869317660da4b2183950ee20edc41791e90e9e161c68555f381660952901c5292405291e5238d2aa24f049c1794a478ee25a1c3bf8771072a07441b48a47046a0a94b1496432be60edc206867d105a) (ReplayFast.packedGroup 6 0x5c862f89720af671f5440c9126af63088c1b587aea24f0a441909126af5f111c43e57ad8d7a53523a8c36f0ea15eae2fe9346af530c8415a57a7801e007c08f57a5aa6255a408f57a387164ffabadc0c12eb559f61d481ed074216bc93b967d06255e861be974aaf3f0df49ff579d864a5844a5d557384020952178c291071e5874ab982f0ad275a4cafb556f8042006cab7579b8d665df2bccc38906bd47168e280e8af2f075412c5523814e548abcac1d5042d5b3e33c96ce8e2b0db438a9642af27008400d80d0af23007c00c80d4af1f0c84179578d8d260962a58c39729611ed61b6816f0f695e2e081836d02de1ed415846f18de21c6a91bd23729755e2614887cca9f30db408194f929755e1e02381188def1bdc24f82a2af0b1db4a6d573387425ccabc1c29f06255e060f683a92d6d5dfe36d820504f95df60f6977b875248a2b91c3952e455de6218808eaeef128437c557585220c7caba57758e860a841af5773803e004405b5771803e02da935d1e311d249aa915c7050b06041c915576f86420ac2a4ac3a329295c662d39718ad2b0d9cb4a576d8cfa1b6a5a4c10716915daeb21922529155da6192970d29755d9e0de81bf042d5c862f986c4948b5c84522471582121c52bb2c03f016d4bce09692f2aec70e9cbb0c37b078d1e4e3c983baaebf19f4371575d818a5332badc1230e4a1acc90e575982060602babc0bb1f095d561d29494aea71bb439c57518b12540aba7d23703015d360fd8282ae970e8c19683c2ae930a1c7c257478ca61832b48c3ab2d215d1606388a4aaaf1bb4aab8738ae870e9c732573b8b261c7a3dac8130f695cb63e68180adf307b490e53bd874216bc1d281ed065a5be49de87d90eda23cc1e18345068e0c4cb4d827aae2320b491953bd875207b419696f90fb223cc969951b0e4a1acc9de56f9865a0e842d795d7033e030409196f3ade6390240ac399102a478c177819b03c6030413c56f386aa49daa46d48d0f914ed602393b4a3fb0dd48fe56eb871e48cab6ec27b068e0f028efc1ed074e477a979c39b0e5e4bcc93356c7846e0d02b4fc1f904f10afe8f188e9057e0d549355677844e488c47687d324d547f63d591e923fa0ab48fb564386da16140848184ac3b0e3c1db522386ea162c3d591e9244549ae1d0926aac3317c438d52239c22488c3a755238442096aa7cc7c910260ac2a73c1310b520bcca73819ea617204c3ea4af58c4a1c6a540c3a507851c5691b82b48d6f162c1ba96dd1c2108ce0108013016d069e38a823315021d041c286b7052e0ea40d381770b2e5cea3aac3db07aa13620d3c6b706561c541198a810d6e2bd405d876d07520a5c1c287412616357c90d936106be49dc0f6822d06265bccaac94f9026a11940d382d303ae290cb6341a78e821c5c3aa93eb0946069caa14af58d6e0cac38a823315024c2c05d8f992e7258747c283b319cd1ade35b8a8104661c54b9c96432e211adea9196432df21c5435b876d26163e14673969f05162bd45fe83952e1a37da35bd5232c865be4119972d075a05e454083850e821c54442930b2c3a3e14b758f75058e0aec165835f0eb615648f6847704e64a8c0208ee92cee19f435b5523865e08cc54083852e5a0eb4a9196f90e2a5862b9fccc32e631cbc693572dae622a04b9f922d0e2a4c2c7c2972d2cf22fac5c58b2d193e33545699741a6c65002b9fd7312c862a04b7c87152e235cf4a988597070a42acb888abaae7b59e4673573b86be08b49ae5731865e5cc2b9cc3a51cc95cd696f807500d21142b95c00d023515ce13f857304f55c3e00b800d01713b4e1cd8ed30f895bde2d783a1033d5bbe1c287170b261d7aaebc3a12bad592e116964b01a55baeb7b8ad0950334acb878a812cce1dfcb9590be95030cbc695970f2dde0a2c54096eaaddf5c3c5408cdd19aa5a8ca4e51db851642aa540c23315020eb48ed4a819a562a04195973515021c54b778b6517160a2cb7556ef84660ea40f696a32ddd5cd6a498a8195021c54b9a564fac9e2b42b9bc7c724655cd6608972b2dd52a061978a80ac87590c67356a78fde4ab2b0ec0bb2c334c2c7c34a81ae622a045c18b8b14e21dc419196a695035cc438a8a8117ba327c1b983950516587490b4a81ae625a8c38a8a8106e6586456987d323c647a441694ff2e56485c66a572b8516339ab0cc399155a5cb485592171da620b2540c39917d65864540972b06d25cce1db91e515a55cc611994d386f24b525f9c6fb29a51ade35b972d05162fcab97c62b0d615cb6556828b15015cae3b88beaa3cf09ec13e822d23cd2eb6096812717595ca635980c104f95b1e0149637045a5b1aa7cc13b29f15c9e66e949d19a95c9603b827cae4757743b457218ee227d2b8fc1c1037e09eaa65d51b074216bca65556f81a655bab8ec06925bd5c6e0f8827cae331cbc3b553618e8a4d82b8bc273261d5b9609d813500515a361cc95f685d30e6c2d792d305d2067ab04c7432c115a2e023968cad0b003406a5677a45a1c54152930b1f063e4477496e51f0108ce11996850e2a59dcb45922d26163e12b45c2332d0a5a2c1c287152cee5be42cb95312e230b2c3af96ff8dae42c2b7cc71501755a2e38a82332cee5a2c55dcabb283d4c2e9858c10ad0b1c5411996772d0a5baeb5196aaadcb190430b80312d97)) (q (ReplayFast.packedGroup 6 0x1844abc8d8b11520a1c9588bf1278a4b3ac52c6cf314702ec7c858a188323e42c4fc5cd0a05627631891eab13702ec24780e11f164cec7ae4c318176123c99f8f8b01763e1424786cb0d9e02ec7c884190c7e017435980e131363e4c308866b11524ac49e095b3278a0a2c1438f5d091e09dc9068c30b1373e4c07084190c7e017435986110cd622a495893c12b664f14100989aa78b16945f78aef08b61624a6a816f10be1eac42a87f5255211bc24993c4b1370a2c11e82871ebe4e0c13b832d186162663b994f4b12f0df40c658958c9e196c10c4d8b8c82362ac49c5af073e4a7c35e87d90f656246082948d2e05623e1c985a32531623606297e8b11716cc1d38476b113049c95083212b89621e019861b07cd1f7e11e87dea66700cc31f9333266d144e28988f08bcb1794385588580ce09a49a087e98fd20a32c41c069011d4b3e32692ce839f00f40e75641ac821712bf7d7ef29e962062c684d8b0ff0df4beb572b8ac61752b7ec0192e5548ee1bd96fc87d348ec1f4587d8306490c2de587b86fe1d62c3cc5790b3a541c9c985bcac770e9cb1d5877824e0e6412458758ef61d6ac39c591032947ae2c6853b23d54d8eb749363033d61c6a5d93631cf54bce14892f2b0df194c09948e1a9161c14470586d873e393a8efc32d23bd4aa62c492a8accf1dbcb3354f3806253cab16c57d2c59531e1cf94c6aad70db4ab5577785425ddac33c35900ae1a4c1a4825a825f019c097541b8c82506a9f6c07127d93856b8f8e14867f0dac19f4865874221929d7c371275d53ee03c94faadc705dc16396e305715dd61b39866a28705ecbba44d38b42134c2df5133950614ac606452f8a6a14ba136d14304da44cac35c3730e9961a61b88186862b0d0c18a565f86d2597ac33d70d030d619626682d4b0c74894a7f5861872639eab30c0c32cc1617e03c8408b0bb005c00680b4b0b760042e058598cc21832c2bc5a32a99601e44885c0af9b5f34c038ef501c63d728b2d16522bd606ec0d8fea846308c43484da78c82369a8b2d165202160d6c199834b0ab168494c58359e7660d47a8585380f206aac28c5f108115fbebf788f2b09f02b4471584d803e004405c584b88d63e32c24c0f7023560de0de9836ac9b0e0412b964d04b51d7e2cb875eb08f0e543df5845813e0d7a716c3831c59044624d81108e23021c0b4429b85361c428c3c41f230d374e0bc8dd2a73f0dc49cf58438d5a5bbac20c3db0c1217fc39c8518b07f591c0c8583d84ae012405b583b87b618242ff87390a4560e61b38186b06760cc8c88413234560de0e08256b06b10447a258338832107c8bf521786d2485ac18c69300ad60be1448bba95db60bc576828915d160be145828715f960b66b880e31a9d60ae2cb922d01324d72c08d81107d90fc631383f0ae130e14b8458298e5e3392c13c39513ed216642c8834b04b0e8c1d29254b04715fc2bd8579167560865d58527175d607e1c2955b0ebd393e2d08e4eb0230e0c089804b03195ff6bfe90b0ab6f17d4adb5673870659cc16a82d3037a591a5aed2f50a312b6e0de981095af02ac56b405383ae014a4c8c28b0512264214ccb5d28022b6a088c299022160762fc86070d61567e2f8959eb02f49ecc0b581ba162038478b58198afa15fc2bd8b428e231c44970581789b60b3c26c40d1801e00340684b4d8afa15fc2bc8b4cb02b335c5f69401165d604e1b3836916ad60460df8214b01f1eaca005289850a4a22c06d19b235e10647a555fb8c5a57eac05c34d06860b62c04c04105b1601e07080df1dd16016aef95c6b0073fac7c680dd1e2d60063e8819eac7b495410c42498b4609240cf4adf815a02a456f42c1872658f215cc2c105715ffebf28acf0a4e2b22bfecf8d01c63c5abfdc355068e0b62bfcc5310a6a33c2bfbc07100e65b7abfac0ab15d92e7e2be857b173d5fce2be857b1a1d5fc61438c38ac57486cb15835ea14b09ac13390a4afdf21bc2e0516581c23d2a8a1c26b04ce450a136c26d22c95fb62fe85f10e315b4e0de81c32da527de1b489f72d515fae539853117555b4e30585f92da544968f494fe9f5f3ebc1209124afd3168c1c997e78b821f440d0498f955e14c4671496592ee2594a7f898e9a0f15f42bd85791a0d5f9629585311a3d5f8e2ce84f6afc314ac67255f9802e57e2471c69d06e6238abefc6090bee1c7abc6c593253a1d6a985c29106da040c569930b0561598e1ba87ab23d23844b3180a72f195f7609495c51cf55f6e14897b0ac6b0d7c17c8278959b2b34b1a57b387325ecabecc6330e351f7e04487df255d5f5e2ca8192afab0cb419782a2ad8701a4b61808eafa701c40a25099a1320bb48244badaf925992566cbad159957ce0e995f2afa3165426d57cf860e0cc2be6cf851e1e03747f15685801e5a12be5c00f001a034abe4c01f00320342be3c6f50545539e1cc94e6af5b16ac06397acaf8b164c92357c38b261362a89c32f2a2558ee2da963a902b049c40a567786f60e94b3b52e38b2a0e1c05992e2ae330e6cb8c57c181863a0ab03c39f2c0d2d260818b48857f0ea415f4163873616bc0938163033d5efe1b182b4af7b0d8c1b28bd08ecb191c3258764a70f06dc9c381e6af770da43a75561a45a55a49ae92fb2ac15ee6b8796c8af6f098c17748dd8cba2372bdac1072a0d) (q (ReplayFast.packedGroup 6 0x3bc1ab83530622159c2b6851b0e750c9e74384151d0103be20683191b4a3e84a2c92b5099e03bc7408e51064e377a077c3191b4a133c95a86470cae3e6c1ab835306221cec2728d8f1c92398c6dc80ef1bb1363e7cd88b306960d5c16a8d8f1bca375c6da8e5f02a20ab454d4d8f9c963a2c6c793409bcb019c4448dd92682379a6d2c35706a60c446d284111bba393473f82e11cce39341ad874306a6488413d8e5d1d4536967cd8de49aeb134438c40a591ba0ffc0ec840d041a080c0528f9b1b4a35d46f2ce811ca2377c74a8de526ed35d62088e02864f3ae41938dc0814b23740ec840d0ace15b4052851d27a50296706806f07ae23741ff81d9081a080c021835b0ae2159c1a983570ada06f4acd827b10fa03fc23b802901ae0294a3b8e251aea380c31e8de5913a185498e48dd83b2103446e8de51dbb1424a424de583b2103446e938100d60ffc10682031bca3b7c72b86410a0e3b7276fc41b1c053b7672b8e731d0e3b6476a8e9f05c609a430a88b303cd37966f281d89d630b8c72ec269185923760ec88dd07fd30866108e089cb33ab42088e9a9bcb10346d2c0430c6a0fba6c2cd850822105474f4d859d5e106c74a4c21882a384a46ece09081a104493d8e028c8f18443098c311d96145eac68ee287ff084470b41d98422076428b83ff1d61145e0ec82111f4e22741018e591cee4ac4033948326b64b3c9a0826105ba3ef427293491db90ffe0ec82111f4e22741068e890406396473b83ff1bca1d0c3238da504ce017c9ab81e525ae18e416e85171dbd191e1088203041a076473b83d71f4e22747448e5907fe379402187450ae20d742b3855f037a397476e8c210c8e09a40f38d8505c6237476f4d858c5e1b721ffc74500c650dc17093410c7207947ce8edc83b33e9c958889d041a080c3a2835306ae37e40ec83111dce19049c88fc507fe1d0c2b3856d1bb636140348fc71bd644ac6ef851b00ce1cfc9a086571bcd44ae32e8de108620b6a7e3cde30ace15b439282e326e214740f38ddf04d24fd46f34fc5a72219047e28ddb1b0a3f1c6f582e326b6079c6ef8269086a4cec6f34fc78632377c0339483259e4d0413084e52692379a7e2c6410e8a0ffe0319437267207a49a08e8b1d1e09847d141d984061784455924507fe18e432081d91f350ffe7d38df9113a1d0c1ff8ee7272e0b747de8fc50cba145e28b873e9f8b4ac444e9341272e0b740f482610e761d1427283fd1f893ef61068dfd1f4e227496b8e249dcf080c6fa41d986ae0d4c101820d1dce0c4c1eb80430e8a1d0c2af856d037a3e843068e4d0c66076472f93e91b6a3644079850927f93b9e773938087ff0ffc06c8fbc9f8b3e8c75b4fbd84063ef21ffc20307fe3ef670480671be9363e74080671c950ffe101820d07fe363c6fa4e5d86a608347d483d704221d143a1834b0ace157c0de865926761834218862f0dc60f042eb873c9b1f37f41718e24984301acbbc43ff86ae0d4c101820d06263e9c6fc889d0e8a0d6c1ff82791842363c9c882691f6a36a26c7c7451b1e09ac7da8e5c9843079c6108ee7886239521ffc2031f4e22741ff81e71be90ffe1018df90e8a09841ff8e6104d23b9c7dac6590d890ffe1018df5040608347d38df904d209841ab8353062601ac4688fb507ae1d143a181bd01aa57e427283ff0e62183436286e70c663b927dac203041a0d5c1a9831319453ea621a94349f4f084445485e11c2d3e962f887369f47195c3624fa18e8a1d0c0de83d50c6a18327cec2610d893e6e31f86411ca13b06759958d1d59362e768958d1d8135d66fa8df927223622618c6150c263a925f7c64d26ae47cc3cb4aef86fe61d2030c6cf314630c405d80611dd112060338d8a80c302ec365848f27661204030806931362bbc6ba8fa91f7a1854320866b115201a405d8bef1f1535d630880bb15de35d47c580690c7e19ac4548bef97de4db26bac0bb1f052bbe034989b15de35d47d284111f4535d66ba8f8a9ee31e5cac9828c9aeb190430888b31ae93dae11e92ae9aeb01a4a418261287d2fbe007808e95df3f142088bee80c3120424793b301763e1436786cb0da201845778f6b008a0fbc6ba860f1f8a3ea431f8f669aeb4ecc7b5927b0c2235d47cd912b1ecd3dae7c584111f1135d630893b3047a35d47d286411ecd35d631f8411082a3e246ba8fa71ecf22cc9c84d75808a171c95681ab180e03145b34aef9ed23db47b98411082a3d9c7b5927b2b7617347af87571ee208f4c5340618176123c03086171aea19045f8866b1eda22ac11e927915dd35d630b8fa91f4a08f431f927f15dd018624780611f523db47d08bf124f618547de40618c2201847d28f6917e3017c5f840619eba18440308f8317e3099c6c54481891e4ecc05d8f850d961b449e2820331423e747c0863f0176185c33588ab1152491493c92b115de08f46ba8f6d00c24f041fe847b09022fc401e83e7289e51225f8c06d17df626c7de4aef97de2bbc5f881c9255e1e5c22d858906da00e4a54846e9f3b080c7e38fc51ed23e7411e85e117e222b40638207101a3ed41d9828cb14f1d2460a58a19f161044c5058a5847a3e7ac50d8a1008a3e22c50c06d011d626e022808ea78b01b413b943e986302ec7c28c3101761b3c365848f0d66626c02e98a1314a18fc0708f931f06) (ReplayFast.packedGroup 6 0xd4c2e983c10e79001620c85e101e2025c0028fa10cbe07dc0fa81f11bf2106431f88a9256256cc27288b10f3600b444f8e24805b01740b9802d005e0b9c07082ce85cf0b9c6be888b1ab90b9e173888b1db251dc76641738112056c0aa80e301c205cc16782e79bc651dc6f042cfabf2052406a80f31b0105ce6ad92851ab903c604b80051f42197c20c82011cc63a3c2f088a92562227c7438e8528ee038c6b34005812e08040b980051cc63a3407881d703a20a5607180e11ace4bec6c9400582e6106431f805d000a00cc17b82cf1a6a0b9c0ad829485cf106402e9332859f01743a187410c6603c416782e71b4a1e649228719094a098a173c2f70066106431f805d02b634b414ad39b27e222ac45492452562098c9bf95b30b02124c25e845b0b4a50ca078c7430e825f62002c1731d4a00140b0815b02aa3a7c6df8ddd09a21f9a002c1731d4a106431f805d000a03c4ad94005909621243ce88b1011200149a5802f1ad23a846df82cf118503c627281731d4a025c20c805d01e237741388ea7113e3a7c14a8d690bc222c43cd8089005e36fc16782e6852b1064a12800484e31d0c32f830f0e7d03c62728743111603c475341739c06025c100817308320174102803305ee098c9bf93e909564e2445488b10f36369420c863f00ba4ac41fd845b2b66169427285810c260f3c138829502aa34bc412878f1bf2480c37380e301c2116c41087f510a6223c42f84730b7a535434986b30d021e0451e8a0b091e1b7214acd331d1e38e444587c302cd09c63a180f082e7106431f95ca81e3197c39b40ef809a516a04bcdf5014a34f43148097113a22a4077841913ad03be04b889d115218a432080ef0e861d040b98d5101e219a20b9cd7902e5098e30a841f26c905ce3208c310cd1025e02d8629012e103420f841924f6399c74a93410c8e3a8a092cec91d5a4cec6cf40f18c263b2caf58eb8812f03bc3a187411aa218a46988d7b01e2025c70f40f180b618a46988df901c622a49a093911b6e09847518d971ad2026407893391bba01c4092936d1d2904963a28fb481e33a8c3a28fa31d4d025e02d80ef0c5234c46fc8d7b11621e6c07188ab248a22dc4578c311b6e098c9c88641272e0e5c0db831d079a00cc9bf936527d212d42558da5256605cc1448287012e210414a86e70dfa1c0435080f108be1e0c092879f281503c634284730682216c1bb87cf0305025e07786291a6237e46bd88b10f3600cc45592452566016c6d28c3126ca12ac25a93e926fe0f3407188c91b6e098c9a093910c824e5c0db831d0bd2117413886850d2a206c384829105e64ce40b387bb012e03c43c142f38c5236dc077831d0c82016c9cb839711621e6c6d28291224e0bcc091812d06a61d045da947d1a511a163e087a102ce04943c1427188ba09c43424d7b986251d26bcc7430e823542698cdf900b64d046988ec91a6218a47d080ef0e861d0432b80e31d9a35e4abc94d71b5236ac46197d91af536ae3a187412fb23b8a6d4c6350e8a1d0416481d10d623b8a6bcc6290c82016c9cb8d311f42195c6bc8ecd11524ac439792ce9b3754acbfe4d799f4219647564d5185925f62698c05b268218a49c88fa11b6e098432089d71152038c69886590cae35446cd8ebb1ad64ce404c95fd1bbd35467d086290c824e4402d934113ae22a4458879b01c634c432b92b1272e0b7405292cf1aa235e4a3b872f1af935e69c88ed9305a368c99c8099288a378a6a8d2cf09ca19043459409113e37ac6e58dab00e24a12698d2b10c6a36a46bc947728ae026476a8eb726da1a2c0388de693af178431446478e8a0d6c1a98659267609e4362462981de083c70b40ef81de029410e40ef8cea03ba0eccca306463332077c1bd0c5205d46a88e5d01de02943a2874306a60d5c7d0860d1a623a54728803313ae076473083130c8e3aea730c7431dbd275e3a189d70e6e142c7458eae93af39441a9835706263aec9b382e30fe2275c3cd95191d5e11147564d319a62104c7304e8b82c22492725d2e9259d34c63a18e4d0c9a34c475387370e72139428582dd03b24d6c9a695b29a6334c47264d519c96397407780a5037a35443148eb11f423a2a758cd411a8a0d6c1a983570ca2193c1898d5904f63ac46aa4e8b82ea352c6a087450e8618347458d591d9e076476fc50b0e6d3b3e32680670e861cdc9f387389d173504698c35306ae1c94171831313c505d63a2874307ae5d1a0b9c17302ea34c40db800a9d13195c6aa4e5d9cba39fc7d08e4b0cea3a2272ec0a5043a02946a38e5d1d02104c0de86290cea1d143a1860d1cc319f45074e5d8e8a1d0c0de83d71c963a2431497469c970294332821c9c93190402d88a911622274958879b26b60ff40968da49bcb11ac1f24dd7899a1c626d2c41f28bd363e20c841f1d292826308866891bb3b3c20c8d4e81df029410e867501dd0ffe3b88cc681df06f41ab83530622029410e862901de1d143a18fa10c1a08741eb835706a60c4433e83ff11ba28246ac8ebb08263a9a504c9e305c60bb46ed48dd9a8239442098e4c8c8f0b8c4f143ff8ace15b41eb852306ae0d4c18889d714121cbc7478e6105c237aa0ecc1d91a9e3abc2098e9e83b307646a484171d290766207841d1a9503be3a196c4814b080c10681d9081a0ffc46e80a5293e))))) (q (q (q (ReplayFast.packedGroup 6 0x39726f5c83d209d34be69791589bc316c428d4d31941e09b66988deb04da39f4906426d84da378420a840f07aa4362698c40d092234c26f2c3a728d937866988de51cfa37844fe86d9079137966f28ea69bd737844fe4de7874a4ae26f2c26d083639a2698c26d07ae34c46f2840f08364672698c26d1bce0f5c74a8e011a62084c6f08dea9c030f54369918b0d9a4634698914f1bc20844105908b227208f4c424de19c021db41368e851d1637846f24e8b84da3a2c20a8e851c020f5436c90d89d4f0f5c74ac3d521a53a2e1ea8e8507ae434a742ce010eda09b4207841b07ae37848734e7d842634c2734c3d721cd38061368d3107ae38041098e69081e106c8734e6987ae0f5486c841521a53806700826d07ae43bc1ea840f21c1399e2d98e638b221762700c26d07ae380486183d5081e4302700c3b307aa380420790ac9c030f5c8574de787ae103c8714de587ae0f548be8415231109b68788de71a620f546f28e010422082c10990b304da45b489b91772252398403387dd113a4d04367917884db42cc7318d311c0208446f28de7002a008c1368e67225a44c41d986cf225e621411a823f01723e7a733cde704da019c8598e631c0237941ea8e67232e46e473087dd113a4d0436791ba9ccf42cc7318d311c02084c1088de50766399c11e89fd247626ba733d0b3076609b47318d311c02084c1058de513fa1b3c73491b704d226fa136d0b31cc634c4700820b0422379400e83d5004644ec8919141228e08f473083b30fc2203414682610d9e09b406a8ffa9cc71b647004e61847a1e5a72ec5b30ae9389e2ac81909bcb379436a90fe9c0343fc6f2cde707aa37926f5c3c913f9379e1eb90e49bcb104486b4de384763f324c0c127025a26026c7d833082e108420e91809b07103c20a8f3c9a670f541ed97c29a6334c46998417081e0f547894d7b88363d1a699cd311a660f5c1ea841d21a534ce1eb8f149a630f5c1ea8a05a1ae43942098f1893af168c1cc985a92e312c44af4945896225142c8895e928b25141eb90ef12e212c46c185ff004e00741ec860907b615d42d885b30e6e051489095ab20ad25166988a0f0962360c4a289711b1e35ea4b8ce0d128b12c46988d83091e25145008a05293a26741c391cf12e20d6c0028e290dae095a4b8cd31140a1644699801d07b20f6c6f2857513ae16cc7fc80c512e136ae1ad800504ad360e0bb895e9a630f5c1ea8d3089630f5c1ea84b11b5634c66988de71bc6285c6c14de787ae38242088de11c2d378e6f183d907b637946f385c90b9e15d26f3c3d71bc21f9a6f2c3d907b6172c2e885749bc734c41eb90ef081e285c8844de187ae378487186d921dd37866f084131bca43f479290bf0daa084410586cf222e4254854911b0c36378a6f2cde108261b3436c86d321ee3c5c85890f50422082c30d908b213a378e01e80672b823daa6f0c3d521c21b6486a4ddd820a409a6d1c41f2dc1359e6b396e89b270a5c1c094f09b23618ca004d5b9b525bb20dcc1b903761eba258cd930962290a69ac4ad104112c62588a179a6a382c7068d8f21f912c65078d5b1b4605fc00a8023016e36446ee84b1142d377687885d1221136466c88ddc9bbf0314aeb4ddd802a05fc0118a0f016e356c50bca170156123c7c64d91802a05fc01180b71b4612c46c883d907b635bc7e485cb1f9d356e5078dab0a82356a6edc3ad08ed37661bc8dbf852e0ca49604dab9486364e50e8da31b2622443d591e91c2211acaea4d938b16364a6d4c0ab295d368e6c88d311486162c70887ab1122364e6b885c09b2302ac50e4d319b2234c41ea85cb0ba2380c70092049b230f5486a4d8f8b9e17249024d818f9221ac25d4d7d9ae216fa6bdc3d707aa19f42264d79872a0eda6b8c59f1451359e91295d49ab70f541ed858d1ab6136c6aec6fb020259626adc3d507b662026a8cd61240934d62e98e271a67174c2e385cd1c524812259d6712ba912c625884b32cb134c61ea90e08fbf18743ef4d2fa2ce13d482e42fd85fa4ea2618c059186134b644e92b127ca4e5a618c03102aa0222577c4972cae5362505c37d2971275e2c892df0b66176245dd0b31e3203847f6488b86fa4d521fdc61b07f51f9e3f390f0907b20f482584eb21d920f627484e720a9207626d94e509b9206e30e8f6a8fcf43cc20a90e28f8316342eb47bb807a0f9a3d0c58f15dd1e7e25294608f031a2c6ed473f89ca4fb237ec44124f51a561ba92132ba91a1621593d28c8f10ac93d46358a825182314c8b90d4117a61348db6896b4cfc323445fa56648c440e445d8cb61b121fdc0371bc90dde0ac884485e70b742728d9085cf11e441042cf80ba00bc0ad8088852b1d0c32f83050e7107de6c78d4b08223522052cd4d08323ab204bc8bb0dce579a003c07b2b35001604b8005081a4cfc1674005859e00140528097040208140de866102e618cc0ea81db000e385c0fb82950bc222c43cd8dd100b205546d241f79cc6376402c81550bc24c246d240079c2e00cc0fb80e301c2001c6b692fb1b3d001e0038e1f0bc222ac922935f1ae24bec6d141f79cfa39bc00385e11ce620f445540059c06001404b81bd03ed0b3e0028e0883ef18d470481738e8a1d0c1eb9858814b029469e4005814a001469e40f1899e6192002c005012e081470b402d8696) (ReplayFast.packedGroup 6 0x2686c20904a933b22841be8015004602e4b0f98970ab206b2136c0db11420df413680150046152c22380b92c3e625c2ac81ad002a008c05c801d01a65f32450c59506fa008cb0f4899874239ea2ffd10321ca3fb4450909e8b6f290c2ff86090e7216dc2da904b1132441a2dbc3d7004e00740a1851f0b6d25c6069827c92df120c7f54931a42625c2302d7412bad09b613690f501b6290c30285f70d623fec8d0826d8d2625bc06d8a43017a1b7c3b68779126209b42928a4f143a26bc6b8929a92df19f44b74981924a14c4518496f817a18142fb86e10dba1de4358496d8bfe0f5c013801d0c121ce40a1851f13023dfa4b3c39f0d7a031ca6049319402267434e8a1290ef1e343a7466f800a422c11e8e6e81b7036c3bd876d1cd1036e06d85910046005405b858f1a621734337801d0046536c06a92a68cdf02f430285f71261036e4b385b110ee0f6406d814d8746547a06dc5ff0c121cdc44c9739004e00740a685ff24ca008c06d80bd07ae415487691191fee19bc85349678bb621dca1c86930e8234c42e391f290ef34c443b8a2912ce25164a283d721c5259e05e8e530c0a17dc00e802301b6536c498496384261b824a2cfeb017a120c87b49318d621b7a44cc9e30e5e28ea13ac353078d02f630285ff04ea290c05e88990efa489244cc275148624c444c89449297160c249810711c124c64988a4e92830eac23b493184ea290c05e8591004624a6a6f838b2c3d22663b889fc8963258c4fe40bd896202f413a8a430efa34c42e688778b8e2dac902835306960f1a05ec275148612c43be86050bfe02f4a6d86c4817b21dc25886050bee005401180bd0d6209d4521877d07921b8c10997fc90ef09d452184b10efa18142ff837f25ad13b643b9202896327f40118015016e09d45218d31142e1dc42588275148613b44a58a210152537c4d044ed84ea290c05580ad126112c66988f8d0b9a171c6af8d5084eb1acc258907f1e9e1acc13a84b120fe27a44a0927f0b421efc2e08333113112c613a927f0962463c89344b184ea49fc35985a11e9e1efc2e0896f13d2275444789f32d22493406094d513dd09d630285ff0d8a24a41d3923b09da18142fb973904ea12c436497610d6112c60118015016e0f548dd918d0962252a13ac929074e05e4013801500460df4bcf94710d92259405c961f312e15642af859523da047c13a937292cb0e9c0bc80270c12406c11391b6925348ec2d084ed0d660f5c1ea892921fa382c86a90e31c1a3fec1be86cd224e25948b690f30f7e18541c683a1073e0e6c1e08967090225b411382fd2139468650e895f135e54fc514496f9e9e1efc1d0896e92cb449c4b285c0a31f3fec9844f4f8ee6611a6bacd7505a137ce8c791a108263d3a276c6d10d964c7495a86b309da0e843df49d5872a0e6c4ea49f38d66223c44888e9249a1da43b1833d072a27a44f989ef08b637cc24244ed8b424ba436886cb263a4ad435998470f7e17044f4896f067a0e6c447889113aa23a4926876313de116c24584850fea0304276969113e54cce1bc93fea5d34ccc1bc92e89f3b0de47ce5333a6661b44365931d256a1acc2d087bf0b820e8444887ab143a2624bcf895f12e2500489789aea6674ad4984c6b326114c76893950520fd4c2650e89fd0af6611a974c6d10c0a17fc96bd4b90d894b061bd94bd2ec14ae61cd87be9d633ac4ab552b5a47649fa959c5311cf949fe3b989fca47718142ff86c52e72484a918c5a12241489650586c4a4271dbc52751f380ae48128ddc3d5231a28828dcd41f09a254c28dbd7d506bd465e1c883b8a31b4354c2590f4a3170dc411f8186913322644484965911e224447491e92a36259280dc00506b60d2c12b4977818a5352496d0e321e213a48264929a0fe16843df85c106660e84448892d113225da3aac5950ea924660ad901a922b24a448a8919293a24128c0c369252d45e62bf9120a2ef61848f29584a2db0f5c1ea90d521c6104487949dd86ce62424c0c98113ba04a44b651678afe0d9cc47475d82621d728a7c4191e71451eb818105292d450637d8758a277215c44a51398a56445cc3051378eea5aa2511ca2302522462898d295076d44be1c487590d5a5f14bef49c9815a3e624cad5392a7d24e64e48995280224e2895c57f114944a633e808ea24f15f42bd8a20a247041cc4451218b7a490cab551178fa216f2860c29129f141fe2bf857b129541761ce97c09fb759bc1e14f7fa0ba3f6c06f8f7ea09724942958a3a9ff71de4a8286ad0b2e0e2c011935c9f9f165c1c58fc72a091d661c486ad0eb13f361c494ce9f8f1ab49ae4871ac8621c425e4fc587be408a402c223019620127dec5931f6b1de47d3c6ad2a413e863bc888487b70f541ed97d09f3f0e2c0ca4f9d8652501a76fc3791dbd0b561c282d49f370f541ed87170b2613827b5c4131e353cf627a907e9dcf0f541ed859309b53b8e3a081770b2e48123e3c7c703093b7e14b832905a93b661b496b09dab0a5c19483a306213ac6921854c9d4f535474ad24d0f893a2e392851e9d0b1684c4c4e7d820a61f2205c40b0b75258e3b88a4e9263258ca6f89309a6334c424785dd0eda1ddc734c945149d38062b485d887b3163c3a083d907b638025b5c01d002a2daa432c45b10c925c64b88a4e9cbb16c428c4e0182f2)) (q (ReplayFast.packedGroup 6 0x38a40528df903d6288414a835b06a607dc44f897b143a1b44511c27b1d6e09a45e24a1d800a38ec11e86d71d6525ee3928df9014a38a42b3856d082a25ec4e885d3143927460028e3d047a27424bdce29014a25ec510c34b0dae36aa50ec6d70a922624291806b2d9127466c58d8492f7105439285670ada25ec28c8c0d07ee301a4bdce29014a174c4bd873d065e2f4a4bdca831c52159c2af856d0ba61cf42a48c110a463ac40358af72d9248f244fc00506960d5c7158e51082a104472b8e4d0ba6152c4bd958d141e133c72d82d91cbe36d411e82af17a507ae6fc8295014a227c7048df50e861d040338a170e5e07ac651860f13a20cac38d4a17a7b64b3a44fc005113e350469f8d591a96185c76795b51d11227e0028e251bea227c30b86150c2238dcac68e3e913f382476795b50cae387214ac207052a34f20fbcd4b079e18f40028d3f0c2e06d40fb84151a9e283c36886d71aae35546a986e714121a048ea42959c5202946fc933f040e0a54002889f03ee108420c897b1d5e38ec75d8a0f036a185c31e86d10dae3ae475b8eb30dce08f45048681135a4752509c51919e5227e71480a5052a284c272889f0ba61522509c2951425227e0028df11c4a38247098617113e4d0cad64a13800a37c47128e090c7a51e49a195b2941f1d0c3a086311bad274600286170c26390a052c0a51bf10496892882e814b04940528045257e2742500c58b2ee927f6a31927d28f5274609280a512f60d6c2b3835313a201b403580691caa06c413c8d9f04ce19bc4f7cbbd018a2d624e8c125313602960928981000a27444f7908b1d8602942f088ab24f200240188d4c93e718fca3c49ef800a19bc9d8908b047635b24f4c0051a7e08f46a949d193022742337c66f1d89278e99f821893a34cfc3f04989800a27444c48e3e93a308f411d8d7692f700141ad834b04aa4ec46d541259302385c0928e29000a1d143a0908b1d36188c3648ec913a2278c9c588ab0d6218ac4bd8eca93c7001484586c91d9218ec74d8e59083e353403789e328c65b246b649e3800a422c311958093a300148458e9b007a0d6c1a5823504aa002493c88ab2716396420f8d4d007e26fe037808e935f00146f847e1800a0862092ce031d8a1f84092863d0c823b3414a8e548fc3260476141258c3600141ad834b04ae26bc208841f211619bc6a6803d00121f743f0889d117204942358d6d265e367c9ab82071ca90496337932b040e04949ab8e54935f00144ce908a934f129438e499d8c3600f411e958292f725ec67c4989847e358a4c0ce290db238324bdc03d248a49e43dd87050399257e3188172928b00143a1834b0e820d5c3128d7515e9245602092ac91430d9c2bf9857030d1ee619291768eab125c29d84d88e2304140c14609abe24794b0345f7802a096c12b809924bd13de00a83a9044e0a5c900965b02fa619cb4580292fee5a7a258c355068e0b421edd0491e22053c81043d9802a18bcad8416d802a05b4ae342e780221ee215fc77319ad036ea6391e1253d02f618e82be804f13d487240238516584a00ec5a7092615e42dd888f11d221cc3b3876309ee0cf4173401581b6005400e927f148500766988027003a008c05e83d907b6171c2d880d3028a25144bd8a2320990f6e05e858f0e8200543b69205069260c492340bd8962005600a8a43142e34c200ac01512be02f429283db0eaa26021edc0bd0a4a17dc4c0811707b517de38880bd0bee1824825871b122a3b8c2da88a113a226248f18363105a56124b7d0f712de438a05ec0db017a27f2498c8371db124961ca85a10afa460205ec01512be24940bb80bd149e1d041c58931146215e4763888f113623a441b899d06c60d944e889af134e47044f19201137e531c51449a7851226fc0e88e34933b249405e8a4f126228c42bc8ec7113620dc3a0801512be05dc1ca85a1252e0edc144828b122a0c8c4df89af2402278a05ec3950b4202f42be83691d8e4a5c44d8289051620dc4df89af1db25df44f14931802a257c1ca899d122a27441b183b7106a21bc763857b1439005606d817f134e00544f488910f5627f449889d50b8a24540808f9a802b14944988027002a3b9c6998717023127a62bf8d7c93ab15fc763929512c9269e49289a7020a28c24d3c711130215fc2e287ab112235f24d0d3f91121267608b8f9a92db0d8c19283b692cb0d9c6bc4939aa6253f4a0f491581b624944fe832513a124162af85670bb512c606d84b08e23036c4fe43d781820f5a2dbc3a524510f5e85296d484db16842e040db81b609b41eac37b2929036e06d83d5148614942db891487ab036c5218905242609b449891271ae217044498405111e23a44f18a2924ce531c51d89bf243e249418e826d13c6036c521837b017a0f5c1ea987713120e9c2da979f307648a409189650412081c38886d708a2283a48ac3d70a4a2682482c26d002a3fec356877930f644bc1bd92eb05920f22136c26d12be09b406d89150ef20dfc4b680db148609b448a907f133a16f444887ab2a8e2414abf91211cfa24e47d089a6933b35c4521496d948624942988a312342164ca9c491584da036c4988a4284db3fec13648a19452377c4c4426d84da228406d8a4324260df41eb8027003a0054011899d0172587c48a80d3312e156408f949312da) (q (ReplayFast.packedGroup 6 0x5af400892ac9a97622c5bb94429a930da4a7483b89a8f0d9c054967530d11e362d085790ede1e34a454d418ee625b25c9d507172639ea61fc773187d0f66113827924320f6412a4d3f86ce1f1c4b24d3382021eacb744d3182d658c41db46098ee2182267ad1e30b8533ce1ca83630b161dc4bb44001915622a493c889d255e00049cb4c798b66471c00a847698c70e4cae2819e98ab478c94f4c3f872a393a438c585021221c2610c12918a92e4e43587d491a3511c37387dd11a21cc25c7c41527b64d4a5bbc099008e00525b5d1ed0686064a5acc28b2c22551a57ac58f0b660e2c0c894872ad2471c23b80990029048632b92470d0e048256ec2271d2648a20f5c14f03d5293e03a9270948715e42df4a3b8b624e82518c5a3300216f2514c689144702742324015802a47ba445c0151115288600a963a943b0054c1f4a13802a59ca4f4c015303d274600a962a934f0054bc64989802a591a4c0c0152dc925ee00a960a92bf0054b1b48e1802a500a46ec0152c71234e00a9354918b005470a489f802a3afa43bc0152b611f8600a94f68f770054abd4781802a568a390c0152acd19be00a955c8c7b0054aad4639802a4972306c01525b5179600a929c824300540904537802a1832014c0150051145e1bc8fda896b49bc2fd846487f301bc9dd42ad8c2617949cc42a98c7a4f0a138c2711e2a103c7894271883a105c869425f87ca54d41f34173899e4a2a052c57d0b4221da016ce29014a05cc0168e0c8473160c47041f5808a0fb20b9c97b267e05ca0f5c03100b202220b9c97b04be07ac2b68571000a159c2af93cd03ea05cc11c8725142508e64bd81eb0ada00142b38743118a39120fac00509ca139c2748e4504e237520f5c015014a19bc4bd823902e606fc00287450e860d2c2b383570ada185c156863123ea183416886390cbe19b428c88ab24f207ac63c81cd03ea00e4631872f1b9507ae00a866f0c2e02944bd81730e861d140df8239055a18c430686390cda22bc44088a9256222ac93c8741000a0d5c1a591f505a21c84252856d0ace197c28c86fb04be07ac154935309ce000467a83f90a6e00240f8857d30d630fc46d832791d2531a154ce81055237020f5c1eb1d1d0ab6052866f0c2e25ec12f823902e60c9c3f082ad0c7e4c6402788a911624ac43cd868b1bfa0aaca798de91aae01dc0474327800a0d5c1a580a505a605cc63e425f847205cc33780a5000a15c42b3855f0ada38f474386170a2e3abc98c88ab24f24aac6e291f51dae227ca2381c9006a35bc9d8825e847305cc4bd866f014a08e474f933f000a38f430b87430e823abca149319054a227c455924524f21eec3cb84a50e4218ac12fced1047a39ca11cc17312f619bc0528517135e380c11c8e810c7e185c17b931904be351c45588a91b76230495887808473185c3a185670ada08e425a88dd05ee3ae4469803d0c2e1d0c3a0924524f21eec3cb81cd094a0a94390862b064e3aca46ec6170e82352c6ab942926320a944559245134e1eea25ac4b51c11234e45595ad118a3aea25ad4210472185c3a1855f0e8215b431f942926320a9445588a9248a4ac43dd868b094a23746e488d30e4218ac25a48dd9ba2230607980411b41145e99f897a896b371c6dc8dcb0c7a26720b9c97b0cde27a471480a50cde25ec0b986fb000a184c25a8e3d113e4cfc757863f2b023abc33288dd000a38f40e489d11ce512d60b986fb000a184c2108415267e38ec4608d4b1d5a563475986d11d6e18ec50488ab24f20724193c23d1cd505ce0df84b51d0e0c9c746841b02e618c473f44b592be26040df8989082a106c25a8a1d0a2e28840b98ec11b092886318862b1d41145e76585171d4912d620d8415037e28840b98a230c6212d47724a23896a3a8a510c0150e8a1d0c6c28eb91d6e18c49644a1d93121054002863b267e361475c8e3b23ea3704504927d2555262676b898913d34cfc6c24989802a001471e8617037e1d143a1863123ea18346e286392b024aaa4afc1bf0842106420f8ed71d5e257c74f4981837e353c6ab84150836352c4af8d4892f719bc33280a5000a085a4a2c31f2c39234e38e931309b5230644f84150fc1227e74382ab1dad1f8675c82ab1d0119be70b866f014a19e400a80050e8a1d0c56d860d0caa0852337ce17014a38a4002834b06a60d5c1e0866f05a625143f0466f9c2e38a4052866e8fdb0c8cb99466f8fda005436986d90e861d14b67800506b60d2c12b866f13251fb61a5800506b61d0c2af8741054a2bd415680410da6095c3f680170032587c08c47ed90fa0ab23f0c5670abe1cf436c85d6855b00143f08e331c860ab46d947e1a56e0aac1578dba852b00144c48e2f1aca090473c41f797262b745bb976b171d07ae0028e450552372a052c0a51302385a052c981000a0a54052807f043102960528981052a1f8414a8df906b60d4c25a827b03d601bcb648d6101be36220f5c06f287d02960fb8e251c5202940f58df9052a288444f84150da210444c0874313d21ce439d85f10fda142c46e8d8500d6626a3f6c35b06a609ec2b3856d08ee146c2e986d70e7a0ec44bd8e1d1bea019cc42934113121fb49ba88c12d863a844698d9693d338a405281eb1842174c196873c92f735046aa89e93109227e3688a1d1ca20d6c1a98a2283ef) (ReplayFast.packedGroup 6 0x25ac76c85871373597c41749b38b5635f24d8c1bf132d26a62c397ba93470eb46eb499faf76161c50c49979cf256124c8c3d713a1255e7f982691fc1018e031934122324ce488649478b125dd249ecddd052924be1c585971f8d0b1618f82912f7d02d605a838b0b2e0084b0f825d8d5a60da05acc5f058a004c0de802104ba24cc05a89471b8e3e140de8013004202d46e38f81125e0a2c11e89e5127a54fc4f5492f925e267c4cb85892d121dcc4a6c5a12a99251e0098021016a27d44ab89a905165a3a499c3891c6909760098021016e317c162825d1bd234fc4dc894d0b3e031c4d98933136226441c78773128d25364f589a3129a27641c7857f0ee6351a4dcc9b9018e289269fc25d003600846e380d51eb909760e081bd07121ab412e4c5f8042317c722829498bf1de41bf85971f4e587a516c3a51bb927467f08ff304d23f8a4d2c287018e44aa4a3c57f06ce4a62480c395120124a61b68df692031dccc2a42c58042163c49482c491f30b2c19848f7897e4b1a162c2c529be08cc00980251bd223e447b811912160cc47c39021120202a4056894691f31ddc2c7801b00420d0c92388f9037e004c00d81bd091e1b54047821891f3176c2d98e5491ef537c3a080130382006c01083851ca2274216bc6cb04f90b1611981c1037a0dfc12a829485871c0c37f85ee836706cc4ad82c314960b1447c8e7f037a23dc16b89210646277a16bc1bf037a26946ae8343072a38dc16b4a058bf2004c012860b037a046cb2249a58756317a47cca4b0366256c2fc8013004a182c47c42c5949606cc4ad85f90026009430582c511f31c6c08c91eb1cb223e473f9658858b292c161895b1cfe3802161c31d0366256c2fc8013004a182c73f8a2d12b606cc73f8921063a0e544b28adb105e1eac525831d140a56bc1c082c3058a47ac4d24a33aa3a1752516c71b023247ac51688f91466161469f49f7837e004c00d81bd091e023cac442d78b160d9c1dc82d713ed386e0e081c31c3638741af4e0187023572516ca2d11f259626ddc5611c0121c624988709a670cac6dd42d78df620bc69982d69c6f55bc4c84d5d838606f45f9c2d31aba0b4247bc39506ce162c3b888f6940b0e545024a37871e5cdcad74a0586ce070c0de858b0ee2395cb118d3e91ef395c5f98d3e8367256c1b386010366182c39b8e37072a39fc47b8a4b146e169c502892115b633cc4b286951cae20b430c88e90ed253d4340872b0e4e57d2502c1bf063a281418b4e3792b639fc0de8a4b146e277c933872f11da38dc3d595af135539fe3b88a4a9cfb36acaff4e79905a478c47489d29c2714fc2ee4dcb9b963e4c6e4cdc91c263e0219cce2f067248aa737c291245539ae2be91369cd30a141da4e57ac0a0eda56dc3672e1a5c124e9d5d72e52546a4e5c5b10a7617524a8c0a9030124d62988a4292374724b6348f9926a23e448d4935926a25444e549c18b3e16f2487c5971f3d242e48789c113a60c944854295852a0cbc14a80130036395c8948ada9cbf292c3b78a3e852b0a5472f83a71309397e14a8e5f074a26ea72fce69052a0e8c4ef8295071a27340b88e5e9cd30a541c685af0fa606841d286070c0206fc36283d69cbf0a44bd889aa9cb7168cb304e4d8e5e28da14ace4d0e82607472689ab0026008405c82949caf0cbcbb34e4d8026070400d81c30042395c1bf8dfd1c9a0d7a72bc9ab1cae292c34e8a189cb3292c516c9cd0e0a28b272bc05724360df40098021016a0de42fc80250c1606f496c871b1b8e3dd47ca95a51f01395606992a69ca3004c00d802102ee393605a95c69bbb07040e1837b306e60c41af49098a62377247cc909021223e2722c37b002607040de80212db525460818950940b06fc00d802503860514ae8814884e309c45024e438b66006c01093d508ee0eb406a4e3f870e02e271ec1bf03864a9271dc72f29cd37063978dc09c6f169c3b894f52cc623b2719c3950ee238bea4591fb12d924d608281071269318e2d4812918c538560b885ad1c2938ae2c08e1588b651324e1c36d2ed1243e4e18321063e243a4e1c9090646270a709c23d1f0937f60bb87410716486a6f4cde90026006c6fe808f15b537f633e97669bd3004c0108de9065a02e46fe4e0b8b5e362a6fec9ab13f2264e1458f849203264c4808103125d37c606e8f249bd326ac6f489ab0c0e17e40de86b11b9537a605480ad014e251a6ebc1bf03825d9c363827a9bab056478c4dcb9b92423c11d90b69b93090411f9086928f48b44a34dc792b602a44d54dc593f21dd45254dc185225e3a1ecc3a9044e09fc0bb838706be0a7414f83d9016202cc0144dbb83da4a3243bc27f10ee09e26dccd831e6d36ae13f971f12bd2316002835b1b56095436488c49b6b005c00680b69b675234b744da1874e547a6cfd5d3033d365e2c480ab2ee915562c481050e220f7c3e587c910ae21ac23785550975362e1c982892c7e59826c2c3ad238d35f67538df69af316941fb848c9aef5a5cafb4d75825214ac1244d7181e606426b7c69d1a9135b61d68c789acb116c3d488570f22039c237848700fe0f741fa84529ac7023c7884d5f89760404aca46258c4a492a3e8cddf0fa20ef26acc52b0b7d21960b888649a970df42c894871a9606426aad1ed2db2234a6a8c0a701cd353e2958e989a9b)))) (q (q (ReplayFast.packedGroup 6 0x5242da9293098e4cfc28c443b83d6081c79184191c0107ae27990a6805f00bc85e405da67e429a028c8ab141100be21d910f03d6424c017805121da0174272865b220e10541018a17214d196e32d802e80bb00bc02e865b83d61bf4849405d83d6424c02e94608c8f03540d2984480bb10ec017805121da37d47fb81eb21260834252910f220e105431f90cf06ee178482a88a904064fb48534051805e07ac3239092805f07ac8498df51fee10ec791805d005e43b4af490a71e46443c87d881b0cb6196488c402f9e4643ec21d910f08320174853805b205e07ac8498669005e4454abc88b101c637f2017d02f005e014421d910f2b52578c88346698876443c6fa8ff703d6424c02e90a70cb6446430886cb2229196e02d80511146038c3088f97222a094c97d405d8876443c81781eb212619a488a86110cb6446431d89f321da106402e866b01c622c487d8dfd9f2e1e6ca3b9395220d27ce6fa8ff70cc237f232dc669222a10ec88781eb212637d47fb902f0cb6080486789f321da37f640d90fa93e7106431f95cd059d206e21282da8cd310ec88781eb212619a43cd88b12b3249ea334c1eb2126014481790fb2bd649ecad490ed081a441c02e939483d737d47fb843b221e40bc01c866903d6445440d88ab24f2518c0048f97046a012c97d481b9e46443c40d89f321d9206e08590a7221e198470e8dfd0cc209dc34386c483d73c8c08590a7221e00e40e2881b0fca49e43cd88ab13e643b43308e1d28f207ac31d9055223256e49c14e1d881a0b6a4f9c41913e519a608590a7221e387493c88ab1c5619a48764e2b80e6509a70ed463001250347cb4df59bea03847918e1b887a43ea6fed1190c7651e2334c6170c7e19a26facdf5212610ec887902f0072042c85380df1f2e37f4700d33f21d937f631f861727624454ac0881a9beb038479190fb087a49ea446cdb721d910ee85e90fb28a63e5c21d888d214d10ee21d810b24f6424a224c4492179236610790ce8893112487d488d8416038c79144f3821642f211dc23d2229042e2798f23021643b411d90df11b2443c3208617111a3d9c7fb488d89e63c8c08590ed0476437c022842b05b61f762f883ee847743ec4468ff7007a13cc791810b21da51044fa910f223208ec00487dd24f2227445580632716415420d8fa9220d08ee11a823b265e3e5a446c10b21da13cc791806f01be3e5c01f977921f513ce44684f3221d223644690df0c46016c320841f133a228c88a91190d9643ea446c05b021643b4279910f0c8222349a0939122323fdc99d8db7884a43ea446c0310fd6227493c8df528c6206c20688479f2e4ec488a464d81c23fda279c10b039743b40708ff7025f510487d410b825e042c0e58f23082643ec86f8449a8a607a60718f968397042c206812f0c9a019c0e590df007a43ec10990cf03d21fac93c8d2c83d307a49ab943704c23fdc82a8069273a4ab20e5d3d1025d042e0978067111a3c8c87d810b21be5634a2991151f2e072c42387dc821704bc4468f2321f611241fa84f30216084c867488da1f600c4097888d0fba34b640d86d5222922360338847913a4d043679118825f443c423864d282204ba423d10f0c9a103420c84111e46437c0978045011e518c03487dd1fee22749ab412fa21e3e5c097840d0832104420a8f2321be441c01f808f1b6a5c3ca328595070e133c0c8412f9f2e185c32680671c42211c79180311bea22744468db71fee098404c80d500e24154696812f011137d630b88a90cd5211e30b93ef05e72274a1e93911fed042e179902f1b3a50843ee87e5220e4ac408592cf1b2a1394252854685e7193403388c10fd6211c9cb82f3259d13ce876821320aa188c71090cf11124c6c17087eb1c96491493c84ef09e63654a248e61287638aa6f4d02f118222aa6eec15d02ae40bc5bb90549baf161c22d85569b8f0034938475f87161d7a6c1c011001a0522558c7730ede2ac26aec2271c81170e1b3882d105e478c3d585c302a6061269fd037029e3cca178c36305e11ee61b187b88e2316143884bb382f22eca62fc4171b052bd619092f2941318ec5044a3b8b46503a4e5c58d139528b629d8a3a944b37f457a4a1d86f62a023aac58d0ea9073e31181ce91bb0d3c46e49f588624eca4f5c0051c8d25ee059897a93cb5b64905489f83be227a4ecc3a92c690bc618f82f093a30e0c50e49b18ee2609a4d1c3212615267e1b1957493170dccad04973a8a2604215cc005057123761ad88dc92d70e4c0114957a26216fa12ec38904b908ce36983bf2ecd070e4d581c312d60decc1b89bb037e08cc1d3979312e61b241eb895692e742a41338ff892d7070c4fc8289137523f63a0979884671a4c02b921b037e37d471482690d92386a0e1c1c313f226ac0df85b7145a25cc80d41c3935606fc119831d12d602d44ad8387306e1a4c525899f11b6478c47481c313a6268c47e41c3863a0c940e181bd139a5b4c08b82d092d708cc00981c1037a00840bf896b07025b6a4b5c9cd064a2482119c96b02fe004c0e081bd004208cc1a196da846725ac0bf81bf038209ec0de823304b21b2436590fc92d718042fc81bf0382182c0e1895b02ee0e1cc1b896b04f623844b9c6c91c5125ae05a895b070e60dc34983a9075a25ac4d88369149525ae47e898b12e6) (q (ReplayFast.packedGroup 6 0x390a07cc591002600840c88e3f11d503d62be87751a9103ce24b853b0a3903261d688fc80cb3714522406383aa55f202ec15902aa3c6202dcff91be23e6202cc3690fd900f637086870dc500d629f9326806708740218216805f0c34184835e800f00bc887800721be00cc20890ed081a017430a88b3005e443c00390df0066107c79190fb082243b401a9093217a27d420d9107007a142482a806300b100f6017910f000e437c019841f1e461044876840d27a500d6019840d000e437c017910f082243b420f8f2300de5b247cb90bd005e443c00390df00661044876840d0216429c33080df05b63fda019d0bd21f6016c853803d1e46001c86f806501c23fdc03988ab248a49e40df8e231c4a00cc1fd8e611f2e424c04c92df009203541d6895f25ca02e4139838706be03e407a8e2708ed00ce02d90a7007a3c8c00390df006601940708ff700e600bc88788ab248a4dfc13188a9256206fc01a86151c42445436591190c760324876842d220e507481780e31f2e4b7c5bb81fe81931604a6895b308fe11e424980e32899019601785e1221d016e00390df005e443c30a9475007a3c8c00390df005e443c87d803500ca43b421691070216424c0de805b115222c444e879b272236940718ff71bba3e5a032c03d1e4600bc8878641000e437c03288a91c9222749589055272256cc39f8ff680cb00bc8878641000e4cdc86f403d806a00bc887800721be00f485390fb088e441ca39803521f610c4876802f221e00f48538641217a001c86f88a900ca0bcc01b8f96807b00bc8878035007a18fc876843121f500f601e800721be00bc88786150cd643ec032c00721be00bc8878615115649141f384a511524ac401a84470862441c876845f283a1a2c88e902f20aa230407987b7212500f600390df007a08ea01ac0c9217a22a444e806521da00d4791802f221e03847fb933b05b6446433085e9214d019600390df006a3c8c017910f05ee4e6c88388ab248a098c25280648193001c86f802f221e185498c866d21da0176017910f0c820172032c63f11524ac4ad984e50a8d00d685e802f221e0324876863f006a429c00390df0406081c84990cf00ca4e6ca098de880cb080c849905500ca00bc887863f000e437c4ce803d0c2a38849cd93f1115622a49229279256251246ca946307fa116c24985a504bd032601a805c8123010c047403589e6424c021802f221e190400390df0c2a19ac454889d041a433c9bb92ad20a900be0178f23025e07a4853402f825e429c29c88d9025e429c02d800721be00cc71081cb212600d401787eb0fe249143cd88492a320224883815b02aa40bc82a80f3086651fc876911d259e4b4430f85a507ca4d9422d8581095613b201ac00721be104c048402f825e429c02d800721be00cc017883b10864ac43ce95190112441c0aa803520aa10cc876873f259d00be0178091a1da43eca208034805f072c849812f214e001c86f80331c463894444948326b6415413082dd0122212c3ce9519005e441c817804d01e651fc88e861f26ca129408f82bd059a032401ac0351fed032603886471759024609790a726b60b7ca4188890396424c96792d10122445436391192b2242f2048c5a500b6001c86f8033036e388430d988707ca124c2c0845b012220943cc878f2a3213ea048c45b0b4a41540de800721be0f34710849307c21604412878f09f6507481781eb009a1e0c04880c9002a3fda0f5c4950f6238e20e5c1eb025f001c86f820b1e4642f40978413039504be097902f040a424c1058f230412433c85e81bf01c63e5c155879924f20ab487d42ab81c230c415542ad800e437c1029093217a082c79180331a5904be00390df04163c8c10490cf217a08148498d9d0fca1e6c0708ff7005e04bc876402f88260b3a003c02f1e46001c88782ad0416429a156c007221e00bc79181e9842214e2003c02f1e46386c00340598406429a017c02f0892443a01ac0e1217900be0178007081a07a4853803521da18fc6cc911d21f610e488380592126370c44b816102ae22a48679055256201dc18195bf250901660f48059214d07a629c90bd01c63e5c0de802f03d20b1c46191150c22001c20690bd17e23fdc5bb90552af222a4958864128c2133c883868b111907a60f4866500fe0872155d05516ee3fda0f4c0590cca01fc10f4059a17a00d40df8201219e07a4876863f000e103402c90550556441c3cf83768557001c21c90fa80b300bc5bb864c806b36dc003c02f009e47d488e861300b210ec01a8f2324f6424c018944724f222ac15594ed222a282488c8007263243b403d8506800f108420c910721da001c87d42aba4f6424c02c802f23ea447401a8f230062511c93c88ab0fc6233415584a5099e0ab42109106806b10ec01a823b8406424a01ac65b220e10ec02c802f23ea44743098669005e47d488e82ab288e072401a8f97276208ec85e4669a4f222ac44b8e008cb75154017453989e6424a21dc059063a199493d821680b300bc8fa911d0c26433c02c9093037a516425284cf041a080488390bd1e46429c210805b28ea228c45488af22322274440939101c63fdc7cb933b16ee377441e853880b3433c01784f3214e51541038f23006242f421d802f220e196c82a805902ae038c3ef88468cb703cca8a80770606) (ReplayFast.packedGroup 6 0xf341e989871102248c4ae8e2f0b22273caca95590202278425d88591db123063b6877111670f3452694df135a0a2c3d8895d2372555485648898a4a16bc444876d0ee223044598a2e918305c429283cd07a60f442c088210f8a219c25c86fb149a537ca0f89ad28022572444c9231182149444488c10b5e05c41ca83d307a2234c46c8821105a25b44e748d98e420f342c08587146a1ddca82928121c1234e46088d30b0228ba469c8c10b5e28bc1e883d302e2208443385910a4a0f346af48c18a4a22ce29d8923079628e2345c045137d0f2e2d4868b07966182457c7211419227e0838d30912f003c1f7488d9b8e0fb2445c367064a4c54a5d488991022572412c3ad1b0a209423b4721891e1c82412c591070e473c00081908e431c84412478382ba03b2390c7830a4a15043908881945e248c1e683d30fe316140828d812e091c863f8853f0e4229344c38a3912ba28941d589e1108f1cec39780068fe320942a087f1145e1e0c3b883950a7e14941e683d3079e0f442c18a39124625742d38e2f0b22273caca81010976219c4108e05084e37fa3f8c5410a4a28bc3f88922904b1c8441287830f62286a412c98725ce2572088c323064a261c4ae89cf02222782402c60710ea13e23f8c58b079a0f4c0828d8125051eee2c583cd07a612ec08289228f07123c40289fb149a20943f887830a7e162c0bf816f1472248c2d387ba8fe31fc42d98723145d210e2d5897890771df4bb048258e42261c411c2f312b9206e2d985910bb520164fd8da10fe31c844c347e5814e48f23d8c3cd07a25a242c48da883430f3c1e885ad24d2068239fc5af074239ec29487b08e431cfc390848f0eee17723f1c3cf07a2121a3f0c82308dd1eee1e983d110421f14941895c8f6f123c01a47b18faa1e3c345479f86d256123cec2892d291e661b396928f071df42ee473f8f060e4c51385ad0e7e1f4cafb4783891e1c842ee877d13f51e062c5858712911cfe52681710c0e161c50d4721924614fc2928a390dfb16a4358c68b10f61f6c44c468b87a60f3c09484f88d0f16d4a6c466f86f24b2a336d6a30ee65a8c3b78cea8cd708cc0d841119c5a045c14b8383065658bc16880051ba6026c334825d022119a614b832b2c5e472c0144665865653ba32dc227068a0a7412b9219009200a2326c3a903da09ec4cb8355063a59f2323c59501f2138216ac29705a918f627b854f12cd18e627992431251182e2c3876f04d9181e1e883d30fe918061b181032e1a060211cc531291608e4472855110de24d22fcc38b0b2e55822fbc3692bc25aa22f4c5e906420c8c63a45e995360c7c55745e5992634843828d2a8a73011cbb8811a8a6f16cc12e847689f747342e044f7873e1af43df44f38af609b2276c38b305512561b2890088ff088c143880688f30a1c11195ef2b2e262a22fc4eb09ce417a224c0290232047c05897d688770e1c0c94433a0be4194273906287f70fec2198a5902122aca219c103020e2cd21fdcb0d152e041463b43e180d25b220f2c26700be07921ecc2af259a0732000c00116ed0486000812086ef00046b6430d800231e2184c00107b10bde0008d5485e700046a542df800213da167c0010bed00560008014859b000444542bd800228820bac00102e90ab600089d0855700044f442958002269a12fc001131109760008980847700044bd42338002257a0f4c00111a5072e000889e838300043f041bf80021eea0dec0010f0106de000872083670004337410b800218f207cc0010c7102d600085e480cb000429b4029800200a2012c18d031e0d0c010c55908ed004e35e8804800306cc05a8001002608cc2dc80652d55006eb7f90be8027004c11989f8802708cc2dc806504bd000600081b3037e004c00d81bd147e16442d980250326064407c81b700420864047803503d20cac0854021836608cc05a8001039605dc00d80210cfa084c016921b075a0354c0d40f9837e004c0e0801b037a0084247808f0172086436a8256804b00042d9801303820094010834301f227dc73e40f9836600041c185b30026006c07c818b03d2070e04797fc836f06fc00d81bd042e085433e887c800302d40d98233000251445258985036e0cac0e589f9124201644ef4001836608cc0e58a4b000226144fc839512424b4c47a883712da2732000c1b3046608ec16e85f90c161c6c0e5825d13f20e541b481c3077242fc0008295135500060df90970c9606f48438621036608d41c38001306e0aa436990b48387070c1b98725050a0a541db831d1c7a26ea14ac82f23d253fc50c425d8c0e17e40de90bb2122070c11e82350d62444a11dc9df0c02182c39c8007037e006c012890b02860cc484c42338c02004c012860b052a097411d832d065e1ce4119876d13be001c72f94b5023e529c726423b852a0decc1b81bf037a5b9a119c295046a070c1bd98371bf242fc119893c836706fc0de81b3052a0dec11a98370476070c6fc90bf127a0efc369821684770a541bd823b014e09743b6974b078e0e9c525895b1c221f1449089df130a478c56941b3855627e405a81b2855727e405a80652d56097e14581c2847707040de937d052907ae95091e5238107a600980250e46047a0e5ce7f13f106de2fc80130036182c010871914262812097c57d0779042e00d80250292))) (q (ReplayFast.packedGroup 6 0x17ae2cb84970e2e045c290c53d09b9110e1e983d102e2168ca024429893e04dc086867087970f3c1e8859f090d0b361d6823303510086491802112b900961e983d10b7e0b344478337104100861e581290d62167401284e5004227ec2218a2f130e04b40918a4d13c210a49ec4443879a0f4c1e8857d0eea0da4a0282cd0e4237fc7078151099e36b2214c38b2a6207a403a8428886f0d8c19282cd87a60f444ab833d280900861be8129024600840c885950d1625f2010c129086e16741e683d1004225f44ba85950af648f405385208043048c0948021025a4f7422182cd145d00861be8115008e25f40c983a70041150e1e683d10af614862df913b08dd110e091801900ea01cc214811f1daa276a214c3cd079e10a221bc76d088510a686984cf21c90f2e35883cb12ba10dc3b6842908875e7c4c3443f8ede2932214c437004a1ac44ae876d079a10a4a98843f283e27c48dc84d721ad10fe1e783d30b3a13e443d87c32a6204040b395690eda507c1c583cd07664bbc8564429879e0f4c2ce84f90f1e224c21f8429149910fe3b789fe886f1ac42ce83cf07a613e43c788930b7e15ec50d44298afa1dd42df43cb879e0f4c2ce84f910f61f0c3ed8171079620142bb857b12ba067c1c689e727be04040b3831d28e1108e07c880883430df41d382f6804b1ac401287ad0af2169c25284e50bda0f341e985e70bc617ac1e783d1084606844028867097612e4083814f280a1dbc3b087091196232445c88ab0d3e10dc290840d0cce10fc213842b08523d4221fc4431e8a10fc7a344438882110c8d1452182220f3c2a18521234a3d1402294ec8a4314847aa8f53266a0034a76452180de6144290443782220f341e784370a86464c8bf8f3b00de4cd221bc3cd0bce178c1e7840d0cce1eec8bf8f3b086e46423ddc1110a891eb625284e50e4304441e683cf1c1e38143908dfe8d170e9c01093de804b15e42d383cd07a20094053846f10aa4eb2012c7ad004a1a2c49f47ad8af2169c1e683d3079e0f443b983950b7a50144478891066e21cc434895709f2054425d468b8af2169c1e683d3079e16f44478891113621cc2118869106e13e419e833709760544080890f0d1627fc39fc773076d1a2e3b7868a804b15e42d3873f004a16ec3b6979f12b900962bc85a7079a0f4c1e7888f112221cc43497e309f212ec25c872f0246040408386fb004a24ec76f89368e7f169c39f892b0af20f341e9922d312e2634080876f0f0312ec9c985ba8e43109c2a146fd879e0f4406385bd10ba121a345c6b10b3a1a2c52146b182222902345c58307a60f3c1e8888f113621cc410883709f20cf419b8151076e27ea211c3d307a2169c41041a187a60f3c4594111822228e4472868b0342108c3908a0d109e261c35889228d17068441188e4884704442d385af12aa0bcc4bf41a191ca05bc0888721141a28e449188610b4e1bf44c3988b1b42048c526858b1009044650d88af11ca044429d8525079a0f440d0891d0846213442a868b12a65224053846f08e2161c349943914691a2e1e683d10156162423741a191ca044429283cd07a61604345886d09760404a5a895d0f760682345c8af11ca044429283cd07a2214442b842308de029c055948911f506862c288e5022214941e683d3097612e408286fb0f42249a088c8e5022216c43be8e6282230f34390811103421df488490e1294e020c1f69111008a108479241a18b621dec0888a1b0e420f444a18a111b22266c1bd877d2972280c4b389b6822316c43b68e630eda286c2d88721079a0f440d0944301821deca5381110d1602ac237885b0f5a1f3c0738e11255223d4493468b879a0f3c4a1895311f6021c299868a83431dec08888250fc224ac1d081a10f011f861e683d307a205bc05587e08f031e044a78a2b079a0f446ad48f5810e250c0828a068ef7163c3bd85d8822315dc2ec81110f021dec49f858913cd1e063c089610b12287a472c11113f520161e983cf1009234e3bb888481e716c407941118222286a463c02d0ae9216609992710be200341f7460780f249ba088c11110b2181c2d988c09087231c38548258b5e210a3d8c77112d904460888607872a261c0d08a26822316cc46988590c0e16342ec876d0f62065c1d8872107a60f4447288612ab22094088895d149a27845138ed928a2161c2d5882d066237ec41048258f62245c47d8825124d218651c884f8a5a248a3f1c65d05b5181e2d988d30b1a216439085d90eda239446988590b1a16cc2ec876d144e21641e885ab12ce26f46c280c10fc6217c430884f0846181c2c389268c0f383c30348e587a22844501949d0f62259c4cd8943136e0e1c1d682f691a71c844698a0c86ef0e1c8e780b1032202cc1bb48c18b1e230246cc3ed07d60034a1748d391a621643908923079a0f3c043868b9e32435c34590e491a728bc3908a0d0a66248a0d0c0c5034123063bb85d89167181ca334423879a0f3c0438422911305dc0c88193278e132a43ac5f308c920962d983d10ee252744b38903104a241a42cc5251112230442c853b130e248c2d9839507a60f3c51c85a7108e27841d58477024613e443a887b106e25b44e7945112ba05bc2c48606908f0b7442348818e76001a42cc8590e8e1ddc4594859949a1c842a388c111120e542928587145e) (q (ReplayFast.packedGroup 6 0x1e1e3c395d68eeb519494988ea8ec70e0c4024649812e0bcc67242438b1652ea04bcd27159e34a404b8825048615f40dd8649181a1dd42be80f504da226c41b83950eea15f476c896d18ce5e6cc23464991ca1dd41b4857d18b20e4494c859f1a29090e1218ce4892b1ae43b18649090903d61138387075a05e40ef96092df606fc13f8dab019e033407a965a83770a2c24a40f58abe0ab204bcacf1a52090c41281bb02f21dbc4648097075a03d42be8cf309ee04bc7a7888f1122226c35988e9244620dc742838112ca3b64392831d2a66319a27bcc8703970e040e581d10d4e55f207ac76f19b6232c097956b1142224204bc76f046a13dc472857d2f3a0dd42d083951362249490b964101ea5a54298882d02be186447497232656025c74248e58512316227bc76f0afa30e427b8cda91971eac448860b19a523263b7857d165623245818b45025e3d3c44d86b3106e3b64bbe8b1c91930da42be8289120106ee2be876f119206ec1d688cb2aa2336c468c3951a8d232e3b78be9180633cc0978bcf111e226c47488371d0a3b643928d3317b506ee3b788cb2b5e1eac448882f0f961ff4b1286972caa18643e2885101520dd40b785a1242e24d40dd8c3891971dbc2be8bc109ee300a464c76f16562bcc19d8b3c915f32fc39d9731000d090e1218d268ecf1c7488246ebaf5a218ca6346bb819e07a2121c2431a52209435d86eb044e5e7c1d3947106fa1d9c42797ff0a8a43c436b86d104ae08042db484f86fa165497c92e30322112411981ef1bcd1d9ebcf83a728e25144b7197ff0a8a475c36b90f08dd75e7c3b68d15181a527468446bb969e1dbc35d837b2446224442746bb8ede3454aa88c0c854f0cbc6f742439a521dbc2be8c5909ee34520ddc00311d20a1c1cf8223103e1da43b3824303761bac35d82a72be920966938d29175e22bc41248b386465802457c57d0eea623468a4825904a3392450d42d18e12186450916701be5fa2428c28b2fe120966938851175e2b3c4308a0b0eda209243dd7ff10db1514859486190c234a4a6d876d2cee2d3a430c8610ede2d3c433cc0d1b223422430cb51181e554c3e291e31bbe345a428cbaf10a22ebc62d884d01b6345a42ed60715a630a2428c851111e478cb038c5890a31dbc427c12f1a2921363b78d28904b2ebc9de8d290afa330409389d6904716cc4608777263e24e2402c591290e064402387e5875614dc04c91c68fc3070432d47c38d7a53223ddc3a3065a51c23d6c5971f691e763e987d50f5e2064bdb4781814e243a390c5a10197116c94f80cb0d7a47c237ed7b325411ac61c081d1052e2fca34fc54522111a2e0e896628ccf20bc76c45ed872a0d94a63828523a5155e35e8f4e8a87035c7fc42e9874205c48f188e905d2207a25cc297065659f2236c1bf0ae510fe11383a924025adcb04901b03f607021e9c58b0f8a236c8c595d487a31df450543cd8b120e844a38ed33071000e35885a1079a000c2bf83d307a25594c0343cd80061ac42bf83d107a616840b7882110ce150c3e78557087e286c3b683cd280226b47da87590b261bec517846d097117ae1a78e64887f10fc35845e786fe0a522f1c593016a1d5a2abc6b10ee627ea2a1c0030d6215fc0b783d307a216842ab45218652534a088c3910f39000e0888003148111d61d385b50cce379221bc0871de9062e0c58115004200040f480750d0d0f3e2759182866f16d40db81b0804b26e44b6400392ba000c2368337149a000c21b89230a6a28341c58525079a0f3ca98922d004a029c4c38a2708ea434c20081e9018a3f9a23ac3d309ae1d7c50d86930af63852236c9230a6228ba221c04b25dd0cde0018337086f28e4295892287970c7c2fb43378006248c2988a2f0ede1d1c0889451066e261c2da9559034227843bf89fb06620c8c86843378ede16842be83d307a205c4410888f0b8100962da8497021e0454010956d036e00a42008686804316d424b859502ee06ac8f68b6b036e0d4c9c7400380422574358846d0ede15f451c8003004a110c47f40258afa1dbc2d09559121a00944888de5018216ec447924d0796245a012c39b0b420f4c1e783d1280a393c0128e0f1c0a0b942848dcc800728e42be876f0b420f341e983cf07a2110c00194050b7e0cdc44891e90e9a37fc7078e05084e25cc93d8ded28aa1a2c6d682af12d10cf62ca84970a41000e21b89fb0afa0f4c1e685a10ede16fc44888690972226c41b83d1280a0cf472784a50006179c0128ed911a237fca308dec886f15f43b785a107a60f44a028337014a10dc4f386930afa1a744cc83870a86029c90c89b50dfa27b221bc57d07a60f443b785a1280a0cdc2df889123d21d3444d8837067a393c2f685e70bc610dc76c93690e1511b60108a390d6225742368a4d0ce2261c50d81710b2e16841e683d307a215ec22188210eda214ca8286930fca11d2236ca4d0d62257439089fb072a1dcc08085a102220f341e983cf07a217ac2bd85bb111e2244410885508da1a4c3af8d991d3a3a4474b84d1085a152a2f5c9130d3e153450a889b0bd620dc4b689c68e4354c44ae469f879a0f4c2bc87808bd7125c2ca85eb0e2e5bbc08b8e2d27621382345c5b5079a0f3c6f283a7312e026423b82bd0096435c28490d28ce316d46f283a7245a54c4333c00108ed) (ReplayFast.packedGroup 6 0x18fc9a295b2920354c491695692f4a1254058895b120109b615285b504da54c491697a5092a02c4480c137128509b6683895f06c60e54136890111360a2441b896d151d257e1b1839504da2404448889b051247a441b948b12da2a4a4aec34f2db218324adc5b5075a47b423b81370465250e06a81aa927715e42bd8b969273318431e8d1c9257335c61e87c319bd247631e8c8a9223315c31e8d12920f2eac3828b7a91ff01bc28f48e58ede2ed2464c60d06bd229623b8137114a3792457c705159122961d396d9070e0354a95800f0892625a428c3211cdd210e9718020904b01d40144459904a025c1c28fb50b261a8c35683c50b720dfcbb0834f074a095c12d92fd0d460e141e4854508b2083445d4825870a1a8cbb1479f86da5a4a3cac5a30f2a396a3ccc32d243d1a8e04b877907090f1604b838506fe1de4ba58097070a165c7da923d0ef254c4a0f873b2ad25484c2684ed2e720f14a85934f11fe22bc2ee86cb104a001c48887611fe519fe0fd827c85fb0bf425581bf04f518160f88218892b0064006811e88e308b407c433f815a0cfa22cd7ff1a4d0f1604b8597070a48f49ef83a702ee0dfc3a087791f6a3f3c276970f078a026c9ee835f05f64a121c2c09708b2537c23883850cfe1814145849517f62bcc5b18799180518165c48cdb018a181233fc385012e1164a6f8471117219fc68494df11721a8cb44879f0f891a8e5708827168919fe5c4882719b50e1604b8459070a537c49c438588b2025ca6f84711086025ca6f88b90eee163c68488510d26491c1c286a30cfe0e549d78b4e90a32d3cb4485890f96215c472467f95e629fc5e783950cfd210e6698be9165621442c48843114918166698be9165618145c4485190a2334c5f48b2b1872336c2c4974488e3025c22c94df08e2208c4958baf181a3454684888b815a209a238c09708b21ddca82869329be334c5f480ad19b6116c4458b890b5a03146ef84610fa61f5c03f88550f2211c424383dd07ea104c46448e7864a040cb4e488b944a0eac48e46a38d462b3a41fc3ad144919fe2c4888a88b3349c33f84588e634714b44467f8ee63392314d7ff0d3d116622c8ce511ce0e5444d88371256584c606445999ca025c1c486ad08b2250c13688910f5624ec90c80a730722d3a22ccce5072a239c44791e30e6233941ca85a1012e239c44788e90ed21acc44a87a911222154356875f02ee0e2411a87410e8e241c499822724320eb407a80490c6636ac053827f1d6a0d7c13d82a101820814684871f00ca039c36e857b094a19fc348849108b21034239846f310e186c314883e920f241c62c4955817622e47cc49538e1a1c4c0df85f8929f02cc014478181f21e024a4c4c52211251e0838166928715fc2bd8b3c84530cac0e882970452374a49fd29509e508a625891cb2d7e08a40868028927b4c8c810493b98b234240888b4e927324ac672492787525432428c851124d24de42a95ee92570a2c606492797820a245f4460badda490c30549259b6a4b7a491c3432a5524861ef846e923b327439d9829000d245e3b68a0a910732443828d1e8017002c44149138afa170492094fe9223035c4128ff8921b0e9ca3849078c7a3452412c82516de031c5d048ff98b230345d78a3b1a11239e2798d08919b580cb7648b9917202b40558af291732fec0548b3c908703046c24829865e074428b4827818a1e1a04bcd29012e2b3a3cfd1e3175e0e4c398cbaf2bee3452385c5832f75192604380e6812f19243b880970c92243468446e9891e1c8a351c32519211a662d5972289ef186438588cd105112ae3a1928e887f33040938bae858707448eb40978c921dc43248097058612541b4843f175e1fb46849781120e365c58e443f892a089c0bb8387175e12ac416879f12da241c21f8c908957478c47f83a924d512561c98bae812f0b0c32480970ee20ddc1d68179169e0e542c589c309ee34242d5858b138605bcb4480ab1b2e116c3e287cb0f9e12cc19188e9249a208442b88e70d321254a7a86e908de47dc39884ab10850dde2c8837688f31a8c45c88268587025c23c86488007000c161490b80064e1a413c003104d220e00188829083000c42045ef800617ba414c0031051002e001800a88f3242c6848c591a2a11e4606490d86763032485c90d1a123164b4487cb0f5202ac144890a921b1dc462c95f1105a23a448694c719f5243614495f110661ea448686eb168924368e780a7121703a468a49078646330247dc771067519be1c388048c932b3c324866f19c921761d2837b044e4dbc90f466f9a12025c5a7866f2dda1f148f1885d175e4ef447f48f5943a08242db485dadda1f2c42b80ab074a1df42d9988b02465d84a5c920d01760de418e885d02063dd46d9811d0a4a52aa42ecc872bde2f3a337cd090efa5bb43e291e3249a19bc48388fb10ba23d2483d6ed0f961ff44658c5890bb2174481c37b2e9519beb7687c5249a02ac3be81790b660e9ca21988b2ec202ec6b095ff001e027cafc866f26463dd40818c872f5a306a47fcad31bbe32c247dcb6f2f5a2e8247ad60717812396a818d1491970a1c111898a8aab02ac299855491933324247958a914304149b14649812e192467283d1175e2094aeb87d71a12316468a87912f59209606180c518991186aeb846101cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e321dec06704da608c0e7854f070205e41de822703be0eb4b0481bf0c1e1ab42d085c1112233ac9118b2e87e7280c88841cf87e6153c0e783bd80ce09b4c118cdf077a223c44887ab10aa18f461a8c3715fa27a4619460f844e0e0412b964d2efd0fce2a785b912221dfa0eec38103a20cacb4c970b03b9073ec21865e839300fc97541c7854a08d40e8908d039e07240e390d70c1e00ac1f9468788aa114c36b946104b2012c97541dd8702570a097c4970a3201e499e40678a9e04bcc2184a504da08d42dc80670efe077487e90bf081a1a1c792843d21c2505c0e890948d0f03840718ff9124a3e6232fc5b90efd019e2a7812f3086125c1c0826d0b7205e42da8067044e077c1d69609037e09fc13d964d03821dfc32f86610caa14644a186e080cf153c09798430b721dfc0ee853d0b72610c3bf90fd0b72610c3bf9109081a55642da849709ca218443b868721de4bd48548067259e212c42487f3116224ac2f0911092571b3c88d9341217d21de32e925508621094217975321523c9487091111b4e447a430c51924aa10c44c541dd8b72124487e412f825e2184495412f925615fc2a7838104da16e40bc812f077a22443d59839014e281411383ad2c12077c90c83fd119e1a9c43b8599000a07744b44a0592560d9c2bf812f077a226c41b89df11221eacb448c46825f05e4495854f070209b45038227075a077cb0481bf04fe59343568a05112204bc68e4a0792560d9c1ca8a07140a20ba503c3b905123142502c7ab2d1233fa495c92b04da608cc468ae5125609b4c1183bd112247a42a7838102f2281411383ad03be58240df827f2c9a1a4c35697bb16ad2816495826d0c7a2c1a4fdcb071cb62b924fcd1d12be127c62cf845b090d153e4f8854f04da27ec4fc857f06da0ef444887ab13ce061a4fdc54f19bd27e6136854f165d27c62a78c7493d315fc0b7859f0156116c9548d35017d277e14491968a9f09b42a789df10c315fc43089e9077a22443d59689173927a62bf88611749277e5728b4713d262322a7c54f081a08d44fc874713be27c4aac86d70db21b440a08331219a432486586810c765c1a4fcc5b913f524ae1368b468a9f09b42a789f9165e15fc49549f98a9e27e45c6454f84da281c1c98a050a9e552c5a3454f94120e2450283930b462d1c59b8b13311a0314afb83630a9e1f5c6c587a90f222c1c24383fd082e3542504ca0516ae2d1c2be988c940f09b44fc8ae506ce15fc5d283bd11221eac6fb8b9c940b15fc4304907920e2ed2501c41121dd27fe1a795fe93f71dfc4ef49f98b7212444f849f78b425fba4f9d45904b127c6aac89ba8193089c06449ed8afe27a62bd8b4093cf335c0558b2e93c3012497249dfaab20cc40a090d093b7011495f49d793ae276c2088f6a93b7439c20f8f1493af434c86c84191e2527460bd9652939f096c12c804d0c1927361c38190938f168cbf349bd8186031462549bb82820cc486249b98d1a26b60508464828305042f48ca0828317a44d64139828204e401449b7866243424dacc53018a2dd24d6caa5064a31aa4d5cd0f19062af411c8d04934f0c8c65a499d998e0c8c56a499b98ea33ac3828ce293330e1c0bb835f2cda089c362498d8ab650c24c5c67d2c1d262614b831a930f1b1436d43518e6a1ccc1a84985872a35024c0d5451b46453c8be40b3816202ca335c3ad0cd508e60838238816702cc0db4945844e25124bfd33f267648a24b4c5b5019a25a4119497d8082243a4bdc495273a047a4bcc49d0df125d600f8969893e526a4a2c3872be524e61b18944825f04bc49c494f8162253a1fec6ad243109b62dc96a504da25a41fe945112be1f44a2881771272223c8f18e5b11fa2b0c6289877240232d247ecd130a622b0a1fec8fd0aee10ec05880a7070e06442bd83a112be03e41fe954b19fd0ff62bd854f19fe149402a83a10b4613940628ddf1aee531423094c10fae1c943218791090e0fd420b83fd0a3e212c03b80710fe656447f048fd8fa20e8449c889b106e25d214ec29d11f925d6645896d158525a6136892b0af6335a4afc5790af6341249dc491303524e62798cfe92571f4466f484380de5de2136c26d171a210ca2897eb12763b1c44d883702ee16e4539892b170a24e43a09201127f2dcc31e8ba492731dfc5da8e292be248045b9492b9db247045da828916e624460e8893290872e341ca8b9d127e29cc4b68b7a84db09b400ad5590b6a0e1c0bb84970b2a514497c92e310860bdcab68191089200541a980750aea148c480c4650c0617ec39c426d925655642da826d120210a4b6b895b12be25a449c922d016206dc01481ab00ea01cc03485b9122215e42988c3f0e4a583c33e956292d3256c54889618c7a2b0a4afc95f06d215f41ca85a125321704144889b106e3b64616495f86d215f41ca85a1274e4a62480d5590b6a257c4808c9692bf0cc42dc87470efe434454d832318d509b649595590b720a94198895f12c255a44ad826c92cf1ab43af4961854a0cc43bf90d1064a0c7c553495f854a1d1c3bf871d21a2447c19288ae928714f4248492b928616d41c392e310860bdc4ad892a928716d44a18ceb245a55a4058895b036e11dc0d5892b871a03044954943931e16e427287470efe44242a5840d21fa10b421c8445088e43bc87091111e4a) (ReplayFast.packedGroup 6 0x79649f878d030506de2fa9226830f061c0c1893e830f1e5449f41838fa2314203bd0012292038479840158eda019c1bd801507820d3c1d383a305ca103406b950b0cfa079436b86d104b60b0c12b80a703a601dc03f808b087a111c21882030bfe061c0b981b72eca0b8400f844882e74be44a74077843a019c1bd83c1304a0e9c1d181830a7a01dc0db8db5125501de97c894f239a01dc74581728307341ca3084fb08a6223c29291e3030608e20f2c06706f60f041d380d707460d3411a981b011612a40e882d124c20792254c06706f6542c11a83c1074e035cc0d807f254e029c1d1838d21623fac0f281b72da24be468381870f7e09ac11c42e58962019c00a837b07820e9c06b82350b7212a424881e485c3147c5778725169a061c38741e587460ec485890c51fd641340f2909d304a1bbcb43896f21ee001c13582e51849079613382e10fd20792258c067002a0dec1e083a707465a9c254c067002a0dec1e083a701ae16e449d448383a65aea240c49d0e710f5e0e884b1241d06d624b83bf036a023a0cac195067a253c3789524877f011402084da836b01ac03794d88307396c49f41738306197c2e0888f11d205cc2548b7283071d4c49f4173a5a629a2018d2f50a3500562dc8015030614f42488067002a060c29e83bf036a019c29e832f046a606c103820d07ae1564953981b007e023c00c806f12224f7c0b9803087af019cc0d853d040e1db4016837b076208d4953981b007e023c03789110b2a222485890e3213a621487b4183802a149403383bf065e0cb43b681830ef21b5c683824d04721e3449f424d86f616d46f296d908ee04dcb42860d059d092e10c989524c907267fa90bb01c23c820e1c1072059060e00a8067077e0dec0c185b90a9608d4c0d8207041a10d4220803083075a1406b97910b6a5b64a95860d25865ff205bd2c504a900c68588feb213a422c8718bef21a9005603383bf06f616e400a818300621b5c36c8491090602dc06b968507ad02de80d8497065e0cb41bd8de52f9a577c6da81b7125608640e9824b016e0d7c00f88872f8e51a44c684dc833f08340e482588063019c00a83bf06f6067c01880d730360834103867d081a120c36490b11fd643cc84e908b21ee017c30b88a28307019c3bc8015077e0cbc196876d06f62d340e186d70db21204241868724aa100410c81d30306035cbc885b50499060e6f281828907023410692ea8903019c1df8779038616e424843d7af2216d4b6c824d92ba0b3a0e1c067065e1c744f4840d0cfa00c447f41b78fde36d44c3419f80ce0efc0cf81b5ad0a035c2da96d92a56070a0cfc0151221061ebf588fd018a11820c1c8bb2f9a5fac05385a30f2a1704447889123c61eac4fd818703060ccc1b6819f02a62a1a018c37b0b6a379423b81371b360234106895d036e026412a401580ce0efc197832d06f60ec411a8177049a103433e8481094a165497c80150322064c4a780d700aa10040458453303622ec22186d70da2406c1eb820100ee147cb8986e50906191401880e104d63c6c7908f0d1e3a0a34309863b036a1a0440785ee80633bd47ef8ff11faa055c01887de8c8b3fcc0708f1e89073c3c82390b9215e055c322884487af08d410c824b06be5204003848307ae42845c7909a87af192c1eb958f05190f5e1eb82691fe5120eb6a9097217242bc7f1848311bd120603387ad077e0cbc196876d1a0e27c4368848101ae13ec44791e3140642cc881823904d63fb2501d7eb1bbe23f24f8c067065e1eb438e824d0cfa10341df848111ff035cc0d8207114b42c487c90f3213a3fac3098bf0890316d4452424d80ce0dec0bb83bf065e1db42dc802d13e2165497192f9002a06440c9844901621244033832f065a0dec47f97c72cda0d7c125824d01ae1194c0d936b040e084c3f390b1211643d430e8feb21c642748798267090127c603387ad065e16e424889e88e1f61b411cc2390e1d27a638e90f121f25fe44f0ca9b115f22bc56a48ff81ae606c48a88fe931748e44f08256866f007c0089791066d261ebb8814292d3055477d494380e601a410e414b82963bec788815f1e3121fe0bd887e9257495497b851e9223606c95388959b6a5b22425c57d0af62afa01ec6e1007a1b121fec0c3018e29b211cc54d111e478c1fe85a32542305c6138239185d0ff61fe8b6c8f1b168c88b8e5a8e2b1dbc549470f951e2a1c3c68a9281a35f24068811e8def15b437b835e8cbf15f42bd8c488953168c2e0888f23c64a843e88c2487fb2dd45b4823914d1073e33c979480cf019c3b683fd039e212c35687591f9a5bc444295050e1e15dc15f865f165e338c61e8cdf0b425eb422d885f0f2255943d58895255212a42de43fd80ce1db442583890d5a1d647e695050b26073c488822712660ff402492e51c821c52492cc75165e2e343cf8cde9223073c033876d10961ab4a8282bf122231d461e8b2f171a337c1cf879e9223019c3b686ad2a0a1d647e685932ab21c5243bccd718ea24a459747158df631d46508b2f19c60a440a0871490c3031c0618ba49097019c424c5b90cd91fce14881032f51153e35585f30be2018c4c343bd8842106c79c426d87ea27c20e7c77300cf073c2a783bd110a019c1368b2f19d6182c66b465f837e183a1dec06704da608c1de8cdf0fa2)) (q (ReplayFast.packedGroup 6 0x15f4687494b8b6a252a4bbc57f1681252e33881a11a0d244637d987a848309045ff46ef830e1bba134ca830a62302a0c3c187002a09a45e28c61293a31423e1c3271f3115362a68af90c722f522a6c7ab2dda2bda240caf70c163052193c0ad15ad09a60c38067129625f413483270b6a5c540d080c10f8623f2193c01512ee167c193891084d30df400a854d074e16d4b8a84772ab25854134855b0901153600a854c92fb14944a58015030e15342da80672e2a5a141d3833706fa05dc00a82f72a5657fcb0a9897013e157c08f937328e115362a6888f11d2531c4bbc57b0f2a2d84a948ba69297252c00a818700ce379406087c30de109a68789109213e42cc368826892cb2ed4a7f8b6692bb29d45be8eb115cd09a61349102806300c428c493f94ba500453e418780ce15ec49f8671030d252e2bd8186927f252c00a80670af616842e088910f5621544ae86e5127e258caaf86932a42164c4b29547160d25965748711177d25762bd85a10b82223c47480150176531c4ae8c07050e3eca4b1c0ab015a2ba24aec0ab015a2bc24a5c77900cd24fe5809401177914bebfc852f156924ee0a889a092571dcc4fb4229870e08a23e1c39f0f8523d636988f48e7f0e5439f4601864a18022e1c57f0b8524462bd85c086730c9419c4173870e05ca3f9c36d0fe514de1d58536908f139442348ff8a52252a443c39b110d237e3b989d488b3005422c48c9875234ca462c32f0e3922b61b38e56914b0e4c6cf401d8a4e0072129c52b30f108ee129823a9113106ca0d4887825a3702430c3ad1b5502963b780a485bf0e0416f48458b5244e241cc3892c19203e1918cac8e3f5eac38f480d86d20d9c5a1480382064d8a3f4c3712f111f862d18a310b7a049c4478c5519691f7e15f872119bd1e6606d8cfe8ea70a5405a86c90ebd1c568e08b848e1f15ec2bc8ab68def0c8c4b2464f8af6193a378cc071a3a36445a3465f86462f7a033c65f0ee6019c62386ef8c7a33fa033c65f0dde15ec0dd806717891bbe2bd80670cbe155c2d085c1113620dc60386a787221a9a372ca7728022952353c2852c25155e2bd855681d302b414380e88d0f22443d59814864f0c9c447465f8cbe30cc667806717c60afc401465f99be30f4033847f17d9193e05792b28c970414637440b8816531a231cbb9015a30ca118c4630461191612f890e8bff038c78845e183c20134024890e8bbf00fc4be41db83b618dc2a7c045043114d610686368123085c048821c80ab089c02a444980ae1124c334515a7fe2eb2240d25516b909361d3824c887b1cccbc1403da4f64e1412b401580ce0054a6d803c84d73ad4113820103de233cabe894f2286070201ec26b00ce00541bd83c7074e0d3c1e4803d076208d42dc80d7087a124433e82a7081a23941fe8fe31fe63fbc23685e1115a203435e828c887b258cc0d42a786f61ab415396cc84d700f400a911b217e019c1bd83c7074e0f241d882350a8609ac0708f250426081c88890a90c761fa49ab43fd8186031462843098ede318202dc53500b50be63b7819c854f083c12b425b8902147a125c86118a203145b9403d80ce005401e976301ad08ae2cf94d4833f19e4032419d96ae48c464b405b8ede33e201ec03d0c9e1b1c362822b00ce0dec12b8015087900f600a806706f65d2c00a806706f600f41e494c300b61bbc0cf86cb0d561ab4bd5871b1222103445241838ede2b5202dc067002a0dec01e94c3079212a4359854f0a2a5eac02d97cd1b6a5dcc12581d30232060c7da8195ae761d620c1d81b2f9a606438d818311ca0ff4184852505f20674a2b84de80b70dec2da83a7066e06c4bea813d049600140e988c8807b1acc00a80672f3e016c3d6851503062394bf983fd007a0674184403d93ea196401e405b80ce0054bcf84a90d660dec2dc87ad0a9e016c05893c7054e060c47297f307fa096c24886cb203614540ca83098b4616f43c6888f23c64934950830912ee30920cac2f9033a125c2ca81950ae914569108657268d06562ca84010a2a03e40ca425b8dc600f41299894830724fcbf987950305016e359980300b61b2c47297f32036096c2d18355069e266432c865707fa06743c685bd111e478c9508ddf184906762d185250a3e048c23680c5033a1f5c3c894d509f71dbc687446d8ede34721fec8e50b461c5455e83fd1cb61f5c3c894d515850c262d18308887b083c1e443099cb64a8461142f98ede2b54172c5311a4901560fc82e502da0d7a00ac067002a1e6402a42ed8bbe379c17c84fa8573379c0fc830880ab019c00a84a9074a089c1bd921f087a015415c960903be11b44674055a43e0e94113826106f60ec411a85ff2f964aec462835f09625f1c0038645040216dc36486d1059e42c4826909d00aa0a3417692dc8c8b089c467957d0d9215ca2ffc22706f6177c6f386c90402095a2ccc5b70ae655ca21ec01500ce12a41d291dd2e7216d41d28477026e3794066895b1072487c113837b076216e437b8945059e074c75a86c90d4e070446785b708ca1d0c23a804b0aea0d7c2cc946909be14f421e45ef844e0dec4c544fb874a089c1bd835f0d92406a258c07124c512a602b95c908931a4caef443d844e098411a82012afa1b5c9c290b121163dc486a42e5853e07ec3f042e18afe4aca11cc15520ed) (q (ReplayFast.packedGroup 6 0xa62170c37f2802193c3e48d13102654fc349987b2e960cbc37d8cbb0fe6323a02dc76d2f3e1dbc2d080150eda16d42bd8d1d16ae1bbc22d953f2802193c34987c50f961eac69288e9249a224424b85bd0a4a016c33e8d650db603043599691090a331c1fa839b2d721462134c015052a02fc3b6979f0ede10a4051857b181609a41704429802a305214cc321128d02fe2bd82990376005405f8a82853302fc5578013052a02fc00a8a83053219c4561859f09150a66214859f2e720a62214c57b129a24fa136c28f038a53e205fc57b017e3d3c35984ad085200540098295075a17e20d8c5b50362148c060826c885302fc2bd81bb017e15ec0098295002a12b438a857b09e6226c41b81bb130a5a440668bd3085219a2256c0bf002a283439f4481aabe337a172c6c9055502fe24082950026283405f86710af600541d68ca125721acc2fc40bf802a16d425e85a1122633ac2bd85a10b82224c202889110aa223c48985b5075a5c540d094710182256c23b82e51a4a0c7468e812308b6059c05681012a92557c05f9897047a12b40248ded104112f65f6857b0b4217044498405075a0684a38847704d20c740918167285612f40838bd2897b349425e8bcc8903120400a80130af65ce44984481802a16842bd85c111221eac240891328022d5a322c9b913d21192085c38b2d22033c066813f0b6a0eb40bc8429052e07e4322825f131219ac9b080490e6a042c16c4a0daab20a52051c7790e8216d40bc85930146548435289748e7f15ec50683650af616842e0889111361eac41b94010e7e0c8c5904a0d8b42170444d883715ee1bdc5ef4931929a605238ac5a10b82226c60a893117bd0a5614a871514e528262e088910f56249238ac715052a004c503c773155e2816b9c8182924b2a0ca008a628e2b0a5438a80150b4615ec2e0889b106e2a0c4b58aae8e2b0a540099739002a168c2bd8a8312261f44562448b92262b5214cc57b0b82244c448980f14c90a5614a82991222004c14a834105310a560098299091616e400a86f10cda168c3b6857b0ee60e8414a8885131e338c518864f0246049c5978ca109da2aecb79429580260a6424585b90cda1db400a87150716541491684ed2ad254c4352984d023e0a54487c6c32e351c561d082990ee6122c49246f18ee62fb2245c0132e72122a05ac3a5016a1bc43618675043209f413d8069265e08b407c890e8917004c14c876d002a28141be8a81140e168c3b78cc725421f5c3c8832f09161d8438a8d1c940f1db4bd04a05874a1db42bd94b907920d1c1bc831d065a1dbc5ab8c97198e0a9c14888150f89280e3b78c148f0704747ba4715818a08aa14cc4f3053200540098891113647a441b8783140625942768597071648b4b0f809b1c822e3438a828b16cd280e0098783112247a4b9c801512c9252e1d492ca8f07223c8f185a3254223a400996f72bae546c969812301821acc3928ddf2df232d2378c77903e2179a184c0ad15d50a662798015002622443d583090de20a64b448ae48de35ce44a584808613005400986f10f060c22378c88f0026478c1d09739002a57dc37849fb96b6244c5c349e9845e09ea4e9c1ed27963902332c00500a907e63a0817707160ea414b835f045a4d840fd81f90216097c33245c386ce274c2e195850f8a056467a49d38b8a0d9c2e1815f2b09252ea008ae48613168c447830923c62cbc7558b2092231dcc5c648038eda200c442886b8ee62fb4597864f19c5200e3b98b2f22f231d23c1c88f0e3f23a48f181ed13a51546368827c897b0dbc052869d18150d06b9c88e48613223c44891e30f564a84a008bde85931db4a8842b38ef23e72153d4bb28022f4a0c3c1270732200a033c77906fe1d643568fbd04ae18cc164871f054d004e0098c470af6061c009806706121db400a837f15222f142d08551160e19c4a0f8b730df60e841598c1f1f42315c2988a31024e12f2159c3a102e202b41b5974b185a2b4c093829106421f4c3eb87d914620d0440887a905661e0c15a455186fe500432787c918ae204c4428593183e1d6c37d974b0fe630b225ed74b1859004e009857b002a2ffc03389ed129611ce143857b13d10b8657b80ab020a0b8438885530aa21f2c3e4885710d611cc25e8693122127de1bf974a93e35004057965093ab048c9b1448b992e1bf4663401393aa0054245806717fe004c5ce86711682269467f4013850e004a3e6c16f2a8e0dc43e649e9973a004e0098cfe93ab122c27d8186934311fc52e499594fa032c53347e984461fa4a00448b830e1db4033848b2f3e122c0c3876f130e019a4c5c39f2fb5261e4c387ad13162d9c23f8ba4931728ec3908c06930f168468e80cb176923f623f8ac281470dfc3a085b5074e05e424b8fa10b26491c3ad85750d4a119405080a32d2251aa377c0ad01562bda245c1870ede1db403386ef091629cc3908ac28ddf019c0c3876d0ede122c37787e089171684ba197631bca34745ab8c150182116c35e94011d2a122a3f0c5a10eda23945728ba50fc25fac5d591790c9e0b845bd8b67014e1ab4b4c47e186fe3ef42c9899516cd1bbe1cf81870b421dbc3b6806702e21c8468e8b470dde23f48bc87e11f3a322a377c37f1f423ef46458c072ad60db411191c906820a44ba58cb4830f061c3778c4692fb) (ReplayFast.packedGroup 6 0x1eacb44801307620e142bd892b0e5e1c940dd812b00362bac4648ae909e622443d596890af606ec2ab8af0803700741d884f311221eacb448013070a15ec495872f164200741d884f311221eacb448013070a15ec422812b052e006c0ff874115ca2ecc583401b8512006c0ee42b98aae301a14ccb2105ee32ea131c74124020b7c2b096a084570814946412b803a13cc44d8837130a15ec0dd822b17a613cc44d8837130a004c1d883850af624ac3978c6b0d5a13cc44d8837130a22443d596890af6004c1d88385108a1684589875f02562dea115c01d03ff004c0e3c3b104c60e12085c8850d3d00760e3801302160e141e084f3111e2244474885524ce0ae414c8741045607fc1e985a317da02b466f857b2a06007434996ef19350f4e1c18dd3045a0a5c195962f04ba49da0ffc10b00260e1429585a103fd0ae6009810b070a0f040e385a104c608ac15c8c7509e6224443488550af60eb45f680ad19be540c349875f0df65ed44a98ce2845715ec009822a84c714ac2dc877f04c50f060e3810b0b4215ec00983850a561a1c2df405580aa12ac35581c1037e5ad2194c87f023d015611383ab070e05dc90c8257203602c402a835f04f2033c32d42b98a5607fe61e840b19bd071e009810b070a13cc44788e924ce071c2d0829912ce3284009857b04560e14095c5971f9a1ab41c3852b0af6004c2dc922d2ad254c40588443098a097486b8e0f21e24404859904f08ce501436886d90922186c09584ef220643fc20688a321ca07fc84f4299821616e43bf8013070a14ac2dc8262838f004c08583850af6168429585b90b7e22443d5823504c61dfc3a386ad10ee610c2a290f122021b4436c910321fe1a0430886a1117a1e2c0e34263a21243f42a48545085a10e42238445081a129487790e11e4a444431f93c904c508ae2568384833b1c94464410b8216004c1e2852b033a16e43bc941f03cb2524a98419d80260f140ce857b0b4214ac2df888f11d2499c0f287bb198d079648987bb17bd067600983c50a5616e40ce81e5243e536c1d3837d01ea213c2a290f10da209ac2db41e580260f142bd85a10a5616fc44788e924ce1eec14c419d80260f142bd85a10a5616fc44788e924ce0b840ce8b850a42089c1d2889123d2223c926837d0af62ed45bd836f0e9e1a4c91c901b04ae02c415c8055018216dc359822b174906762bd83c50a560792085c10b0852067419480bb0ef2272457b43298af6168429585bf111e23a4933954f17be14ac2bd85a10b7e553c44882f70f564aa4080863906fe2f4c60583290b850bde43487ab0a5615ec24981050e225594176c4690975042e214857b0b4214ac2df888f11d2499c0ce801302160f4c214819d29261684295857b0b7e22442a6929b16ad042e2bd85a10a5616fc44788e924ce182caa7810b17c10b5638b82d4833b10a42d0852b0af616ec44788e924ce0bdc1d38e65033a2c843058cc6833b0bdc1d3837b078e0f04732842902f2524c0ce822705da17bc35586d71c1a0bf20cec52b0af614c4305819c8a63168429585bb111e23a42988b068853004c32742f78b4215ec009864f0a560b842df888f112223a48f482f701761f0c93385a10ef210a44fd42f78026193c2bd85a10a5616fc44788e924ce22443d582e10cd20bdc055860b0e222e1c7de8b808cd30e8ca498e6512ba182c572464f8d4611644aa45c38e2e53ba2d1d8291941102e2bd840a8b3f36345c2872f210114c6a638b46897b55a49839530895b0b845c64429874639944b243d39646244c57542f785c2499c56c42e1874235d2153cc3d298e337a14ccc2d298e32d2085c57b0216353c44887ab28020a9cc0a8dd91829042e4338d28817f2dcc35e8ba48027004c05f405b905a0f4cb0940138146016c15f8299095a0e2c02d82e10216203c21485b500260eb400a8cad17fe5bac2d0883510de24d417b8d04821710a4170829900b6004c2569691019e0334060801502162ffc64181bb05160c944af87810f2512b600a82e100b6343c5ff857d037510a600a82e100b610a4245cbff06ca2e7465685a3090b0e4c459442985c2016c0098b9d0e3e20b44c284b919050b86051805b19ad0a6602d8b4100b6028c15f805b002a0b8414c84292ab215fc4078b5917fd10a600a8b5f2aa22e52170c0a3002a016c5f182bf164a5544667429986ce15fc2d183930b8616fc4ab893b04910a5644887ab036102fe02d8abc8147028c009805b0ede5ce468740a38b42028c14a979f017d0a5605180131416004c05197393032005405d8f99217e016c5ce80df0742271a0d8cb412976320a051c0a30b6a1de40d881a100b6004ca1589aa84d329ecaa78a5a8363168405fc01500b62ffcaa78b408147168402d877919fe028c44791e3017e377c5cf40bf8fa22e72051c97d0b81016e05f805b01461dcc55740a380b602fc502801280b706c40098295017e016c05180ad0b421dcc3b685b5075a15ec66f82692a0a0e2c349955f10aa22442de82f7131d09a62d08015017e1db414a80bb10d65564442814106623e1a0d8c05b002a1bc405f40a380b6212405f405b84d20a5405f876d00260eb42d0805b01460dfc1e1979f0af60b845a38b4b015a14c42de888f1122224c9268855080a540c349952130f65d2c197855b2aae2c8458981b10246)))) (q (q (ReplayFast.packedGroup 6 0x375a174d4df15a9024e56882e9012511ce2c58d4685d32af41748aae88d30d1c116961e88cf123cbaf4333af96620a174ca8305d223ec56a42e995060ba405d825313250bc6b498ac285d320fc53980ad0516209c5614133866604ca05ed4010f8a0e5405e939e850b0a4471d422b8366491a112c65504f9024e5688abd1522024c53c847f1551024e11280930ee21bac53e4225845623f4112422b84562a0c2d9859102ee088c14282f11cce0ba43a088231f9e48b4276809d0a0a06aa178c28504461ddc174422b8456299cb0387d70f225eb453e422b84460a14115880714d908ae1b2822b015a0a1411182e92a0a1a4ca9d8a470fed0ba64038ac484571db43bb8e0b14e908961298a7d14a60a2439840938ee208aa001c77106d2098418f8939132e20b40f191e305d20bc4aeb80930e5a0894001422b8b0e08aa221d5dd29e910a61298f9888171bac56143d9a31246bc20e8f4c87830e2435780628683211c5524333949e0b4a14ec22707520a7217cd8351b1e36e2170ca571556042454a42d38cb24cfc13e4299a4d629ca129c0ad0156294a115c285072235ba0f2d2e301f2538401441b18c420f62085c12d02522dfa05ad84d2e1e051200ec01d161e041c59d401d8206041463f401b803a257c08581b1016a006c11580131a120b84a288c83130a20d44378e6c816b042c0d8838b003a15dc00d81e50eda0afc4af875b1f9a22145ff871308e6178405a8c4683cb004c00d8d090a5615dc2dc895f03ca335c12982b93086122a129cb9d0f72320a0f2c38b0ef207943ad41b1803a15f400d8d0e803b06c4085801d0036094c115c22b057d094e129852b00360f045ce41b1803a006c27d401d821606c41c5801b05320b4c129852b066630fc448889b0e4a1cbc4348837195a0ae468288c9003a311c3538bfe85a70a6400d80131a120ccc44d8837130a320a14cc01b00263424169829885c3006c169ccd704571de4bd141b18362042c00d8013072a16841d885b90efe342429582e1066630fc269889111361c9439786b323d220dc5ce8d0f195a26141b48e6b2f760eac64189570df61a4c1c18297063a1b6c11582d285ab23bc3c792028363042c0d8801b00263424199888f11d2335c9339493195906c6009801b1a120ccc44788e924ce32b400d80131a120b845ce8333111e23a40d883ab02ee335c4d5837d0b2a61fc0d096152c3e159c67f81a9013618f40178279188d06c602a8c47298e33fa085c01b12ee042c1d8801b057e006c5a080130036042c17c8d090a560ccc44887ab0b8a04041b3889b106e5ac4b8288df063a06c465682d51a090be65a08d09101a0ccc44d88372d6222443d594bb2e0a47a42958395187e134c393872b0682237c18e8d0f195a0be43a682972cd22ffa1a0c9c5190a02943a6868109ed0be61ca85a1252e3b1c05288910f56462a085c01b12ee042c17c801b057e006cba184fa852b02a45eb410b8036094c14a834119ae004c2dc852b02150d0614a8cd716820ccc448888f11d2499c1bc8d0f1b7e32b214ac29506650be6129801b13da2e7429583c082171de408542998666223c8f188991739094e009801b1a1108a619283630769071e1b283911cd1006e0e38773003507fe0a083312091071e129801b0eda004c0ff81c704525e8c37897e10eda5414349857b0b4202b42de889110aa120205ad5050d4a02d4a0f42298026006c12981c70af608a448897e107823392114c01b002616840ff87470af60f1429585bd111e478c44c8341130e2dca0e3c1c70026006c12981ff0b4208a429588030036004cba181fe84535d0c67241c78026006c12981ff05f214ac2d088030026006c12981ff05f2004c00d852b0b4207fc3b685b9038e3e847ce85450452363439d859f2102226439782990fa5071e295857b0b7a223c44891e30f5622640e342f999ca0dfc3b68c0d175e2d3ca0087c523c62b4cba58cc083ff1db42dc866d109a14ac0ff979f05f10f4e3b78b5685f316e433683a70eda544c2bd82f883ff213429585b90cda280c472812907a607fc501884d07a623942dc866d0eda1dbc44c8c970faa206444392530746331a1e9c8e50ede2264ba08b5680ab0eac1c38179044e0152129c01300360f4c214840b0eda3f342c987590df61ab4a828443165e338c08282528887006c3b6976288531db4bb18ce48817006c3b685b92ec619b21e9c3d300361db47e685930d5a541400985b92ffe15142058429122204a482782e725462cbc4848ce28853006c3b68fcd0b26004cbff876d0d5a54143f0857b078304a41e0440b99ca5ce45d78c590e4234521e9c0130036239442681290a5615ec1e0c3a114610cce2ce8d5885ef0ccc6fb42b9852e0cac982422986f25d2c0a341ffa8a215148279493028d07762dc8628838f2b94a5d8b7a825708b44a540f583da0e2c720827d121e08bc3a9401d852e0cac0e882d123fe52ca00dc01d076215ec009812b070a24ac0dd872f003603d45ef8013003a04ac00d80f50af624ac39281bb038e23245e241c78af606ec15c40f58af60ec41c2892b0e5e14ac42281c703ba30b407a8b8483bb13cc44d88370af60ec41c2892b0e5e16e42ab82892be232dcc21886c838f0ec41c2857b108a07740e3874102ee48041148b7283bb16e4144945110f5006e00e84f31122) (q (ReplayFast.packedGroup 6 0xcd6a8d86b30c9907e60fc9682864f1a8c92780968573416c8af84e922ad0ace83d91b109d2467a14ad26723a224e2131c8dd0d2109266c88cd683f347944b54199833211ec27c41dd8dbe2d3a0dcc32715be2d7a0bec0712e4904ae0be812a817b02ac14a40a580360294152839d037202f42908263156106e6152839d014a16e405e85212d4a11249004131800e413427a90e2817b029422c801b06810296052876d0036004c0ee81830ee6221405e82b3155d02f656785b90a8a5ffc539873b028e13140988aa4814b004c052801b037244cc05e8abd15aa3644a288a62817b004c0dc9133014a006c0ee82a5073a3e8455781f9057229cc55e80bd14c507e600d80a51f42004c55781dd28a20d043a981f9157106e62d080a5003606e442585bf11221eaca28801b0e6906e612480a5057206e2124c1dd014a514432d41f994be29fc1e68aa0814b006c152839d04c2077400997ff014a0dcc55781b90e1e0e54539840b03f2134c72783352eb60922205c0130e7a15ec72784c5159d0dce00997ff054a0e7413081dd003602940dc8779141506e62d0801b085216fc44887ab0e6902962bc8a730b4205c42df8891074247a42698e4f04920cd43218ad515060dcc052874d03721a5c30c86e7108222fc35f847d081650122bcc57d0af22b2a39fc3b10cd91cf600d80130f161e0232dc01b085216842df801b111e224447487ab0e7a196c26292d28cb7004c3c0865b14bd1cf65358a512802299a33fd2bb2fa510a62bf857b14b50be6c1a82f91b1e317c6bd42e580866022155c15112d109a60eb962883bb0a941ce81dd0036281a0eec73f0b3a13940bc82a5073a0aac0ee8e2928a2006c1a09201017610a413442ab8e7e05e4152839d0b721e64a49873d24020aac17284ed0efd0b9600d859d04d215ec50442ab854a0e740bc87990b72524c39e920100361cfc2ce83ad23da0b942ac877f055602ec13482531f190aae368867f05550b961c18179075a0a5c9b0877f0b2e07e413e86c305c91e6600d879586821cfa39ac92515790aae36b86d1055608be117827e8cf741dc27a919a8cef0cacb7945578cee19ec0324481a32a13d4835425b84b6146a0d1c48103450e7639f864f04ce155c00d87950eda13940c18fa12ffe29cc1ce8f9d15921cd455247958aae524c133873f003629ccb608aa48f272464785478bad822a7a39fc0130e7d11b64e0846c8f03006c55c45578f021dcc2ab864f0f1615ec3ca478b8f16155a018d25500611e2e3cc864e8f03155c32787df0c9e1d742abc2670c9e1e045ce855717491e061338b8c8ebb036c66f4753803629ba39fc01b159d1cd6397875c879b02bc1e647318ee630f2098c13121011cae2fe96188e431cbc635471f815602a45e5426784ce19aa38bc01f2f491c5610e803325591b96b4298828dbf149c5a546afaf5a2c9a353c72f16411a9600d8aae84cf099c00d96b3155d11e630c84788d0f149c647466b80362a6a334cc59108e30b232dd40114fd195600d8a6284cf099c327c01b1521099e3b9891d0c9e0a2413380150b72610c43d464f8762004c1c287730b3a0a241c8801b15062af41b2857b2531099e1d885b90cda0a241d885b92d5509960b881270f3a066c13382652a1d068e1ce81a28c7b1ad435c884084871eac1214629877a3d2a30dc34527c50ef61de83d88c17440478e815d205517ae813901702ae3bea2f4cf4d301a10547a145e1809e0fba2e2c0790289170e2c494f88b77003408c45a58eda45022cfc5930e1a20e2033d7390ef20f242f580668b03164c3ab86df0e261c340df454d85a649ba298c0db19b914561b588112a2e1eba27dc3a123c623a4aeb96f70182048caa1969b09e1032e2d780ca89e70c94904822889e30ea44e944ef8716165ca8485e089bb1cecb9f8006898b1cbc55244b38ee22b52178c5a52a6d05362c0845b1241000e5688003029a0bc4243c77d29b50bc655e848b29be1df41788a730742121c5318375119a5a4c546448b8efa5d8a243cac50b5a299454996610fa61eac49492a9153a0404414440b89e22b3a178c37b0efa522417980a72ec20d3c53980d7158616bc22d8ddf018a3fac3eb8461091e1e4401e97ad090e3f9c2098a8a829b2af4541800315a205341e8825301765ce41788a6328021f2c42b8a732886030420595ef1585102e3be920d28021f2c42b83710b122b142d58d7d2a061acc3498dc9041e1b6a178c14d07a20e84531837105e1053655e84c501762a0c0a6877d0126122c531816f28021f2c3fe8a91073e232c53a93330815122e3be837f091629a4a2185153115122ea1c8693044626841b8828713e105360cb85af0966053426e86e50f8a478c24544dd84a65d220a6c5af032e12cc2d7814d152259843e987ab0ff250044658a64898b0bcc2628a6714d211fc53644c585e616bc25988fd152112ce4ca8a7689172a34b468a888817299454e8a93150a1fa45534093865a4832001cad10126102c557800315790ba62c684dc80070ba40018771072a089c2458a73154a0ddc53180ab1b2e12cc2f484ad8d260b0a245c771072a089cbbe8e410d660304a648ac280071dc41ca83690b0e089c11a9781123e2b0c55280c508b659aca6096a92f761ad4349800305862a6a205cabd155e2b440498a9105d21dc420544818fb6) (ReplayFast.packedGroup 6 0x4cec1bd81ed07f607dc24c84df09b61bb42ac861b0a3205121fdc76d0cda1b8c1fd8307028a127472e43fb8c3617ac3b986ed0de613841fd443d9aba5df412786ab037e0ea414f873d002e007c06681ed087a051498747538d9e0844bfe473d849e09640e9977d0d5606fc14f8d5d03da1d4c107873c8ea7093c12c81d32efa1aac0df829f1aba07b43a9873d8e7a4c3a0fbd78103ed1d4e127825903a60ea4c3382272efa1aac0df84ab06f63ad436f829f1332483c6ae81ed041a1d4cbfe86d11f3242fc0718f248f0340c482b814f1e491d4e0098003041a1db433684670dc64cec93d873d0c361bb437987330a6e4aec08c877309c2151c3a947738b9a16343a9c2f907f617aa39ec25d24291aae3559796849f357404c824f02ee0e1c39e806303f50e06792903102ba4422133c0992ec9093ebbe8753049e0e041bd83611aba026405386b3018207b497297650096086410a86cd0d9e19f418e933b04ce2cbc3b7ccd71366337a133c267072a1d5c6f98b3329922cc2133c01300061dbc13387c5249a347468785ab29a9099ebac82668edf0e543b88a008eaf1dc45ab47539aba0264113983d0e7b1a4c355805703f51cc60df88dd04fd1c4e3ec85af0f651c362d991c72ada0c32378c3ed28ca011477746df8e861d1403246298026179438e86288bff42ac2ff8f868d5f0d0ca0a46a580de102226ec01309b91a1e0098b528cd74b9490746658b22565232ac07527e9009e41e8027000d193e0098bd11826522c60443b98b5e576a1a0c393077220b441791e323d25a0c1a08d1c8b43004c38e85a08c533c8485d80e31f290f660098beb2e4e33a21dec629077a461c1ec464d80265cf2321c0132cf118e60098cca8c1b004cbde45c1ab9e071a2dfc01319ed16f61c3860d129e095211dc23b0db914be29785af077614bc2cfc82d23c6167a2dcd5bd00c916862f2911e8a63004c61d8531171514be0098b710a5e2e6a2cfc0132d065984627459d8026330a2c0c77124cd11a611384688aff004c5b28b9b293a2e8a2bec0131821073e0e781be8af7004c5d8452f8dd62e8a295c527034f004c0d345278026324a23dd3d508ee0d0cb0a446d8b2216cc4758923032111660098cd50dd63372044c40d01110f4e1258ff487830a1c5f1430b802603140618c4e857f004c62e429980265cfa064c0131a4102960098ce68147004c66e401b802634aa00ac597107201546de80c88027029433582990026005400d82be8027028c009852b14c5004e00d801314bd0b362a290268533168400a82990afe16fc44887ab2ad60afe31c8abc8533028c32a41bb87825df42cf81be8147006c0518299014a0054009830b0789028e15f857d0376168400a85c1059a025c0518aae859b223c4748299002a499c5524299857e0a642d080151506244c55e42bf83762b5214cc2bf075206ec2d08015044e015423d85c10532223a0ddc2cd014a005400983c503760c2e54d8295154906ee1668395057e005455e857b03761efcbcd8a82859b1e541c585970e8205dc15f83a907a60b34557846909da0d7c9ee830b23bd0b3615f8aaf02f61d040bb956910ba0b321e9ca73057e4ef4557439d865a5bca164c847170907ee11383a9095606fc11383a9095648a40fd86650382095a15fc01b057d014631e8050857f2a4400d801512c1099e6429689162903de07b811e84a726d406380c3174d00560528253002a1dcc63a41a382e2068a129c2bf04a6193400a8b7b2e72099a129c253057f0b241ce42538c9a00543b68253046a5ce47e68459057e193c2bb878c84a7193400a82532e72193c51d8c82857f1a1c7de8bd284a72f4c00ac0150c85091ebfa8be28307164c2c0875709221c4c386867d0379005600a973903050776b7989430121060e2dc866d002a245c0c188492f0a00520c1c1830026025a0c1c3d30afe1a943d58891030614ac2364015802a1cc43b981dd08b2167400a876d048e1d643568fcd0df654142bb859304a6149c36f8b250b7a223c92686ae84a72ca466889290f8a4934bd68cd8848f005442441dd802a1cc400a86f106d616e4336876d050e088c0ee9505057e1a4c2bd80ad048e1ffc415950304a5077600a86f103ba2694129c77319bd07763b98b2e802b193c326876d04a63ef43d687590df611642ce9823002a1db43a997630ede24a40ee878d15c9094e326876d04a65e8c009801b0e79094e1bf876d2e96006c05d801314c614bc0b7836d04a624a43e28a830e760a1c1118fb129621314550476f8f8a1eac8f188911cb660842de475396821b7c682473d8a5e29cc2bd8a3b22661e3239ac6a7169d1c6ec2e96c88d4b15fcaa3956b0d491c3e0358144861302f4184419986ea04a40b78493020a5c0c9b187c523c621cc178819929991b7e2938870862b0d1418a46bf8e1a06ca352c76f1509192e170865b0c951a5e938948500ea06a232dc103020e2ca2326c01b0305190e3b986a48af31ee45d5452f80362af2290c3930769134ebf29648877b14941de447d8d8e23d214ec52f2c9d05ee0bd829c819305e4064447b9096000a214c64f18390e76152839c85fb0ea417e426b870e09aa205c17b12e906c601c81b086130c2458b423f88163ebc11f98a4881744b46f1916285470a8c47043cd82024d8a1b9c62b0e350d06645948b1a25))) (q (ReplayFast.packedGroup 6 0x3360f6832d0752244c1898071243e524c1e49495068e09ec36686d103c2024410b80d9003e033498b96270289244e19692769223069c49487be88df116c23742d385a6101a486cd8d09892426936926e8c5323945e9410b8c52042c6544901a6422d5a47ec11d099652aa47ac5f51f4923bea7f857c8e9f0dbc3a78587109d078632b86cd042e00cc0f0813926f1239e0828c8e8a43478c41685208e671acc34c86de8cb702b40548732848f1bbc12380a91649192e325865b1615239608181071695238666688df8ee233e246ed6c92831067e33a819e84d34eac2ec421b84d2086a466c0bb023a000c0a0833120663eac377801c917f0c8c1928848917b1efc3f4882310a221021cfc395073e1382459c66d0efe17948df489388520a243df47c38fc20a242a44365820a1f0a092c3650ee204941db45a18cda16823e3c3670f8e277a448c32b1b2520f669489cb1a491d765c6875d187920de8308f3102ae45d2410c1051acd205e2d684848bd317a4c068421082e46723c9c43527a51d4e89f914509ea416222fc45f22e519c627384e92105193e8288f1d029e40aa310c6212122187c84446218c46188486e46298216049c5cc45eb82c2413a2a5c5eb0a96053c0ae904e8a973c640a98f048a2315749f0447586ce239a221c39508850d6624b849f023d0d262c589c285e71444480857485ab4a044f942a38a520a8a15ec5a705aa53d2151c325020e318a14ec57b00621a1a147c1032e9e2242139c96301522bfa06ecf1d1f2603747f8425f87b63c140ad9016835b06b43c9816102be3be20d6cf0720c6057480c41a19b5e34ec0a78dce82db571c0b683590692015c34982572bb103be1ab800505a100c644985b5034237941be803111660af404c81ad031900c61be88931bca22f4b0a855f0b6a06841d396d90ce20bcc486803108ea18a40bb825f013e4dca018c8931bca22f4c4b92fb00960e9c2da8477121a03bc01885092f3e0df4b0a82f30342152c285876d04e60c742af8137000619c4aac8177065e231433e845104321b5c31b968503e20a8c4bc828f003648ac3ed87df293a10f2077c3a7112616d423b81a11bca03bcb2e98968063224c48685b5034219c41798031065e231433e85e5053a4412139c8930b6a068433882f30ea620dc410949d0d8d00c6bcf876d121a0df44498de5117a58542bb855f0ab619c4aac82f3065e00c43c68845107a527431a403187365e7c3b6890d063a0e9c44985b508ee048c0d08de50ce25564179837d02ee179410c81e3006209cc1af828f05de205c8f4864f30d6006a45ec893074e16d423b81372db20df4059818d2f3e5ff436b89ce9167010401f989689a7134c3ca48a38eda228642783fb0dd60afa44dd0cb1e3a056c81548938f760bcc26e47678a8a134c2f28766866f0eacb48833712f5224614881032edd137e31a84df064210f22d0c77f0b41223e43f8794910f02a41459756910b0e24336487f814a0c94295462d8c4e18b437145a98b5204a4450401380262d22001c0130005179600985e490f7004c56648778026586a439c01314e121c60098bc290df004c5b8486d802628f2435c0131a19219e0098b5490bb004c67e484f8026342a426c0131855212e0098b1e9093004c6344845802632aa420c013193d20f60098cc4906f004c681483580262ea2415c013158d20a60098cb89047004c67048218026348a407c01315c520360098b9a900f004c5c1480380262de23ffc01317151ff60098aac8fd3004c67447e1802633523efc01317a11f6e0098c808fa3004c54c47c3802632323dfc01318e51ece0098c948f3b004c5514799802629823cac01315a11e360098bdc8f17004c5b24781802630123b9c01317f91dbe0098bea8ea7004c604473d80262cb2399c013167d1bb60098b108dbf004c68d46c78026344231ac013196515260098c448a6f004c58245198026313a270c0131875137e0098ac08993004c5d1443d802632221fdc0131a310e060098c7a86c30dc44a8429f95f65eb458b425188aa18d4228424f819a14da0fbc24f30ce089c907977d1aba07b41d48eb50d5606fc36f829f095626641bd81f70d921b2c12886c707f6033410c933107020d84597875721f90d86009800306c21acc060843d21fa56743b74381843210340468537070110f6081808f008240921fdc3a9049e619c113977d0d5606fc25581f704a21b1c36586c906f63ad436f829f1332483c6ae89b9257607b410c933107f65f2c04743fb8432103404681190702177422083fb0dda422c86a90f91afe40921c0c66d212a44447cc90bf13fa42a20fbc0130752093cc3382272efa1aac0df84ab06f63ad436f829f1332483c6ae81ed04b2074c39e8017003e03343a9843d041a000c08c81f709be132430d8145070225e424793290e390e063bf866d07011326be7873309924e3422a44df8026000c4dc83fb2f9e1ccc9c684c90dc6114431a877e89931b44247866d0f0107de0098d5d0e7a0334bbe824f087a007c12c8003041a005c3a989b9267649ec4eb81f687f70a7c30d83fb028a1c744bc41f7aefa0ea475a86ab0dbe06fc14f899930ce089c255920f04b2074c08c820d03da07dc264871d0a8e1ccc4bc44c989320fec376873309c215242e697fc87f70a7c30d92e1099205120fbcd5d2efa) (q (ReplayFast.packedGroup 6 0x3dd42ef8013004101660ec8059000507660ec8ced0b7e0ec447094df17ea02b4145882719dd076667685bf03b233e4a6f8bf503f233ba0ecc8fb0c122fd4bc08c4080b316fc65181d903d60a2c5fa94df00b233e20f5c1eb0b5a33ba0ecc3b103b2328c2df839311c22b4ca6f91e32e222fd221bd69319dd0ff627490ea86db1dc44fc94c6824b0e54092422f88ca1a34117436b87de62741f64341921e1cc2178c943059d0bb644781a7136d0a5637386810e5a13da0d1c58910d20414294849305da1fd20ccc2dd04c2103433e81ed1f223e0c32081e7113a22a4a3c93371f024c5c7c440d1810a266c0058907015e1794692819905e22b244418b4b064a1644aac87b7066233c40438f11012a125443e40958b2223ac0c896c900d206ba042c00b120e02bc2f2803113c2047404282f11695021601881070345002e05785e5001627840428705012a2d5c1b697030f8a478c06840958efa065c2c894b52912282c68e80d70496029c0238ddf260e1f5c7ea87a90252192469487b719f1021600581970bca34940cc82f116960d04441400b815e22bc4cd8393015e002c692877112da20b48f182948017266c057832507260d8c0b887050e021c1c0838a490b5e0dac663829115a6448c09381630dfa1f4c3ea84a7095e1e8c04080850e5a1ebc3fa80950d06002a1b5c0af0e0a266c1fe8c61064a0e4c1b591e3105a48cc0fb8c1487fb0e4c1448229105a478c1b5d5f71a390d062c88ac90efa52d4a448a0b01ae092c3db84952d9210dc67842f19a4a2b2405785e502fe162c08194bb023a1f148f18cf31336068c48383a1052b57dc68941a3891602ec9438f748333341469280af0bca000c0cc93210346266c3b887b9052a0cec4838cbb0cde302a0d1cd250b0e17943be80311416344c483886518ad06660018587015e17940bf8cf30156040ca5d811d13361f148f18899120e122c0c4c0bb1ee905361d0879e81a3377c68e40af81a202bc4cd40d1ab3a0d02057ca9b06821db464785e5191602bc2478c8318fa15541ef8087162652d4a44803114161dd424a80d12d92241c1fe8ef6815f2a6c0d1811d191e068c589810502de325c1a0874b0e921db42c185e50bba0664483848b19062f4c22d80af03121f143e582f110ae220c0a6853f18f906662ee8525191e04142c185ad033240ac441853f250231f47e28c8283470d043b68c8f192e17942c880311416176ca808907183e166c44184930252068c64143418a86322c64183410dd6307a1a0cc9713360d04641833b17a617941ca837716260dac2da4341920e325c4cd83691536322c1a085ad05160a242428bd3183e07dc63545439916325c2e18c8b0bca325c3008907018a1df424385428c03122c2e1cc83293a2f4a2dac1411b2d0dae1b585a583ee307a1b5ca9b1336325c6478583020a56743e34015802a1e52189c3130f7e0d9c376431386c60db439e430b83160292162c0d71fc60a3e185857a84431e2c143886e83ff0afc143857c83170a2415f40bd8d5e09e200ac0bd002a062c05241d38afa57b4427418b834e149c0d383252421005600d80bd03fe00540c582c505120a3c110880703a62132147c1a71006224c0e9c1d3126508861c786ad071208840e2828f101e14dc0e9c1d312b61372110c291071e1ab41c4893304ae096429b8221014e1ed430085a50fe50b163568389034e210439e87bf02de0db4081832105220b142708397051e071412b82590442029cb96428f85220c841b6978b2a460a3a162c9330fc207142e1418b834e196c01082910c861dbc39e836b02de02a40818312802b005432640218f7e0a2c3ef40158b2e20e47e686fb0eda0b14010818b002a54c20c5c1a7112500861528597107254c491684dd00420054bc897a509a2062a162c7ff100e21dca9881a70202200c162920712d912f605180c709c1008626e95690b6a008425e81aa8cb72104145878c8bbf02ec7c285938dde196c3b942b5842a085c2ef9128817b206400d81a703fe02f43d687591f6a1bec2bb82b52ec6203c40182b7a46e1fca15ac0bd0f5a5ce442288491096213449487c5249a244a0c1c78b00622bda0c0c65b015a00c440640bd817a07fcba197390ff502f60bf80bb03022114424878d017a24a42c4810306da1f2c3e487a910ae204c31a950301d21a4c426987b0792060c37d831d023a0adc11e8f76830305fc0c087df0ee624a437785890f961f2442b88130fe61becc3d86932a061e020c0c52706e205fc32d80bb06fe0a44190810303021f2440982b50df61d6c2c987828ff71e2c4078803100e20344378223050e02b41b59505283e54c414883210d261bec08087fa83ff07fc00d9739034e16bc0b8891725421f4c3d582bf109e149c4c589290afa1eb43434917908a2134b0387d70f22244ebd68634903f049c2ce41ff922616740ff866d103d07fe0938197034e223c0ff83310fde149c48b86871f9e54c400b9260922f05fc081893c9227065c3b688191226210443b81a7109225b441691e32d0618d2489c76d014a069c29383630fd9207e3f481a70f660d8c24285ad0dbd20663bc801a85df1f4c3ea881905de52943d74815873205c440f822110290d5605084ca868b02ac1f4431387360a3c48d818083c3040c054901f276a3e1206cc3552e2d033606683452929) (ReplayFast.packedGroup 6 0x138405186d10d965eb442f87ab0d8e1cf4a82866c873f1acc00187330f860e7c25e8289034e10a428c8363064a1a62399c6c10d86000c0d38837111e1acc3c087b30fd20d8c3994837834e178ca82811d002640c23c0c747106e0da43c0483783ee0f623c0c28b0d3207dc3c042ed891e00543a3866d091e1b4417644bd814612f4a6448358e8e0cc43e4482b870e55f2413c3a70062544c08e44b389662aba412c28b136120761d482272e011feea5084368cf7021c1fb8f4489d71fec80842b3856619ec27584e720dd206640c881d09d613d4805481d9c0e3f5a40cd00f202a13a47ee4817a882204e367827c901f4af49c847fd80fe606a3fdd00909d23f623fac41b1e251fce467834324b502f616b822701791f9e3f390052016104480947e78fce400c20d900c8fcf103c20a90068fbf3d5c7ac84151e911f463e88fcb1f86103c7dd47d18fa23ee42088fc08fa3105420d8fb68f931dfc33690d08f73230c10c420f8412083c56e47b5a1e6107c86a47af80964b923c1d7cb2f99002e005890686330c643c147a78f4e105420791988f4f46d420891948f471e8c1458289177d1e8e5f38287186d19a639d8669000e0a242d140e39e32038c7c744af8b1a125ca6c84af0ae91e7e104825e8f33227445496ae8f07235c18b475986c6227a22fc90d000d10ce219845f22de13d48bd445f89d2117a097c12f24dd198678890c702ae412232dc6610cb51cc61fb90e28e5b1964c2f471f8bb21b442eb470d8a66338a383c0ab19fd19863308f3d23791c06218842b28450ff688283fd20a51bf637e90e721fe103c86c46fd8dfa105420d90d28dfb439420890d68def156c4c6949f1bc11bb605580c501ce1e943d391e30f560bde17b95f68dd73efc7e484e91ef9157602283ed0b1a20720f5c55d03d5198627484e7210912068a9915b081e458220ed151082a4532206c48122fd0f9e20683e687cb10341f24059883a016220fc41f00b1106e20d80588a5b14b402c44198832016220bc41700b1105620a80588827104c02c441188220162207c40f00b11086210805887f319841fc45ada4da16b2363d6891221192e08a870c85c3192c17042d5a8ca0b52127c24f1b090e5e46981a681df0d2c0774265872e0992279c36309e5191605086448d631dc468746958ee231822ddc7711a39154e9e9986f0779123600c85ba891312342a984888d1b0da44288835102e1b1a12ec8bf04b91a0e45e87fc8a6714cc02c46738d460e14a9080968ce301c4a9e46618ce241f427a91b4804f009c6f5465ba35a469c83a851f09d60e143d080968c93089c1bd83a506bd0fe683991a309d646aa134c5b104d1021e043805884e735e402c423984e61bbc5dd415b82fe0a7203dc0770bad017602e800280ef198403d85b124b1017699f8425084e080433083f90c92017411c815b00ed08e602e933f084a109c100866107f220da0adc00102950176324933f084a109c33083f90472606c02e800102c2056c81f405d80ba192699f84250cc20fe4bfe405da67e109c100866107f2052c02e80011e0918063f0828b0ee50e4e38f83928bd30a2cc1745c3932219a22dfc06b2d7a47e40a2425f8296000a0d6c1ad0b7e097a2dac7e700b1115e0828ce2835b06b469f815302ae3bf211cc5b502c208e2227c44f04e309c402c43bd877a115c02c45bf82a205640aa8f008b6b3d2c0ac8f0887e701641f990e08b5b495c9c6827887ef0fdc02c426d87525b7212bd01b04ae09b41af4555819a39022a5c3ad24da242409982db2de913ee27d92708a871b349fa81e489f74fd4339925889ef1b0c33a957688ab52ec0819496863f16743ca83210a4d0ad6b33801484bb1e7418f87d083cb11542f480588353275c02c413fa45a1d1c00a81a70b2606642488f8c805f1d1c00a955509ee48b4017813f0162079209fc4f7245a00bc0258747002a0eac97d81a8805f012c3a3801507560e2c0bc81a70e8204d409f825d129e026c277835f005e4fdc15a44f78716165c0c98747002a5c3c02a859711463f32228c4511302016217cc2f900b10f7e1ef8058895f0284412443781565d421c0d7732f0d04ae09597a6852b0cac35840f3872a25b441688e9064a0ec42d787b925a603cc452411186461dc41ca836906922b6c34a88ad08860a54b9140f382461c94079838480b310dc666811100b22e42088c17909ee2cdc21b8ccd095e0e54676838102225a54620828b075a072c5fa44f799de10dc66684af0b7e13dc5c88ced0dd6310441f837719f223ec5fa44f7886e016466644378b7e10dc59b803107a22e446778c411bbe1f5c3c897ad19d910de2df84f717ea122c5c883a1086e33e41ba8cef2d2633b227bc43719f2162c0548cef19da1a74a81885b0f9e384221bc5bf0b1e3ed46d08ced17ea2e441d084f7166e0dc421b44f78b7e163c7da8bf519da0f4427b44af8b7e237ca6f8bf519da12bc27bcc4108fe33ba257c5bf11be537c5fa8059172220fc4438b36894f16bc27d438186ce37dc3d5882f072a008c4ef8589094e328c1c089c300050e061c08c191792537c0fb44a78dee000a242c55b2e550f6e2d88a3287271bbc58743658dde2cec0548bf88557152c00141f987b60aac12f41eb8aca1762084c0130f321f44084882a8027004c1b286ec83b302ec2c98003023a))))) (q (q (q (ReplayFast.packedGroup 6 0x48b405881fb085221bc27083632b0a16bc2cf41fb926618cc0fd41ff8e3a042408e904283cf438c86a841121e5031e35e80c72e32218c13941d9a3ee5754ad78478838f089c1d49201065106661d2822706f616620cac481083a104420d915883070d0c9bd41818026124209fc1ff0bbd03a600980e9109d03f61ca847481d3069c05580030a56040c81283811f190086732801a8027004c24780210bbe03f40108013091e04fc44781a7030203a4198866d229503a62478013004203f409f888f034e19f4052818101d2098416e81ed003619b41dd8195105e060c3b94195877645ac89a833b105e19040f387db23d222743a788a90d365aba074c57d057e071c41788330ff21ea407488cb109d03a643580e90dbd0606052888f2a0a1a4c0c08395057e15f4919882d0446170440080ad2a5e21720c0c747002a0ea4a8286cb0bf105ee05187e10ede11fc270413f81fa004c247888f027e069c908413f8da203f40108013091e04fcaa180c10752223c3b685f907b205c61dd88330f52074a09fc48f114503f607e848f027e1db43688170827f524407ec48f002a004c01080fd2c5a164c295857d109e1a741cf40fd806215ec2be83fb1116213a067d89730fe047a010c48f089200841bd80cf074a089cb9c81cb03ee005407e826b0da20f1a07ec003089258b4343852b29760fec3e5831f10ae095c3498437109d033e247801300420deca4a84dd058a5d8c36b824c8043008433e8013091e42fc36886d7216a42dc30890b90d0208d431d96af115622dc35087472d5500960e085b88043008424782b48043123c442876d091e009406780212e425eac07e81a7032a3f3207ec48f0cd9033ebbe822703ee3574365817b019e0b3a012c4490cfa004c24780210d96406c162822703ee357403182fd02f60bc2010c76d0cfa123c36d86ad0cd9004e2478013004200943b6867d0db603f435689030cd903f6247857d0cfa00943b680210026123c07e94910c0218e40d380ad124e550cb25819881fb1db436d869301fa18e40f695430cda069c09f932f0f7103f6143800301fa14ac25e85190a92040c3fd8360804b123c0098021004a05c418581a72efa02ec2c98198804b0084009848f004a05c645080fd865a07b41364025891e00840d38013004a03f4bbe89272a860d1c11684692f96034c97d8595092a063207ec2bf051214c2012c48f002600840d3830b2ab20eac001892700aa550c1a385f90d761d9a010c48f02e20a2415f848f109e05c4146848f076219f400a8369034e097414e8747002612a42c38025004210f41c38227128a06043b686d72c3a17dc80d9219105a20bc37d80a70162478c42a846f2d060f7440183ad2c4221841af80fd0c8e17920c0c3690e8e1b6c349873f2bc9009624780150b0e05c4146838f0cfa1d1c009800303021b6c349873f004906061468291091e05c400a8369034e097414e876d0dae5874417881103020ac40e2882b04ba00541b4876d2c3a20bc0c1d1e911dd060624781a702e20974146801506d21db4b0e88330f5220bc8f480030dae0a7400988ef02020e1c90c80a703020eb4976868c830348a492d81e30182267c0a780e682e3123c14e801500260e240ec81710c6a211422d8181109a09acc27878c8303123c0b88635053a0e240188807019621120b8c28503b20a741c4803102fe123c00a801300060dbc1488321067a137c11083a502e220340c1845b0302238a0b8c171024e5a341cc82ee8443000c110968d04ca1f4c2a4893710e1137e1c4848f00060c84148801506de123c14e8031002609ac00182bf04ca15ea135c37d00620e942db82270ae609ac91c86d715010cf6247800306420a4400a836f03b20a741c48031034e004c42e84c905da14642c383a5102a236c3a8874d0d261db4bb641d9891e0a340ec83fa851b123c2ce41d983b20a16247852a83b30a741c48031091e00543a3800303b2025c2bd83210509076624780150dfe1c0c37d829d071200c40d38747010a0cf4080857b02e221b40018321052216ac1cd81d90d7a18f4950880b0fa614541464389891e029214ec48f00060a7443f81a7106a005214ec389074e065c247801509be1db436b829d1141137e247852b00265db434984df109e02ac34344df802a58b41cf4237846e1f321cfc84f07f61a1c22d94a312510e26247814d834e15ec293884f07f6053434342ed8c6a10f426f829106de0992009c6b3091e004c0ecc57b109e0fec22d81d88027004c36886cb091e0e241cf86c30d8200c41d3819705da005414ed62d000612a40d3852b063e0a742f1837b044e095a176c03109520bb429b85e387f6213ca4e857c8a6f00c429b89f710cd14de01885930176000c29581031ef2209c2f3801a873f0e2424788a08713004c36886b3091e0e241cf890303fd12f601881970a6e0a1c0c1439f802a065c15f83fb018e14ac14e884f06de26ca1c4c0130062065c247800307120054b1683fb0a56167414e884f020602acb7482b708b61f2c3a494988713004c368974b068e1552176c37b2036287411385ef13b1004e36886cb091e000c176839f097a1b0c360887f002619b20ecc5ab018a47c46ef4013834e000c25487412a0a178c08e801303b2408411389330712075417e44bd891e062c24786cb05da1b441cf87c3091e) (ReplayFast.packedGroup 6 0xf1c1d283a30f5a165c3ad9531050248b43bd85dd0b620f140a3970f0e76068c938802683471cec0138431085e58f20bdc03101ad026e1c58747002a48b42cb817709da587c04d817b04c2068c110417b834e223c31c817b051e15ec1dc860d0a41068e35483a9095606cc0df974c833748b42cb838b02ee223c7e680b10eda20e40fd82bf08b20a24297405f80be4d42072c0e52bad062e0438e82830f48d42824163860a5a0209dc777027504260c080c501ce01845a38c07018e01fc67f858930d21f143e591e30f5203b4145954319322b4c00140e78dde2fdc0548b38818f06043be800302c6031c06080c501ce04240c5819b2a22068c365806128721bbc18483930b5e34040c38b38834752dc13e8347040e2a020cdc163031602ec06380c12f99062e0c0800302c6031c07384870213031406181971602310c6128ad301561f4c3d594011c2227bca6f825281cf031c06280c3277a3142063c0130006021c23080c702c6029c0c59286818f060406381a30746547c0098003010e11840c0877d018e068c7ce83a302c6004c001883b0dde08e41c985af2bae042414387d315ee090c60040c782c6004c0c08003010e0e64093819b0fae1ea407380c729be4a1a063c0130302000c04381630732049c0cd87d30f561f5c3d480e7037607343768791188e343c06386bd31264a0c68484890e4a34141fa8a2c839b058c5a0816301962c1a0ddc707168d068e0b180130302000c04384610612537c0d18b19015632920d1d5d70fae1e4414f95d70fae1e443e987ab010e1bb46118caf0d7a624c941848904e61c9465383f5145a32a20b1c0130302000c043877d06fa5224a5a83d1241a0f1c0538101063a0e8c23080c3018a058c612418b86f606043be8197150248643658198830b021c3ca4171abee4a8431a416b85220c84132413f80d60e7a09dc58f045504d60fa85348213021c82e4089a67e022207ec7df1eae020c1af40cd87de06a2052c22712fe09e2044d27b05f1015613e82030fe500ce01083ab00662014aac8347012e347402a81ed049e16b485783f7002619f40468251043100ce56a8033192e30545ab80a901f900ce0198cea80ab00842d983ab08ee04d4aac91c70b2257fc236952b2d0a5e9c044830d0dd2176497386d9039900ce01891c316ad0086010832d00aa03340f685552a860e740c1822d027604d4ba580290d9a00ca02ac055004200c409f405587aa00863ca8021014a069c29380550d0e33cc00d810905160a242be81bb057d04263ca81a70a4e029402a8687072a11d4055884e80ab02943ca81a70a4e0e5402a82bf051208a4416924d07f65eb44274055814a069c2938363072a223c01080550afa0a2c91983fb10661ea4084866d01ea03040e9410983da0eac34c86b304f6550cb1081e8820f1b9c0ec40c98b4e0e548e994f48043041c06480210e8e55640ff41078042524caac87470cda1dfc269869e819300c40174021805e0eac01040378a52161408284930b4e05bc09483a1113261c46108b930fa61f5439387ab10d210143c787110976059427c81a30c3e00dc20983e50f121c22051c3a10b5100be0d38527014a1e540648109034e028c083802f023a55641c28529059900be064802f0eda041c19283630cda165c1c58fcd0eb6541437d86930c860e541da857d109e0cfc417402f81460424017828b02d601542be416b831600be19283bb1062101405180c9020e04240d3802f2d2203040b5818100aa0cdc81a416b864a05c2017c0a3034e134c2a2816b116601fc043802f002648fa084c0150212061400a810901921d1c2c187050cda0f2a0c2c8291c661e72084c0150e8e069c15a86828147069c2d080a3111e1d1c00a83130d0e042420e857b072a109c0c285850191109e3a380150f8a1eac41783b50512129c15f441d8f7e208c3ff96430b5e1f148f184a72cc21382051c41d0ffe1684a9897a71f9e24bc3b6822101b6028a20ec5a12a62223cbd38fcf0eda24bc1108527072a0d8c1db882d23c6581c2bd41ff8bca151426981fe8813454442c915887cf16442d9847a861b521c1a583430b6616445b588eb02f20c341aa88a6839b1a5c0ca4089a516131c325403b807622ac458924524f21e6c1f381cd020e0222111c2230d0d0f666da977302890f062f483c0873f16340478d830a7606d21c4c20b04f50dbe037887c848311ac120433b867643521b0d15522ba103c8b4435f86be105c02c918486bf3d242078f40867b1db42e888c686773c5c20990e2866b079c2e986fc86531b8432a845083d30d1c0f4430b8bc2135417ec5f110ea005c93742f187be4352177c8f1277e521490e42cf9e3a436c20990e8858b3c94870841321dd0b06170811d133640e2158c4191e2d0a76213945506d61022149c7b51e2d0a3678c84151e290a1678d87f51e3109b63588cd684d7115c597425d8ee22cba12bc2c12b0d088e081852a84431d1c0d395050eda088415f8779002a223c052860d072a0edc41688e904460a2c19a878a84471d7c37d95050eda088415f8779014a42dc0d384ef210e18743a38015111e07b484b953102020b7430683bb072a20b44748223100621cc27987650526242c34086990991088e0d3860d0e8e005444781ed132d0886a82876d0ebe0e2c2cb81a70e8e05dc7da8015111e)) (q (ReplayFast.packedGroup 6 0x542af819106a615b407f864b021e14ec2a08003029a1c3c07b414d802a03fc2a0802d0a760f141a9855f032215b432585d30326011c0a681552e3a5ee4047805d00da0d4c3a0976120361b2c5c689910d29055600a80ff0a82033a07fc0150abe064c0c880470ace0d4c3a0930708ee03fc29f871d078a000c70f8907029b04a46e840ff8abe064424a97af01ef000c067c0871a7901ee2ba84cb01ed018e00a802d0eda241202ec01501ea16444a281ed03de01ec2d880632e26180c3a180cf00ba14ec205811e80bb005407a81ef03da0ddc03d80632e26033c930849d03e25d4c4a28de101fe16f408f805d0ea903fe00a80f503da01ec03197130e86180c2d885910815033e00a87430c0616c41c3859130e6102c4a74063802a01ec07a81ef03da25141c383770b22018c0c880150b6249840aa4063802a01eca6f80f503de25141c3853b00c61c74bbb894f023e61ca03dc015239e005407a816b06ee07b40a3800303de251401783870b22253c07f807b0662033a03dc01503da07bc103808f091e01ec0a640ff802a537c07f806383e20704abe820500c600540df81bd0ba61b7207fc4a105421be4a4780fe82d707b439d415586b214720a7c0871e2103d600a81550006053c07a802f02820cc4788848f010d055607a802f1375053e00a814f01ea00bc1bb894502d614fc045854108960cc410b81d502aa05ccbd3897082e703a438e80f502aa047c39d9777037d05ae00a8945029e0e1c11385913106023c13e827902d606420b8d06920de104483c416b802a0d3400c894501ea00bc08f853b09861344198873b0df2073a0adc41120e1053e00a814f06ee0e1c2c881932e3a09f40ad80f5005e05acabe820d029905ae00a82d70d9217720adc06f27e905360a0814c829f005407a814f0b2216c40aa804106b2146c28e8843006a527a0aac015070e538a0a7c015070e0ddc2c88d712da105361c281470e7610ca07ac1f701d3537c00a40db88a60be2067c15502f5026e8e78014805f0f4400a402b85ea5c62010c21924aa079200dc8d5001a4f3a00ac01b00561a1c04d8021002a00bcbb1879509ba1db41118de51ace1a4c2f7824c805f00ac343809b004200542c581a7005e1e54295831f0b3a15f4860839b052208da04dc02b029900be0d3802b0f2a14ac34381e10af900ae0d3801b006200bc14780d7029e068c15f809b0056033c38e84a50b2a0c7c9ef92f109a2135c7f2820d0426081c7f68fe71fbe3fbc4448fe0819f00bc3ca801b057e026c00a8031051e035c7f18ff505da036c293874b02d61672017c01b0062069c01792bb2f96033c96f806900e21eec00d8795029e00c42bd881f1e09026e3dd801a805f1e5400d8a0b0eda0df496a802b0b5e0604c0d820704fa1acc3dd83a129d605c2015c15b003700bc0d3802b013603a4198801b00d205cc40e80f50efe19b432690be82e7026c00d806903660a3c0c08fea8037026c0748207034e0cc401581b3005e006c0b992df03760a3c31c8fe2837716540c18e4108e2064200dc09b005e06cc015819b011e004c07482070b2a48b421d8193254e0d0c1a380c101ae09ec00d86b30cda532c2bf419b801e003401f842281d3223c0c090c48137069c3ca888f01d2021c7888331013619b43bf8f24813700ac0d9819b013503a6074802b0366069c009867d2ffa0614461967f0e8e13bc0cd8014830b087c10c833103da07cc97f40e98302606a015c1b3034e1e5411180e9066200ac0dd81c9030a5f349da8d5d3036004c043828f1de906160d3802b0f2a06cc1118185037507260d3802b0f2a06cc11181bb02324aec3ca8223034e00ac0dd848d10fa004c1c092a6837707240438efb3106407c7e880df112a3dd2015c79504461a1c01784a5037600ac0e4c013204900ae01784a50f2a1a1c07481bb0056003411180871df6083410996c9008a4074814901f1eea408c30b834505d506ee01580470082013c02681bb0026021c7748f131e1a02ac054862307d21e5a0ddc041008e5ff2074c7950446223c81080e900823c440438013218903a60d3888f0f2a088c810848d037603a434341bb810e358a0d9c021002a1d1c0d38331111e1f220ccc42122b506360f6871503b9061695d811882f73c146ea8660829f1eec0d98031029e1e54043814710f61cec14c801320f5053e0d981a7033206cc0a7853d0309053e0a781b300fe068c2f2871d0391053e0d981a702f606640d1837d006205dc00180870a7a179438e8e1f03760634816814f20a61fbc5d684b10c924bea0ddc1b3034e00c4bd3849501a505ee1be975502f506663dd819881c305747e980e120690666018807f0006021c00981bb039a035ca6d921f03325ff496f84010d9a07920e6c08700261ff20ddc003010e004c001807f2ffa6134b87814325be01fc45d8157037506ce0018591010e1edc3dd8087291252d4023807f034600c404b920d036607342a0832f023e4aecc0d41b3a41a1eec01881a3012e52d4080948906fa06cc0e6c1470e76001c48681bb0132034c03a802683773f5407090468367021c18e809700fe14942a085d3078e0e341d280d7065e23140e497dd120d055603f866102aa17aa0d1c37d0ef21d1c1e383a3002a1de4a82837d07922aec2cb875b2a62068c26897a7125d068e3bc803106fa) (q (ReplayFast.packedGroup 6 0x5c1f484650d1e48d46da89cd058612520bac10f1b6905460a881751c32436c096c12d10b105d676d8ea10c4e05d20a8ce19046a3cfc6a981511eb618c4a6e83ef001e003442c84b5077105466a98e1903624454289865d11e20544937800d067d06c63738d531c3249ec79388d9094a06c4781885903c2054211ad0db046a2164001850928aa193a11ad0db0842000c42c81e11da23864305815186164a4a096c1e111b2073424b857505fa0fbc007800d09690026815864f039a10cc0e981d520a2054486590b7042619cc885812d040e0834851908f080600e43f5927928c600247c982352f7110ce828815322010a760378045053910c63d391a88817102cad4442f88323bfa216c8991719109eb798fa3084d10a64d38cde884f5bcc22e8316884730b45ef85ed19690f962dd8cde863f1dc418f419983320f9220ec1cd03b212fc1f440fb8a0203ec1ac4407a67e101c10c40a5a67e0292209cfe908223fba0aec161082e05740ab842122e240f4a8a90728333104c20b819888273ca420a8f2c881f07840e6849707d1103693d8218850b07640aa800f001a1194ae383e880b30a1402c841f0842435a204c56f0ada1304251440193c6036a1f4c33d0aea064c002c34b000904be0e6812f1cee39d47969161082e0fa48ad412f839a0f740978d451e56350c20a8f2907d349bc42c807903c24dac99e412f839a108420c8e711ce610248ac81e126d604ba1e5c62d07dd0ef6a488146853b1f7414e416b8936151a016c3e9077a05ac0b986930eda00b4369805708020f2c0ea850525021144956840b801e55021e5c6d308020ef40b981e7077a151c349805703ba05ac3b6802d07964afa200c3e91dba0ef21f4c3e900050d560ff835508450fa61f486c903921b4c1de81dd02d605cc3b681e7081610049e9981a880300b4349805703ce07542818693005a4cfc200899104fa0f8a205c76d005a0ef40b9816b03ba1b4c349805707d2102c0f38075081a49cc281440d8da60fa41de8173149e079a205c3e103cd1006344954114520fee205800f114d0fa61de81732762276cbfe43e7a62211da1e5c4bf001e0f2a1f0c179042e11dc03a8a4f075a4e8c28143bd87ce1b5c36981c90d920ef409d806f011e5b240218407267e567c1f086e5254d0f9e4ed83bc87cb4584795841922b10ef636b86d30779016602c828487b70b9c15543cf881a0f3c27384e920d90f3e1e79066877b07941de83db2501016687f805921b10a361468421083243921f1cb0718c2208462b43e1919e0d0c914423f847e09645ff41b583c207340da43db83e221642a942e39fce3fb420d8fee84c70b8c65d406580ca06fc13143d581562c6a17bc43710a6216c8f187cf05ed0f4624b835e879755042ba43bb8dde09b21dcc1e107c50cd613e81e10b8503de07b90f082770cd40d340158276005214ec29d00290cf619e8014876b0f9c00a439fa49200521ced3fb002904fe09f8014866b0cd400a439b8e3e00521ccc70100290e4e37b801486ef196c00a436b9bc200521b1c55d00290d7e9f9801486bb12bc00a435b8cde005203bc07700290d662df801481e703cc00a42e985d200520f5c1eb00290d5e6dd801484d309a400a4345890a005219fc36b00290cde47e801486430f6c00a4095812a005218fc83d00290c4ea808014861b1d8c00a42f99c26005217ac51100290bb63328014849f093c00a425184a20052175c46d0029024e049801485b31ba400a42cd8f6e005215fc77500290ad62338014854b122c00a42a18fca005214fc81b00290a664608014806b00d400a429193960052147ca2d00290a066c2801484f3399c00a4275920a0052139c755002909963e0801480c3018400a4261a96a005212ad88b0029094e3d08014849b627c00a4243a886005211bce53002908b6a4380148457522400a4223a38e0052110d4a70029085e9ea80148407483400a41ff91d600520fdd2e7002907c69948014835f06bc00a41e98e4600520f0c5b1002907762e4801483b3171c00a41d58a7600520e9c5410029073e29f8014839b163400a41c98eee00520ddc5b3002906ce3be8014834f177400a41a38bb600520c9c5d9002906062eb801482f7175400a41738ba600520b5c5cf002905562e68014829b172c00a410f8b22005207fc58f002903de871840f21a903be72e8014819f1cbc663403b802a15b42af856706ba15c400285d900260cf2002c0150ba60d4c1e380f70e82033c077803b005a09b4002835b112a043a07bcd3d0006033c0778087007700543a084470a8210b422284390e3a000c08e80f7007636c2040c901015d00ee00280811c0626bc7048e170c4200ec31f96ae81ef1d0438e8d571a72239405740ef802603dc00a85d3000a0d6c1ab814d10fa0b6407782132d9209540aa8a0f01fe27d436d41558e8a1d04b97414d802a0d4c01680cf0ba600141ad8741078e36d4136810f84aa1bbc6b040ff802a00b406785d3000a0d6c1a987412d920f1c12a826d0dde35ac6b984111ad1033e07f82a5021e033c001410f802a174c4f5802d085a111421c8ebd1dc250a475440cf81fe51442af819306ba159c1a98741019e11dc0099465021e021c1368e031a7a0f7cbdc83e11756072c4de8d88819f004c2af81930322011c95680ce821f00542e9827481ff) (ReplayFast.packedGroup 6 0x55402b80530fde14041d4822f02da0fa2029c0552f96002401e800303f213c4be5800d0022002401e801306620bb40eb80530a9a02ec0d486d523b1015e02a97cb0022002401e80030026151c17381f9121e13c4198945103ae0a6c02980bb0382476202ad7cb001e002401e8003002601540ec815500ae0b9c47a873b03420ea41a0822f0de60fa202bc15503b2000c00984ff0a1607e40d083e908ca4a4430185fb0d1e1ce41d4830505050156be58011001200f4001801300aa015c0d687ef061e4e04030c81301b5015ebe5800d0022002401e8057060e1fba02bc01308ae15ac286849d01b61b3c36a822504fa058c0db405580120f6a027c52d0cf60f92008c01102ee002401e8013083e0afc4b983ef00ba17cc0278055098e015c0f0840f00d648d411640578022004c15f8009007a25cc02e804f00aa131c20f83ef0be60e1402b822d00c201ae1a58343021e11a40bb839b0aea26b413f4061801200441c280570026000c296804f083e4f3c1f785f1057e1594071812e80af004c001852d007a25cc02e804f083e4bec45d4055883e0cfc0ff80b50555013e00982bf000a0764a2a84bf055d0046004801300aa1a4c95f928100ae003c008954108390046be5804f001a004401e800300260aac0a582e7028638c4183855103c20d5c13481930abe04b202ac01300120154a298783279d015601e8013001249ec0018605043e086420381ed03de601403081732b76515419886db30160152030c28d21fe057478d4055807a0cc40e5928700c1002601e800300260ccc04d806b02e60154365806d2b7607d4022820b28aa0fbc1ce92ad070a23d4004800709e2100a036c0550d96026c0358155002600f4065806d1b6a5ee423482c300b901b604d8055007a004c19980cb03de060c16980bd045a01b2065c0550d96026c0358155007a004c19982d3011e21f4b6488dd031e01b622981090479015604d806b02aa05cc01e801306660b4c13e86db00da563443e96c9031e015494384108137004c01e86cf086501ae01e801306660b4c001809b008a082c1f7808f070a18c447a81ef00d614b41bb80071a5e1d4c40c83f9101e0aa204dc03d00260ccc16980030fce065404d83850a5a037c047806b01ce2074bdc80ca81cf1cec21883f9079e24340ad40df802600f419982d3032a1f9c01f80ca813700f4009833305a606543f3809b2d92032e06f87d08137004c0da81e105a6243c0f7806b05ae09f40c1839304b6147c36086d1084e19dc09083510e3a04d201ec0cb0136116c073837d036608ac13083c90496004c0018087021e05dc06b8ef5065e06cc1e3834f0076011c00997b904260834421803d25821f9c51481d900f5032e12580030196026c009808701d61e949268b9d2f5a2dca065cba50137000c009808701ce026c1c3824b08c2029c116409b81ce026c2d780c70742000c00980cb0496062a065c0cb17ca0a245de40cb85160a1c61a409b8742000c0098087021e0314afb96ad08c2478c053882d01360a24145922d087608b45e383830f622eda04dc0c70742000c0098087018a118405396ad0136118c06583c081cf092c06b80030026039c0438d891b0e3bd4096884327a601bc271800f05c612d4126420b83ea06d60ea81b481cf0904053820b0006004c043846d008a0fbc35581b901ce08e41d096ac8483035c0018013010e3d7444a8ef48417035c009846d041608f62098fe68417004c44a80d70d9e1b5436c820b0422084c12c824104723dbc7b68f731ec23d7c7b2823d076662147b4423983721bbc11c80c70781090612c8f631ffa3ffc120908688db004c001808701ae092c77a4315862a567cadb8736887f363421f444b8896069a235c65f17d9119e1928b1286c30e843898898863701dc92c807906350ae6c0182b908561bac06f84ea8573600c21582b8819f033c2d192d2819f033cac385811641033e39d80cf000d05461b0815122b1117642c93d300b1116e5c6828916e510c63d384312306106c8d544179f923efc20b8eee88b306cc37043d380160f4a112c1bf044a019222bc1e10a364edc28e42f3836e225c17944438ee22ed2083c369072a1a642d586b5076e1ae42218ae5130620bc4568d970f5647a408344119f123e2c2088f9086231cec32b87370dea0c42229c1b900c111260bc83ad0395111e2538cb4888b043c0d98312887b0f1421e8d1d03920a7c5d2443d974a33fc47d8847180e0d6c65a443986ea451a158d0e3056243ca21bc9cd017207fa219c20b066609f2217c1bb1281108679784f51e69107e025804f03fd10661fb80871e290fae1f580d68807243406790530e92415a1f5c3eb2f9600bc97243eb81ae11f491c43b980e6034a185d041085e40ea17ed1b321d6106479042db9e1241e420f9068859f0a5c46b94fb2dbd0abe0e68177101227342ba804b246908d60ea81d31a763c545279803009612fc0e693d70ae9037687a80dd1e3a08d48748419221508d606e82cf1e3a037411a90e9082e440211ad3590c4e3864ad38011001a000c041864f113610740ea814904120b9c17f82230c8a5a120bac15503b215d420e88f70bea0faa0a8c3f707c900e601c82af2d9503760a880dd1e3a107c88540dda1ea1b64c3781e10ca60b6c93a8e1901ba08840ba819309fa068c0d8c175001a)))) (q (q (ReplayFast.packedGroup 6 0x1bd402181a5009a08cc13882670422084c43e88dd07125fec01e404d8dca09c2021c1bb032607340418003035e09c444a808f0086084c43e88dd05ca00f66e581410c52408200ac0090026512ca208216801f004c0018011070a14b4c378005001206ec36c8193039a020c36a829902a2003c00a86e504ce084411f8ddb310601c446e86ef1f1d005602780fc801f088c14083ab0cd1001600481bb02f2004c0028155001e0fa400a81ab01f63b740ba804d002606a200ac1550012004c0bc800f000a004402980550d96005437296852b5200f428181a8807b0154008800f00a6004c36580152d0a56a43728a4f035100560048173002605540dd817907d200f404d80052c42376c03681750a0a05240f689272ef6063418383470176198c00a83f30776104202ac155001206ec0098179001e0fa4029803d013605cc00286db00aa376c0de823304ee141420481da80ab004c0b9800f00a61b6c99d8155001206ec0bc83e90dca5a1402a84bf035101561f681a880a7004c0aa8009037605e41f48005009b1b3c36a803d037619d433c804d033e1a4411889fe807b127401e404d837605e46ed80650a0a00f624c8546801f05cc0048013001e02844d689b92a821a3c36d803d0dca0eb41c4403d82e6003c4dc80a12a821b6c0048155002206ec01e80532bfe0d0c35792470099014e4d6868f014255044dc83ad0c8a249c102820904b201341cf81410bfd013679283bb1dd100f60b98db50176035407481f7041e183c012c1411e21003e2b58011001206ec0d58223050206bc1a6834f0756003c36a80252f9a02ec04e983c804b05cc0aa86d5248e048c29280090376000c009889504264ab448a8211090604fc14282d1119a51743d1814115da2774160400f802600240dd81ab1dba05cc01286db081655040d4800f255900960048013037606ac76e82810ad605540bc9571278e4a443628285002e17c404780cc802300241d381b3078e0d2c1a381bb2db2090c12a83c900260044367944b041254b406a86e52d0a02849e7827100120e9c12a81bb02f20554282809313c9004600483a703660f1c1a583472a260a941218255079205e4009801102aa3b7401281a90dca024c1038d4d0c8a1412012c009074e06cc1e3834b048609540bc801302ea102c4dc86da802302ec0dd81790006064c0f5855b039a0cdc008800d06ca14cc0718f2a80231b941b1854b0df900367798ef11a6e105420d8eed025a3baa004c03d00120e94063802f0366000c00994db297202ec0dc8453068e021c13f83331dd100260068025002200240098270804b00340088009007a004c02c8013267e205a006c053000a07640068055004a132c917804c804b0154012815503b2001402980090026151c29c89d10f06046a02ac025001a014c0049273009a14e4be6404d801a05cc0298011001200f4009822109a2015c1c2930d03521b3c36a954301ba0e7439d8054804b00340aa81d9000a014c004803d0006004c0bb8469004a045c07c84cb014239041988141029d0096006815500a600f40268047004a48d404e82ad00b9009601e8009002200340098547004a05dc0aa81d9013e0fa2026c00d0026151c01e815508d205dc0ec800500a60044116922d06860e0cbd3871d01a601841f4807b093a013403586cb04fd01ae13f86cf0c6e06fa030c00d00a608b41c197a701a60d0c117803c804b05dc0aa81d9000a004c937824d0bf612d451183fa801b05cc029803d002600640068025267e01d416b80570a8e125408d84fd00c1015e1108132804b014c004803d00ae00946da97cc804b005c0aa80250ad61194aa086030be6018402e961f06860d02030c177001a00640aa81d90026045c0d888a6804b05dc0068019002e05540ec800500260fa4265807b0a8e229c282849d2c2e01f40ef81fd037e009202bc0110012004c035800d003205540ec800500a600f4009805700c205dc1f484cb00f6151c45384ff093a4bec0ef84f7004901860ec800500a65bf425484ca80af005c1dc81d902e6014c004803d0026550406e80570752191202bc4650bf6180caa0856b242a1ce429183850a8e13441ce80558806001a029c011001200f4001801300aa05cc0ec8155017a014c0fc81a107d2015c00b929108ca550430185fb0d1e018416281ef124e01f419887390ce20e7c1c2841907c9018699f807504f9015e02a81d9017a004c0aa80090006014c0d083e924e607e403097cc80a702f402b805502aa07640298011001200f40098edd03521b3c36a817d300a0fa493993d72f9902f601e856b00aa00142b780130012004405e8547049a027e27f849d03521b5427b809e817b15ac0aa80050026126403681a90daa19d404fc67900c9026e24f816a80db15bc2b58503026501ae36781a880c3015c0298011001200f400992e5017615340d486cf0daa083a02bc05502aa07640028053001200f40018177139a10dc0c7846905da005c00f809d25f615d402b81f91c820cc202bc5010289015601e80090022015402b817d00c2034c95d9665013e0ea413d830304bd018602a803d0012004402b817d002609f42a6879f01b5015e00986cf0d86181c06d405580120aaa029c00900a60aac02997cb001a0044004803d0006052c71880130a9a0182029d7cb001a003c01e801303b2) (q (ReplayFast.packedGroup 6 0x2fa017c0c5120d00ae692914716ad0076478932503c205ea00dc26d000200dc22c86b30eda1b8c017801b000601040f1803d043e0c741969383195a090c015801d012d01060018219043a0714317832f065a4c044618c83195a0a941158b9d13462d0201ec2510c5e0804c129251260100de33e801a803b600c0018445039e0a4429c8db52ee6459401b8eff02a600747848f9d028500be00d80010eda112c017403b81de025c38782b2805f09b425480010eda1164371803b007a18ac980802f265a1c643a186492f5500be017826d00021db43718459007600f431593010522025c481801080771c94017c26d00021164359826d0076090c00180010eda343c5ce83a10b5e1dac1b088ed005e025c3d58b4105224a0c682403d84da00ec121801b000600043b68d0f173a0e842d7802f168200f414881d3012e0d1409483cd05d100be1218445005e0f14130824b025251bc7ea403d803634145ce85af0742343c00180010eda00f45a081cf064204144ea403d9a1e2d046828b9d0146342201dc01b00021db401d81d3034d00ee13680010eda00ec02083c9065e047408f829f257500ee136826104ce000400d876d056a1a4c01d803d041a010c6878b41010a4a1c35b404386f60a9405b403b865e0f5c1bc83c3069a145c13782112606116200dc26d0006000400d84450eda0a4401e832f003a0474812401b84da00043b6801b00761164021845124f6086410f981b065a4e0a021c26d00021db401d86e30036000c4ed813b0a8e073411b83bd02e2042c481832d062a5d2a01dc76d000200ec2a381a6807700ec109803daa4e09b201dc26d0002073411b981b2ffa0264be583eb0171006e00d986f11ae000c22c86590e5a1a9412a821d05b60cb4085401b91ae49ec1e5801b0a9d00de070916480633b741584025965e33ac4cd965880330b245d74015a7a616d2009c24b103100463978cac801300240008ac30022337c0098b4704c2111414f83c906fa069c1e381011a2a2e9418e8525071a5f72009c01900261f4c3d58df719fd004e0008009002a0a4468a8013174a226456140158032005468940198022337c1ba83711a3a019c60340158022337c101831d001200040d3852500262e945619891024e0cb465a40138022337c0048001074e5d0c11b82a52a2634740e68d1319fe301ca568c8a8023004468e80e9180e0024000828b00262e9414f8b47015202ec7d64013802234740748c07051603fc1ca8ac3001200040098b4701520c4c23a8d15191600dc1cb8d128027065c0088d1d01d2301c14580092a0a33fc34980ad0f0e092c00980111a3a03a460380ad05160e541d88ac30f4a1fdc41680ed048a48cc03f81c5063a10a40f6821480272b0c8f18ad3088d0046561800900020da43b88011168e0a7c5d28013191638cc0798d1280270da45618771001200040088b47053e2e943f68cb50c1212e4628401195860e543b883491916162c6a38011180d00260d98cdf0eda072468e8009168e162c1ca8d47180e2b0c1a48c8b00230a5465a868b0ccd00260e48d1d0366337c1b48ac30eda00245d280130022344a009c1b319be00245d281c91a3a1824628836915861db43f68cb5067212e46454011a8a203cc6454009800206cc66f81fb032e10f467f81f1039e344c15f82f0800b040469840018026000c04380090376004c002810f0062003c000827907361b640088015003200440dd83ab2ab211dca428303081a036a00ac031021e0bac1768469124e0cc2000c03b00260024002800f0062043c00082eb139a063c176846925f601240c286cf124e0092000c0130012001400780310002044c08a85472ab20092000c03b00260024002800f002a00c408781bb02f200041f08ddb08ee0ed4bc8834f075610ec4a78073007a0cc408f814103aa3c1c1c2873b084100f60048013001e0b0c36a960e8003043c038800106aa22d201dc013001200140078031021e06ec140821716d6088c17583ab008e00ec01e8547022e00961988024807b005408781790166061a01dc00904460eac14082eb0026003c01882790db2004400cc33112e60b1c2004011843e022410e400f812a010448a9883042d00362998d2518161c3447d8d04800b0014009800f001a11740098003002200341c2852d001e0014004803b0032011437e40198376620c04781ab00320d6201dc0090376004c06d819901c61ebcbb98db500960a840a481aa801b00540078005001205e4009800d267e04b401d804d007a0d0c1a381af04f6010a026c015001206ec0bc8013042e376c3c287e30dca5a141ae851d30920aaa01ec00d0076004c0048179002a04b4007800503760a64287813d24de17ec01e89ad034a0cf436d959f014a010e3728058807b00340098009027a49bc2878179002a04b4aac800f000a06ec14c8011007a07340da83d104e61cac47c9817043d00f60048223069a004c9378179002a04b499f800f000a06ec14c80112fda0164421809105ca0cc201dc0090376004c99d98530a0d00561a5803a801b0024007800502f2004c00a820b001a0024aac81bb02f2004c0e6840f051e53642b882f2801b0b54a3292870019005600986fc801f001400481bb0532004400180130d9e1b5436c81930ab60734041800f2ab200541b58269027a04dc32886250e72) (ReplayFast.packedGroup 6 0x7840088326802b07840088d1503c2156400886730d260f140dd88810e6a018417b8bae8023078400980030376166c00481b3003a051c00a888120ae1cbc3b08b85113203143eb879129aa004200ec093002500560f081bb0085004e00a8009018a004c00181e1070a00540948fd5000207840dd981b00ca4a9cbb9870e80332fb460a86091789004e0dd80d7004209dc0f09257003a19fc060801500260e1400c801f298a243482b81dd004d008600e801303c206ec33f83172f96035c060801507420e14aeb91e30fb220b4479801f24ce531448685a3098a415c4b5896d03ba2f7c6359049208a413c113866b28a214a4131401f802a0304aeb87d70f2200240f0859b003e1d84a6a8060803f001c00ec1e100261cec0dd867f01ae007c1d480d9003a09ea00fc1e10e7606ec0f680d6803b06ec06b81e10e760ea413b8310803307840dd9543124e19fc06c401583762e3400a801d037607842b380190002069c00f91b92a620e2c9168fcf013204ac035401f8376000422190fc803b00540dd8b8d14e6004c0f083850376078400c876d174a159c0e48bb506d20db45b983a903da007494682df0e4a2d9c14580c8803b2dec02e832523b62d9a00ac1bb171a29cc00981e1070a166c57280150eda072401b8bb4802b00040dd81e100322e940d3801503a6021c3988f17290a0c6200ac16f03762e942cd803c802707841c281bb063a00740098015003e14940ee81d900422eac249800315ca2e343f8836707ba451c03f867d0652606a010c01f03b20774009801d03c20e1487e83a1108e149418e80031cf65f748f1882d04d61dc4919805901d22f7c1958628803f06ec0098001034e0724004876d063a007c5da81071719007e01081bb002600040d381c9003a007cbf680090eda0c740f0838502525d7406291e30fb220b447980cf0656002c7fa867f20a500860dd80130002069c004876d063a166c5398aaf14c6031412b401f802a19f4000801f03c24ee49c686853035007e0dd80130002069c3b6801d063a07841c2859b0012072403680270e7623d4925832b07fa241c017899b04ae020200ac00103c200742a3801501ee020c2da401583c2007a009c1e1003a004c2a38001002a007e4468552802b07842a38015089e079420f83f08027007400981c915761c5c7e74013803a004c000867d004200c43648009000207844b7805b00ee0cd4195801e8063007400980010cfa008400481a73036081c21a844121aa43cc7f5909d227a18543cc805e804306ec2ac92bb2f96229cafd973480270074009855903c206ec17388b5028e0cac98389cd00cd007e38e81bb07a5004e000801f003a07841c281bb0ac6008419582b503ba19f436e8031068e3904bd593a50c360134009403183c206ec2b485670ab206441168495009613ec03a402183c2158c39d833105da0e0c16582bb2e120434163822d2c6600840f0873b0376158c15a81dd0cfa1b7427d803b0a8500860dd856901165c3cabe83af2cda155c01081dd0dc5007e00e81bb0ab2035c95d97cb114e4b7c04c92fb00e610dc07a8387058e55f200ec1e1070a007400f80310002022c02284fb00e201944964075af564e94009407180020074018867d008a007c0f0808b09f6113436e85590ac60efc1c281bb00da009c39d93eb06560ba408c838125760ae2036c1e1037619fc1ec92a6808b00c400e80090002007c0f081bb0ac6011433f946f06be10ac0d386c912dd011600e803101160024000801f040e07841c281bb034e07243648045004e25bc39d830123ce035a022c1e10ab2158c342839924b213642fe82cb06e500c6000801d003e078400ac2130029007e00e81e103ba07640e987930426079c4ed86e2803b07841c28559006207740ec81d3003e0074020c04121c5007e022801f006207640f083850262074c0ec81e100ee293c17781bb00d7092c7f54045803e00c40ec81e1070a06ec0018d8d209900c600f8001000643c482681571e2d007e0f081bb05ce051c17f82fb060e007c018804500d60534227867d279d01ae00081e103760b9c00f814705fe0bec1838031034e01160ec81d3279e0cea018c1e10ca60c6a00fc01f03b2074c018401f8376078433f82e70ab201140a681e500f21714986801f086e0f64c014045808a06ec0f082e700e218c41f7806b00d901c60f081bb0ac60ba4986807900db00040f2404583c206ec2ac856309b6011406d406b884a069a033c1e1037602d2032c1e103761564173946f0e1e007c21b40618022342202dc27d24ae25ba02ccb57020a349202bc0ab0eae279a02ac36d0011014e46e808e805302340458028809f331c63082df192d013692b80770a3900ae56a899d0055012e023812b038e585a01fd2ad122a00fc0ff4049824e2e32022c0792619010e39d845e8073000401c800300820f141c286a3012e2254074837f2e8622e4ba58147087e3df201cc03907ea0004022844f0a8e19d402081cd012e19cc35f8042808b011401c862726ea0fd4000841700820f1404b80e91171011601c8083099a0104021c38504a6025a01cc00121e60fd400084510c7e49ec00081e50a8e114426682fd0c26133c1858039211501061fb8008807b2eacb8284930f9e38e45ce4037872a260c679811116f62e1414a8b6700b623a43b494f5033a))) (q (ReplayFast.packedGroup 6 0x5413281d5007200842338017002209940f4802521c5005e008800b000207a40018087002a07340d18021005a00745a04015802200040f4826503aa004c04b8063039a005400b8041149e0dbc000981a802f00044e681ff2e1e5ee419d88d50525005600884bf099e0aba005c003002e007c00980150e3a5564005800121f1006604090f8802b004400f80172ab20084009800106560a5c00a8019034600d43b6808716ae2ed41c1967d045a318405382890186039200cc10f16ad00563b8801f002e556414b832b0042000400a8ae5021e0e0c176962f006a018c00c805516e5006614b832b03da04ac09c930e802b007c0108019070608b40538001002e043c01a8297065659f43048c57002a311a00cc297065659f43048b06802f008400f83b10026025c0178019002e097457280290c122c4c25c8b06802f004400c802f0026025c00f8001021e068c0c0876d0a8e005c005802916f6008c304802680530ce42bc4023991e2f4c2c18824802f000400f832b07060bb414b822d0046005c04c930d24ee01aa011c01f06560bb4086867d021e00a415681f304390066008801f005e0e54009809700420ec40008b571a4a2ed4087889902520a8c0d1818123c6325c3b68547105a0cac1c182ed097259ec33e8023045a043400c86b3047500be010801f002600c45ab835b061a00bc60a40318026007c010842f02460eac11180c1012e00c45a5835b061a302c38e80d1051642ea018c7710756160c71982bd0e4a00c4589832b052e23249468b0703c60a2494489b12cd22bda018c35b061a02bc4128bd2805f0a2c019402b80020102012c01100c60a7411a402182fe0ec4009800100421ac402b802501763e32012c01106ce004c000876d03461ac46fb87ab105e07341d884b302fe007c0fb869507220a241148f852b3a14e44484021802205fc00980210056000c16c802506a61d0c80d8df903821a4c1448eb507c500ae010800100c6009600f8025052a01540138cf30005009e00985a4804b00941ca801f000a004c56a89c3192e0cac448804f02021f1a012c0130b12162c6874021802600841ca8025051602a46a380230b1620cc56a87a9010e03b2012c01f002630545418cf317a6009402a8bc4804b0a5c19580130002232425c927716ce4e04aac8041012d008600882d900260e540108d2508e6302a010c3950cfa000c00f8013020a1614b828adb0f8e351c4e187c5063a30545e28bd32cb207b425386fb0436093c5b3401f80220014009801f00420b6459083ff004a009c2c288d117bd009e65e8bd90b162342012c0110042000c16c8005002632ec08285850f8e331c616976b1ace089c2568c6a804300145528011010e0ec400980011e2e42c401080970e7635343348007209a376c4864021810e000400f80211e2e07c4002801300020b5444a90d51f1a4a9c0348053005a43f400d83df07a900860028aa5003e008400f800500020c247c64021810e000438d8f16803f00441d88005002600040878181198e2a9400f8cbb1c6631ac1c1822d014e00840e78cbb002a32b2010c01100420c740028013198e00040878aa50762007c65d8e3318d60bb40868383045a06042a3867d004a11ac05880291bdd00960098005198e23ec6564021802200140098cc70002043c55283b1003e32ec7198c6b05da04041ca8369030214940d1876d076e34c44178831010e47a420281cf0e16059c04b86930246363423b8ddb069e0b0c211401f80220004087818103d20754a288039010e050419890c31e22066c4df400f82064092002c011000200140d981a30006080c00981cd118a09d42b0810f065e0bd419b8577010a003c5a581c31625003e81682b711cd00160098001000a33ac557800f165e211c1ba838503e2338c13597030f8a478c4748ad3171a279c66b801505f21db46c882a717da11240124015810e00aa007c011000a2abc0098ceb0002043c0d1876d002a31d4a288ce310f20e14166808700022abc78b803f001e0124826401595ea21441c281f119c5001600180110646000400f81f1071e0b740098015021e068c0c082cd0eda149404380051a4a0da469887ed02022eac176800f06623c42002c011010e000408781810a4a068c3b68323071e1d6400880870002043c0c0852503461db400982bf005a00746878c8306d2001417640158646000400f81f1071e004cc0980150cfa00d417c85770eda58740108009105a20bc56d85ab0d3223a48f4895916ae2d04a7a89a90bee1ca430c805121e50056000801f03e213940098087002a15dc013876d04da015c18f802b87be1bc486a4027810e004cc098323071e0b74b0e882f23d200842998adb0eb200ac6988b41162617dcbdd8101024a1bec34994bf15ed00865a58d971a09005600880870026604c1918001003e07c416e81a303021db4292961d005620bc00a8b4b146e33cc605868b191d005600880010302149404383230026604c0d1876d2c3a20c42028169024e048c41791e9071e34c4080801f03e20b74015858315b62144b548ae516261bec25b84771bb6602c00a8aed28b242b200fc013108e025a00ec001231a3c5c86297b900a6084c03781e6802b004423b834f06860d3410b800103a219aca5984832ffa011c1f340138022000407f81c90345004600980150746) (q (ReplayFast.packedGroup 4 0x1db404b88ff18ea0c341958297171a59f43ae40098002003408780352ab2000c04380010012031478b83331fd500360058007155e002c0038b2f001a001c005801319d5003600880010026001400580071942003c0d382650eda006414a832b0176091c7c38f8f02b2057c00681611ef60074774808d2545003e0058007002e09ac0008013000a002c0038ca1002e0074007801b0a7202ac7c6400f8026002c003800f0031007600980050016001c650801911222fb4054818880330474170871d133640b200bc0110a4a162c0008013000a002c0038ca1039a07a40ea81a3010e025c3b6801918ea115408191fd0f7a1f4c0b28017085900660088001039a068c3b680070016003e14a824917d9001e00880050026000410181b301260cbc0d1827505ea158408783370006001c591800f18d9001e00880010366068c0018013000e025c17c80870406073446281a70a4a043c2bb832f063a024c002801d08aa006200ecb0908723192003c011000206cc0d1800304ea158417a8203065e043c19b809309ca1cec00386a7001e1c8200bc123085d002e0088021003e000400581cd03d2068c0018087002a005c00e802d1682463444a8f16803b004414b832b000207a413281d50026025c0788343059e00aa00bc011001600040f48003010e) (ReplayFast.packedGroup 1 0x3400a800b000e0014650800b000e0004aac800917190006008800b000e338c0098ceb00060004006810f0346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37131 : (runProg 6 (evenMask 217) (s37131,get4 s37131 0) p37131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h40 h60 h63 h76 h80 h84 h88 h102 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7120 u40 40),(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),(R Z4556 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1800,(R Z5479 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z146 8),Z3729,Z7381,(R u8 Z146 8)⟩,⟨(R Z1199 u88 88),(R Z4961 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1995,(R Z5620 u102 102),Z1995,Z1995⟩,⟨(R u49 Z2682 49),Z6500,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R Z4062 u76 76),(R (R Z7469 u16 16) u80 80),Z459⟩,⟨Z1393,(R Z5107 u103 103),Z1393,Z1393⟩,⟨Z2219,(R (R Z5794 u102 102) u103 103),Z2219,Z2219⟩,⟨Z2956,Z6757,Z2956,Z2956⟩⟩,⟨⟨(R Z692 u16 16),Z4232,Z7735,(R Z692 u16 16)⟩,⟨(R u93 Z1531 93),Z5251,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6104,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R (R Z6932 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R (R Z7191 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1042,(R Z4616 u102 102),Z1042,Z1042⟩,⟨Z1838,Z5522,Z1838,Z1838⟩,⟨(R u49 Z2531 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R (R Z7417 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z4996 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2756 u56 56),Z6552,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4110 u60 60) u76 76) u124 124),(R (R Z7488 u16 16) u80 80),(R Z511 u76 76)⟩,⟨Z1416,(R (R Z5135 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2240,(R (R Z5844 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2997,(R (R Z6790 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z748 u16 16),(R Z4336 u102 102),(R Z7775 u40 40),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5286 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6142,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3366,Z6954,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7266 u40 40),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z4699 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1859,(R (R Z5548 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3821,(R (R Z7434 u16 16) u80 80),Z300⟩,⟨Z1344,(R (R Z5031 u76 76) u103 103),Z1344,Z1344⟩,⟨Z2165,(R (R Z5695 u60 60) u124 124),Z2165,Z2165⟩,⟨(R u120 Z2817 120),(R Z6604 u40 40),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z558,Z4148,Z7613,Z558⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5162 u60 60) u102 102) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2279,Z5980,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6847,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5425,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6200,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3437,Z7002,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R Z7345 u40 40),(R u1 Z101 1)⟩,⟨Z1148,(R Z4916 u76 76),Z1148,Z1148⟩,⟨(R u45 Z1886 45),(R (R Z5584 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2617 113),Z6444,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3876,(R (R Z7452 u16 16) u80 80),(R u8 Z359 8)⟩,⟨Z1368,Z5067,Z1368,Z1368⟩,⟨Z2187,Z5733,Z2187,Z2187⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6672,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z585,Z4183,(R Z7667 u88 88),Z585⟩,⟨Z1500,(R Z5214 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3216 63),Z6888,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z934,(R (R Z4503 u60 60) u124 124),Z934,Z934⟩,⟨Z1729,Z5452,Z1729,Z1729⟩,⟨(R u49 Z2490 49),(R Z6264 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,(R (R Z7069 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R Z7137 u40 40),(R u1 Z11 1)⟩,⟨(R u84 Z1024 84),Z4568,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1815,Z5489,Z1815,Z1815⟩,⟨(R u113 Z2518 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3738,(R (R Z7401 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u8 Z1209 8),(R Z4967 u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2000 u40 40),(R Z5627 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2713 113),Z6512,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,(R Z4070 u76 76),(R (R Z7473 u16 16) u80 80),Z478⟩,⟨Z1400,Z5115,Z1400,Z1400⟩,⟨Z2224,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2224,Z2224⟩,⟨(R Z2968 u60 60),(R Z6771 u40 40),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z696,(R (R Z4244 u60 60) u124 124),(R Z7742 u40 40),Z696⟩,⟨(R u93 Z1535 93),Z5262,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3326,(R (R Z6936 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R (R Z7196 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R (R Z6348 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3793,(R (R Z7422 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1321,(R (R Z5004 u76 76) u103 103),Z1321,Z1321⟩,⟨Z2140,(R Z5674 u102 102),Z2140,Z2140⟩,⟨(R u120 Z2771 120),Z6568,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z519,(R Z4116 u76 76),Z7515,Z519⟩,⟨Z1440,Z5141,Z1440,Z1440⟩,⟨Z2246,(R (R Z5860 u60 60) u124 124),Z2246,Z2246⟩,⟨(R u63 Z3012 63),(R Z6820 u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z771 u80 80),Z4350,Z7780,(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z5293,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z6156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3395,Z6966,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R (R Z7296 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1121,(R (R Z4721 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1863,(R Z5557 u102 102),Z1863,Z1863⟩,⟨(R u49 Z2589 49),(R Z6404 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z316,Z3843,(R (R Z7438 u16 16) u80 80),Z316⟩,⟨Z1348,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1348,Z1348⟩,⟨Z2174,Z5711,Z2174,Z2174⟩,⟨(R u120 Z2868 120),(R Z6616 u40 40),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4155 u102 102),(R (R Z7635 u40 40) u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1487 93),Z5173,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5992,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3169,Z6855,Z3169,Z3169⟩⟩,⟨⟨(R Z905 u20 20),(R Z4436 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5433,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2467,Z6224,Z2467,Z2467⟩,⟨Z3454,(R Z7009 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R Z7354 u40 40),(R u65 Z115 65)⟩,⟨Z1155,(R Z4923 u76 76),Z1155,Z1155⟩,⟨Z1931,Z5593,Z1931,Z1931⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6458 u88 88),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3880,(R (R Z7456 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1376,Z5088,Z1376,Z1376⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R u49 Z2907 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4203,(R Z7672 u88 88),(R Z590 u16 16)⟩,⟨(R u29 Z1504 29),Z5222,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6064,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 (R Z3235 u61 61) 63),Z6892,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4520 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1737,Z5458,Z1737,Z1737⟩,⟨(R u49 Z2499 49),Z6284,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3498,(R (R Z7073 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R Z7145 u40 40),(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),Z4583,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1821,(R (R Z5500 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2523 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3759,(R (R Z7408 u16 16) u80 80),Z194⟩,⟨(R u29 Z1255 29),(R (R (R Z4976 u60 60) u76 76) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5640 u60 60) u124 124),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2731,Z6533,Z2731,Z2731⟩⟩,⟨⟨Z495,(R Z4079 u76 76),(R (R Z7478 u16 16) u80 80),Z495⟩,⟨Z1407,Z5122,Z1407,Z1407⟩,⟨Z2231,(R Z5818 u103 103),Z2231,Z2231⟩,⟨Z2982,(R (R Z6782 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z720 u80 80),Z4314,Z7748,(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6126,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,(R (R Z6940 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7201 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),(R (R Z4664 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,Z5532,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z6358,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z3799,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z281⟩,⟨Z1328,(R Z5010 u76 76),Z1328,Z1328⟩,⟨Z2150,(R Z5681 u103 103),Z2150,Z2150⟩,⟨(R Z2785 u102 102),Z6580,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z531,Z4132,Z7551,Z531⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5148 u102 102),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2255,Z5902,Z2255,Z2255⟩,⟨(R Z3023 u60 60),(R Z6831 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z776,Z4374,(R Z7801 u40 40),Z776⟩,⟨Z1606,(R (R Z5304 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2409 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3403,(R Z6980 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R (R Z7302 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1139,(R Z4904 u76 76),Z1139,Z1139⟩,⟨Z1867,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6416,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3850,(R (R Z7443 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1354,(R (R (R Z5048 u60 60) u76 76) u124 124),Z1354,Z1354⟩,⟨Z2178,(R Z5718 u102 102),Z2178,Z2178⟩,⟨(R u120 Z2874 120),Z6636,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z568,Z4162,(R Z7645 u88 88),Z568⟩,⟨(R u93 Z1491 93),Z5181,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z6008,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3183 u61 61),Z6863,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4460 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,(R (R Z6236 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3460,(R (R Z7038 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,Z7363,(R u65 Z125 65)⟩,⟨Z1172,(R Z4932 u76 76),Z1172,Z1172⟩,⟨(R Z1947 u40 40),Z5602,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6466 u88 88),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z429,Z3884,(R (R (R Z7461 u16 16) u40 40) u80 80),Z429⟩,⟨Z1382,(R Z5094 u103 103),Z1382,Z1382⟩,⟨Z2205,(R (R Z5771 u60 60) u124 124),Z2205,Z2205⟩,⟨(R u113 Z2928 113),Z6724,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4216,Z7699,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5230,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6076,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 Z3268 63),Z6898,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u84 Z969 84),Z4527,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1762,(R Z5465 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R (R Z7077 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7177,(R u65 Z25 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4610 u60 60) u102 102) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1828,Z5511,Z1828,Z1828⟩,⟨(R u49 Z2527 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R (R Z7412 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z4986 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z5655 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2751,(R Z6538 u40 40),Z2751,Z2751⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4092 u76 76) u103 103),(R (R Z7484 u16 16) u80 80),(R Z506 u76 76)⟩,⟨Z1411,(R Z5130 u103 103),Z1411,Z1411⟩,⟨Z2236,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2236,Z2236⟩,⟨(R Z2993 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z741,Z4327,Z7757,Z741⟩,⟨(R u29 Z1565 29),(R Z5279 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2381 u102 102),Z6134,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3352,(R (R Z6945 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7245,(R u1 Z43 1)⟩,⟨Z1106,(R (R Z4683 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1855,Z5536,Z1855,Z1855⟩,⟨Z2575,Z6366,Z2575,Z2575⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3813,(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1335,(R (R Z5023 u76 76) u102 102),Z1335,Z1335⟩,⟨Z2157,Z5688,Z2157,Z2157⟩,⟨(R u63 Z2804 63),Z6592,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z554,Z4140,(R Z7589 u40 40),Z554⟩,⟨(R u29 Z1473 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2266 u60 60),Z5964,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6840 u40 40),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4402,Z7826,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1630 u16 16),Z5420,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2435,(R Z6188 u88 88),Z2435,Z2435⟩,⟨Z3427,Z6994,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,Z7325,(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R Z4911 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,(R (R Z5574 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6428,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3868,(R (R Z7447 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,Z5061,Z1358,Z1358⟩,⟨Z2183,(R Z5725 u103 103),Z2183,Z2183⟩,⟨(R u120 Z2883 120),Z6648,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z575,(R (R Z4177 u60 60) u124 124),(R Z7653 u88 88),Z575⟩,⟨(R u93 Z1496 93),Z5208,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,Z6873,Z3206,Z3206⟩⟩,⟨⟨(R u84 Z924 84),(R Z4482 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5447,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),(R Z6248 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3465,(R Z7060 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R Z7371 u40 40),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),(R Z4955 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1989,Z5611,Z1989,Z1989⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z6476 u88 88),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4050 u76 76),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u65 Z446 65)⟩,⟨Z1388,Z5100,Z1388,Z1388⟩,⟨Z2211,(R (R Z5786 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2942,Z6748,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4223 u103 103),Z7714,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6088,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3305 120),Z6916,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z979,(R (R Z4542 u60 60) u124 124),Z979,Z979⟩,⟨Z1786,(R Z5474 u102 102),Z1786,Z1786⟩,⟨(R u113 Z2510 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3528,(R (R Z7081 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z7128,(R u1 Z7 1)⟩,⟨(R u84 Z1018 84),(R Z4559 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1812 u103 103),(R Z5482 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3733,Z7386,(R u8 Z148 8)⟩,⟨Z1200,(R (R (R Z4963 u60 60) u76 76) u124 124),Z1200,Z1200⟩,⟨Z1996,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1996,Z1996⟩,⟨(R u49 Z2700 49),(R Z6502 u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z471,(R Z4063 u76 76),(R (R Z7470 u16 16) u80 80),Z471⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨Z2220,(R Z5797 u102 102),Z2220,Z2220⟩,⟨Z2964,Z6759,Z2964,Z2964⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4241 u60 60) u124 124),Z7739,(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),Z5253,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6106,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,(R (R Z6933 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R (R Z7192 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R Z4628 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1840 u40 40),(R Z5523 u102 102),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2532 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R (R Z7418 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1304,(R Z4997 u76 76),Z1304,Z1304⟩,⟨Z2133,(R (R Z5669 u60 60) u124 124),Z2133,Z2133⟩,⟨(R Z2757 u56 56),Z6556,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z512,(R (R (R Z4111 u60 60) u76 76) u124 124),Z7494,Z512⟩,⟨Z1419,Z5136,Z1419,Z1419⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,⟨(R Z2998 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z750,(R Z4338 u103 103),Z7776,Z750⟩,⟨(R u93 Z1580 93),(R Z5287 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6144,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3368,Z6961,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7275,(R u65 Z64 65)⟩,⟨Z1116,(R (R Z4700 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1860,(R (R Z5551 u102 102) u103 103),Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z6392,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3823,(R (R Z7435 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1345,(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),Z1345,Z1345⟩,⟨Z2166,(R (R Z5699 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u120 Z2820 120),(R Z6608 u40 40),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4151,Z7614,(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5163 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2290 u76 76),(R Z5982 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6848 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4426,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),Z5426,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z6202 u40 40),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3439,Z7003,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,Z7346,(R u1 Z102 1)⟩,⟨Z1149,(R (R (R Z4918 u60 60) u76 76) u124 124),Z1149,Z1149⟩,⟨(R u109 Z1917 109),Z5588,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2626,(R Z6452 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z365 8),Z3877,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u8 Z365 8)⟩,⟨Z1369,Z5068,Z1369,Z1369⟩,⟨Z2188,(R (R Z5735 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6680,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4184,(R Z7668 u88 88),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6048,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 (R Z3232 u61 61) 63),(R Z6889 u88 88),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨Z936,(R (R Z4504 u60 60) u124 124),Z936,Z936⟩,⟨Z1734,(R Z5455 u102 102),Z1734,Z1734⟩,⟨(R u49 Z2493 49),Z6268,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3493,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7138,(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),(R (R Z4577 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1817 u103 103),(R (R Z5491 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3741,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u84 Z177 84)⟩,⟨(R u8 Z1215 8),(R Z4969 u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2001 u40 40),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2714 113),Z6520,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z481,(R Z4074 u76 76),(R (R Z7474 u16 16) u80 80),Z481⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨Z2225,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2225,Z2225⟩,⟨(R Z2970 u60 60),Z6772,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z714,Z4246,(R Z7743 u40 40),Z714⟩,⟨(R u93 Z1536 93),Z5263,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z6114,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3328,(R (R Z6937 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z7197 u16 16) u80 80),Z35⟩,⟨(R u93 Z1077 93),(R Z4643 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5527,Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3794,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u8 Z262 8)⟩,⟨Z1322,(R Z5005 u76 76),Z1322,Z1322⟩,⟨Z2144,(R Z5675 u102 102),Z2144,Z2144⟩,⟨(R u120 Z2773 120),(R Z6570 u40 40),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z521,Z4123,Z7533,Z521⟩,⟨(R u84 Z1441 84),Z5142,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2249,(R (R Z5866 u60 60) u124 124),Z2249,Z2249⟩,⟨(R u63 Z3016 63),(R Z6822 u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4358 u60 60) u124 124),Z7785,(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6164,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3397,(R Z6971 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R Z7298 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z4722 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1864,(R Z5559 u103 103),Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6408,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z320,Z3845,(R (R Z7439 u16 16) u80 80),Z320⟩,⟨Z1349,(R Z5040 u76 76),Z1349,Z1349⟩,⟨Z2175,Z5712,Z2175,Z2175⟩,⟨(R u120 Z2869 120),(R Z6620 u40 40),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4156 u102 102),(R Z7642 u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5996,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3171,(R Z6856 u40 40),Z3171,Z3171⟩⟩,⟨⟨(R Z906 u20 20),Z4442,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5434 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2469,Z6228,Z2469,Z2469⟩,⟨Z3455,Z7016,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7355,(R u65 Z116 65)⟩,⟨Z1158,(R (R Z4928 u76 76) u102 102),Z1158,Z1158⟩,⟨Z1943,(R (R Z5595 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6460 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3881,(R (R Z7458 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1377,Z5090,Z1377,Z1377⟩,⟨Z2199,(R (R Z5750 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u49 Z2908 49),Z6721,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4206,(R Z7677 u88 88),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5227 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6068,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6894,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4522 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1759 u102 102),Z5459,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2500 49),Z6288,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3500,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7152,(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),Z4584,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R (R Z7409 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R u29 Z1261 29),(R Z4977 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2734,Z6534,Z2734,Z2734⟩⟩,⟨⟨Z502,(R (R Z4087 u76 76) u102 102),(R (R Z7480 u16 16) u80 80),Z502⟩,⟨Z1408,(R (R Z5124 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2232,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2232,Z2232⟩,⟨Z2989,(R (R Z6783 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z721 u80 80),Z4318,Z7750,(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5275,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z6128,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3337,(R (R Z6941 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7227 u88 88),(R u1 Z39 1)⟩,⟨Z1091,Z4666,Z1091,Z1091⟩,⟨Z1852,(R Z5533 u102 102),Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z6360,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z3800,(R (R (R Z7427 u16 16) u80 80) u88 88),Z290⟩,⟨Z1329,(R Z5014 u76 76),Z1329,Z1329⟩,⟨Z2151,(R Z5682 u103 103),Z2151,Z2151⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨Z536,Z4134,(R Z7571 u88 88),Z536⟩,⟨(R u29 Z1468 29),(R Z5149 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2257,Z5910,Z2257,Z2257⟩,⟨Z3041,Z6832,Z3041,Z3041⟩⟩,⟨⟨Z830,Z4378,(R Z7805 u40 40),Z830⟩,⟨Z1624,Z5305,Z1624,Z1624⟩,⟨(R u109 Z2412 109),Z6180,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3405,(R Z6981 u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z87,Z3671,(R (R Z7304 u16 16) u80 80),Z87⟩,⟨Z1140,(R Z4906 u76 76),Z1140,Z1140⟩,⟨Z1868,(R Z5564 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2604 113),(R Z6418 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,(R (R Z7444 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1355,(R Z5049 u76 76),Z1355,Z1355⟩,⟨Z2179,(R Z5719 u102 102),Z2179,Z2179⟩,⟨(R u120 Z2877 120),Z6638,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z569,Z4163,(R Z7646 u88 88),Z569⟩,⟨(R u93 Z1492 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6012,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3195,Z6864,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z921 84),Z4470,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6238,Z2478,Z2478⟩,⟨Z3462,(R Z7045 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7364,(R u65 Z126 65)⟩,⟨Z1186,(R (R (R Z4934 u60 60) u76 76) u124 124),Z1186,Z1186⟩,⟨(R Z1948 u40 40),Z5603,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2660 120),(R Z6468 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z434 65)⟩,⟨Z1383,Z5096,Z1383,Z1383⟩,⟨Z2207,(R (R Z5776 u60 60) u124 124),Z2207,Z2207⟩,⟨(R u113 Z2933 113),Z6725,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4218 u102 102),Z7703,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6080,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 Z3274 63),Z6900,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u84 Z970 84),Z4532,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1763 u102 102),Z5468,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2507 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R (R Z7078 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7181,(R u65 Z26 65)⟩,⟨(R u84 Z1039 84),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1832,Z5515,Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R (R Z7414 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4988 u60 60) u76 76) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2752,(R Z6540 u40 40),Z2752,Z2752⟩⟩,⟨⟨(R Z507 u76 76),(R Z4094 u76 76),(R (R Z7485 u16 16) u80 80),(R Z507 u76 76)⟩,⟨Z1412,Z5131,Z1412,Z1412⟩,⟨Z2237,(R Z5830 u103 103),Z2237,Z2237⟩,⟨(R Z2994 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4331,(R Z7769 u40 40),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5280 u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2382,Z6136,Z2382,Z2382⟩,⟨Z3357,Z6946,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7257 u40 40),(R u1 Z44 1)⟩,⟨Z1107,(R (R Z4684 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1856,Z5537,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6368,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3814,(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1336,(R (R Z5024 u76 76) u102 102),Z1336,Z1336⟩,⟨Z2158,(R (R Z5690 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u63 Z2805 63),Z6596,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z555,Z4143,Z7590,Z555⟩,⟨(R u29 Z1474 29),(R Z5158 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,(R (R Z5970 u16 16) u80 80),Z2269,Z2269⟩,⟨(R (R Z3048 u124 124) u127 127),Z6841,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4410 u60 60) u124 124),Z7829,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1631 u16 16),(R Z5422 u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2456 u40 40),Z6192,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3432,Z6995,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R (R Z7335 u40 40) u88 88),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R (R Z4912 u76 76) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1873 45),Z5575,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z6432,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3873,(R (R Z7448 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1359,Z5062,Z1359,Z1359⟩,⟨Z2184,(R Z5726 u103 103),Z2184,Z2184⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6656,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z579,(R (R Z4178 u60 60) u124 124),(R Z7654 u88 88),Z579⟩,⟨(R u93 Z1497 93),Z5210,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6036,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,Z6875,Z3207,Z3207⟩⟩,⟨⟨(R u84 Z925 84),Z4487,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2485 u80 80),Z6252,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3467,Z7061,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R Z7375 u40 40),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),(R (R Z4957 u76 76) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1990,Z5612,Z1990,Z1990⟩,⟨(R u84 Z2670 84),(R Z6478 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4051 u76 76),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z447 65)⟩,⟨Z1389,Z5103,Z1389,Z1389⟩,⟨Z2212,(R (R Z5790 u102 102) u103 103),Z2212,Z2212⟩,⟨Z2946,(R (R Z6749 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4224 u103 103),Z7716,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6092,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3306,(R (R Z6917 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z980,(R (R Z4543 u60 60) u124 124),Z980,Z980⟩,⟨Z1788,(R Z5475 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2511 113),(R (R Z6305 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,Z7100,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7130,(R u1 Z9 1)⟩,⟨(R u84 Z1019 84),(R Z4560 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1813 u103 103),(R Z5483 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z152 8),Z3735,Z7395,(R u8 Z152 8)⟩,⟨Z1203,(R Z4964 u76 76),Z1203,Z1203⟩,⟨(R Z1998 u40 40),(R Z5623 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2705 u61 61),(R Z6504 u40 40),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z472,(R Z4064 u76 76),(R (R Z7471 u16 16) u80 80),Z472⟩,⟨Z1395,Z5110,Z1395,Z1395⟩,⟨Z2222,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2222,Z2222⟩,⟨Z2965,(R (R Z6764 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4242 u60 60) u124 124),Z7740,(R Z694 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),Z6108,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R (R (R Z7194 u16 16) u40 40) u80 80),(R u65 Z31 65)⟩,⟨Z1065,(R Z4630 u103 103),Z1065,Z1065⟩,⟨Z1845,(R Z5524 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2550 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3773,(R (R Z7419 u16 16) u80 80),Z244⟩,⟨Z1307,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1307,Z1307⟩,⟨Z2136,(R (R Z5672 u102 102) u103 103),Z2136,Z2136⟩,⟨(R u120 Z2762 120),Z6560,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z515,(R (R (R Z4112 u60 60) u76 76) u124 124),(R Z7505 u88 88),Z515⟩,⟨Z1425,(R Z5139 u102 102),Z1425,Z1425⟩,⟨Z2242,(R (R Z5850 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2999,(R (R Z6792 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z767,Z4342,Z7777,Z767⟩,⟨(R u93 Z1581 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),Z6148,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3392,Z6962,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R (R Z7294 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1118,Z4702,Z1118,Z1118⟩,⟨Z1861,(R Z5554 u102 102),Z1861,Z1861⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3830,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u8 Z309 8)⟩,⟨Z1346,(R (R Z5034 u76 76) u103 103),Z1346,Z1346⟩,⟨Z2170,Z5700,Z2170,Z2170⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6612 u40 40),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),Z4152,Z7616,(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5166 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5984 u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6849,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,(R Z4433 u102 102),Z883,Z883⟩,⟨(R Z1655 u80 80),(R (R Z5428 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6208,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,Z7351,(R u1 Z103 1)⟩,⟨Z1151,(R Z4919 u76 76),Z1151,Z1151⟩,⟨(R (R Z1920 u102 102) u103 103),Z5591,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2628,(R Z6454 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3878,(R (R Z7454 u16 16) u80 80),(R (R u8 Z374 8) u16 16)⟩,⟨Z1370,(R (R Z5070 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2189,(R (R Z5740 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2893,Z6692,Z2893,Z2893⟩⟩,⟨⟨(R Z587 u16 16),Z4196,(R Z7669 u88 88),(R Z587 u16 16)⟩,⟨(R u29 Z1502 29),Z5217,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R Z6056 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R Z3233 u61 61) 63),Z6890,(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4518 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,(R Z5456 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2496 49),Z6272,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3495,(R (R Z7071 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7139,(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),(R (R Z4579 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,(R (R Z5496 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2521 113),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3756,(R (R Z7404 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4971 u76 76) u103 103),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z2002 u40 40),Z5633,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2719 113),Z6524,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,(R Z4075 u76 76),(R (R Z7475 u16 16) u80 80),Z491⟩,⟨Z1403,Z5117,Z1403,Z1403⟩,⟨Z2229,(R Z5809 u102 102),Z2229,Z2229⟩,⟨Z2978,(R (R Z6779 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z718 u80 80),Z4247,(R Z7744 u40 40),(R Z718 u80 80)⟩,⟨Z1553,(R (R Z5265 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6118,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3331,(R (R (R Z6938 u16 16) u40 40) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R (R Z7199 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R (R Z4662 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,(R (R Z5529 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z6354 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3795,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u8 Z263 8)⟩,⟨Z1323,(R Z5007 u76 76),Z1323,Z1323⟩,⟨Z2145,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2145,Z2145⟩,⟨(R u120 Z2775 120),(R Z6572 u40 40),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z522,Z4124,Z7547,Z522⟩,⟨(R u84 Z1444 84),Z5143,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2251,Z5886,Z2251,Z2251⟩,⟨(R u63 Z3017 63),(R Z6823 u88 88),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4359 u60 60) u124 124),Z7794,(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3399,(R (R Z6974 u40 40) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u65 Z69 65)⟩,⟨Z1131,(R (R Z4723 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1865,(R Z5560 u103 103),Z1865,Z1865⟩,⟨(R u49 Z2591 49),Z6412,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3847,(R (R Z7440 u16 16) u80 80),Z340⟩,⟨Z1350,(R Z5042 u76 76),Z1350,Z1350⟩,⟨Z2176,(R (R Z5714 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u120 Z2871 120),(R Z6624 u40 40),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z564,(R Z4158 u103 103),(R Z7643 u88 88),Z564⟩,⟨(R u93 Z1489 93),Z5176,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),(R Z6000 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u61 61),(R Z6857 u40 40),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4458 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5436,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R (R Z6233 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3456,Z7017,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,Z7360,(R u65 Z117 65)⟩,⟨Z1167,(R (R Z4929 u76 76) u103 103),Z1167,Z1167⟩,⟨(R Z1945 u40 40),Z5596,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6462 u40 40) u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3882,(R (R Z7459 u16 16) u80 80),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1380,Z5091,Z1380,Z1380⟩,⟨Z2203,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6722,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4208,Z7690,Z618⟩,⟨(R u29 Z1506 29),Z5228,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R Z6072 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3264,Z6896,Z3264,Z3264⟩⟩,⟨⟨(R u84 Z967 84),(R Z4523 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1760 u102 102),(R (R Z5461 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2502 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3501,(R (R Z7075 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7156,(R u65 Z23 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4595 u102 102),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1826,(R (R Z5506 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2525 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R (R Z7410 u16 16) u80 80),(R u1 Z213 1)⟩,⟨(R u29 Z1267 29),(R Z4980 u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2090 45),Z5645,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2742,Z6536,Z2742,Z2742⟩⟩,⟨⟨Z503,(R (R Z4088 u76 76) u102 102),(R (R Z7481 u16 16) u80 80),Z503⟩,⟨Z1409,Z5125,Z1409,Z1409⟩,⟨Z2233,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2233,Z2233⟩,⟨Z2990,(R (R Z6784 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z722,Z4320,Z7752,Z722⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5277 u102 102) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2362 109),Z6130,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,(R (R Z6943 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R (R Z7230 u40 40) u88 88),(R u1 Z41 1)⟩,⟨Z1095,Z4667,Z1095,Z1095⟩,⟨Z1853,(R Z5534 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6362,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3808,(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z294 u72 72)⟩,⟨Z1330,(R (R (R Z5018 u60 60) u76 76) u124 124),Z1330,Z1330⟩,⟨Z2153,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2153,Z2153⟩,⟨(R u63 Z2801 63),Z6586,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z550,Z4138,(R Z7577 u88 88),Z550⟩,⟨(R u29 Z1470 29),Z5150,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,Z5942,Z2260,Z2260⟩,⟨Z3045,Z6837,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4379,Z7821,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),(R (R Z5310 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3410,Z6983,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R Z7305 u16 16) u80 80),Z88⟩,⟨(R Z1142 u88 88),(R Z4907 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1869,Z5567,Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R Z6420 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3861,(R (R (R Z7445 u16 16) u40 40) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1356,(R (R (R Z5054 u60 60) u76 76) u124 124),Z1356,Z1356⟩,⟨Z2180,(R Z5720 u102 102),Z2180,Z2180⟩,⟨(R u120 Z2878 120),Z6640,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z573,Z4167,(R Z7651 u88 88),Z573⟩,⟨(R u93 Z1493 93),Z5185,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3196,Z6865,Z3196,Z3196⟩⟩,⟨⟨(R u84 Z922 84),Z4472,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2482,Z6240,Z2482,Z2482⟩,⟨Z3463,(R (R Z7053 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7367,(R u65 Z127 65)⟩,⟨Z1190,(R Z4935 u76 76),Z1190,Z1190⟩,⟨Z1949,(R (R Z5605 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6470 u88 88),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u65 Z440 65)⟩,⟨Z1384,Z5097,Z1384,Z1384⟩,⟨Z2209,Z5777,Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4219 u102 102),(R Z7705 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),Z5233,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z6081,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3280,(R (R Z6902 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨(R u84 Z971 84),Z4534,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1765,(R (R Z5470 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,(R (R Z7079 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R (R Z7188 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z4612 u60 60) u102 102) u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1833,Z5516,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R (R (R Z7415 u16 16) u40 40) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R Z4989 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5657,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2754,Z6541,Z2754,Z2754⟩⟩,⟨⟨(R Z508 u76 76),(R Z4095 u76 76),(R (R Z7486 u16 16) u80 80),(R Z508 u76 76)⟩,⟨Z1413,Z5132,Z1413,Z1413⟩,⟨Z2238,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2238,Z2238⟩,⟨(R Z2995 u124 124),(R (R Z6788 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4332,(R Z7770 u40 40),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R Z6138 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7259,(R u1 Z45 1)⟩,⟨Z1108,(R (R Z4697 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1857,(R (R Z5539 u60 60) u124 124),Z1857,Z1857⟩,⟨(R u49 Z2577 49),Z6376,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3817,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z298 u102 102)⟩,⟨Z1341,(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),Z1341,Z1341⟩,⟨Z2159,Z5691,Z2159,Z2159⟩,⟨(R u63 Z2807 63),Z6600,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z556,Z4146,(R Z7597 u40 40),Z556⟩,⟨(R u29 Z1475 29),(R Z5159 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2270,(R (R Z5972 u16 16) u80 80),Z2270,Z2270⟩,⟨(R (R Z3050 u124 124) u127 127),Z6842,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4411 u60 60) u124 124),Z7830,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1632 u16 16),(R Z5423 u103 103),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6194,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3433,Z6996,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7336 u88 88),(R u1 Z92 1)⟩,⟨Z1146,(R (R Z4913 u76 76) u103 103),Z1146,Z1146⟩,⟨(R u45 Z1879 45),(R (R Z5578 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2615 113),Z6436,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3874,(R (R Z7450 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1360,Z5063,Z1360,Z1360⟩,⟨Z2185,(R Z5727 u103 103),Z2185,Z2185⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6660,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z580,(R (R Z4179 u60 60) u124 124),(R Z7659 u88 88),Z580⟩,⟨(R u93 Z1498 93),Z5211,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6040,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,(R (R Z6886 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z926,Z4492,Z926,Z926⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨(R Z2486 u80 80),Z6256,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3488,Z7066,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3725,Z7377,Z139⟩,⟨(R Z1197 u88 88),(R (R Z4958 u76 76) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1993,(R (R Z5614 u60 60) u124 124),Z1993,Z1993⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z6484 u88 88),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4054 u76 76),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u65 Z452 65)⟩,⟨Z1391,Z5104,Z1391,Z1391⟩,⟨Z2217,(R (R Z5791 u102 102) u103 103),Z2217,Z2217⟩,⟨Z2952,Z6753,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4227,(R Z7733 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5245,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z6096,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3310 120),(R Z6924 u40 40),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z981,(R (R Z4544 u60 60) u124 124),Z981,Z981⟩,⟨Z1789,(R Z5476 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,(R Z7108 u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3543,Z7131,(R u1 Z10 1)⟩,⟨(R u84 Z1023 84),Z4563,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1814 u103 103),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3737,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u8 Z159 8)⟩,⟨(R u8 Z1204 8),(R Z4966 u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1999 u40 40),(R Z5626 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2708 113),Z6508,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,(R Z4067 u76 76),(R (R Z7472 u16 16) u80 80),Z475⟩,⟨Z1396,(R (R Z5112 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2223,(R Z5800 u102 102),Z2223,Z2223⟩,⟨Z2966,Z6768,Z2966,Z2966⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4243 u60 60) u124 124),(R Z7741 u40 40),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),Z5256,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R (R Z6935 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R (R Z7195 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5525,Z1846,Z1846⟩,⟨(R u113 Z2551 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3774,(R (R Z7421 u16 16) u80 80),Z247⟩,⟨Z1316,(R Z5000 u76 76),Z1316,Z1316⟩,⟨Z2139,(R Z5673 u102 102),Z2139,Z2139⟩,⟨(R u120 Z2764 120),Z6564,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z518,(R Z4115 u76 76),(R Z7511 u88 88),Z518⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5140 u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2243,(R (R Z5854 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u63 Z3011 63),Z6801,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z768,Z4344,Z7779,Z768⟩,⟨(R u93 Z1582 93),(R Z5290 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6154,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3393,Z6964,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z1119,Z4704,Z1119,Z1119⟩,⟨Z1862,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6400,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3842,(R (R Z7437 u16 16) u80 80),(R u8 Z310 8)⟩,⟨Z1347,(R Z5037 u76 76),Z1347,Z1347⟩,⟨Z2171,(R (R Z5705 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u120 Z2867 120),(R Z6614 u40 40),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4154 u102 102),Z7617,(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5988,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3158,Z6850,Z3158,Z3158⟩⟩,⟨⟨(R Z904 u20 20),(R Z4435 u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5429,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2466,Z6216,Z2466,Z2466⟩,⟨Z3452,Z7008,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7353,(R u1 Z104 1)⟩,⟨Z1154,(R Z4922 u76 76),Z1154,Z1154⟩,⟨Z1930,Z5592,Z1930,Z1930⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6456 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3879,(R (R Z7455 u16 16) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1374,Z5071,Z1374,Z1374⟩,⟨Z2197,(R (R Z5744 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4200,(R Z7671 u88 88),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R Z3234 u61 61) 63),Z6891,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4519 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,Z5457,Z1736,Z1736⟩,⟨(R u49 Z2497 49),Z6280,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,(R (R Z7072 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,Z7143,(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),(R (R Z4580 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨Z2522,(R (R Z6321 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3758,(R (R Z7406 u16 16) u80 80),(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,(R Z4972 u76 76),Z1254,Z1254⟩,⟨(R u120 Z2073 120),(R (R Z5635 u60 60) u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2726 113),Z6528,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z492,(R Z4078 u76 76),(R (R Z7477 u16 16) u80 80),Z492⟩,⟨Z1406,(R Z5118 u102 102),Z1406,Z1406⟩,⟨Z2230,(R (R (R Z5814 u60 60) u102 102) u124 124),Z2230,Z2230⟩,⟨Z2979,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z719 u80 80),Z4248,(R Z7747 u40 40),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z5270,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,(R (R Z6939 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R (R Z7200 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R Z4663 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5530,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z6356 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3797,(R (R (R Z7425 u16 16) u80 80) u88 88),Z267⟩,⟨Z1327,(R (R (R Z5009 u60 60) u76 76) u124 124),Z1327,Z1327⟩,⟨Z2148,(R Z5678 u102 102),Z2148,Z2148⟩,⟨Z2778,Z6576,Z2778,Z2778⟩⟩,⟨⟨Z528,Z4130,Z7548,Z528⟩,⟨(R u84 Z1450 84),(R (R Z5145 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2253,(R (R Z5894 u16 16) u80 80),Z2253,Z2253⟩,⟨(R u63 Z3018 63),Z6830,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4360 u60 60) u124 124),(R Z7797 u40 40),(R Z774 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z5300 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6174 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3401,(R Z6975 u88 88),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R (R Z7300 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z4724 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1866,(R Z5561 u103 103),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6414,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3848,(R (R Z7442 u16 16) u80 80),Z343⟩,⟨Z1353,(R (R (R Z5044 u60 60) u76 76) u124 124),Z1353,Z1353⟩,⟨Z2177,(R (R Z5717 u102 102) u103 103),Z2177,Z2177⟩,⟨(R u120 Z2872 120),Z6632,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z567,(R Z4159 u103 103),(R (R Z7644 u40 40) u88 88),Z567⟩,⟨(R u93 Z1490 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6004,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u61 61),(R Z6862 u40 40),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z908,(R (R Z4459 u60 60) u124 124),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5437,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R (R Z6234 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R Z7362 u40 40),(R u65 Z118 65)⟩,⟨Z1169,(R Z4931 u76 76),Z1169,Z1169⟩,⟨(R Z1946 u40 40),Z5601,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6464 u40 40) u88 88),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R (R Z7460 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1381,Z5092,Z1381,Z1381⟩,⟨Z2204,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2204,Z2204⟩,⟨(R u113 Z2927 113),(R Z6723 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4212,Z7698,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5229,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6074,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 Z3267 63),Z6897,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4524 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1761 u102 102),(R Z5464 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2505 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,(R (R Z7076 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7173 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4596 u102 102),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1827,Z5509,Z1827,Z1827⟩,⟨(R u49 Z2526 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z218,Z3762,(R (R (R Z7411 u16 16) u80 80) u88 88),Z218⟩,⟨(R u93 Z1281 93),(R Z4981 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2743,(R Z6537 u40 40),Z2743,Z2743⟩⟩,⟨⟨Z504,(R (R Z4091 u76 76) u103 103),(R (R Z7482 u16 16) u80 80),Z504⟩,⟨Z1410,(R Z5129 u102 102),Z1410,Z1410⟩,⟨Z2235,(R Z5826 u103 103),Z2235,Z2235⟩,⟨Z2991,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z724,Z4326,Z7753,Z724⟩,⟨(R u29 Z1564 29),(R Z5278 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z6132,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3351,(R (R Z6944 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7241,(R u1 Z42 1)⟩,⟨Z1096,(R (R Z4682 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1854,Z5535,Z1854,Z1854⟩,⟨Z2574,Z6364,Z2574,Z2574⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3811,(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1333,(R (R Z5022 u76 76) u102 102),Z1333,Z1333⟩,⟨Z2156,(R Z5685 u103 103),Z2156,Z2156⟩,⟨(R u63 Z2802 63),Z6588,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z551,Z4139,Z7581,Z551⟩,⟨(R u29 Z1471 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2263 u60 60),Z5956,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6839,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4383,Z7823,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1629 u16 16),Z5418,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6186 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3413,Z6992,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7306 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R Z4910 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1870,(R (R Z5569 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z6424,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3866,(R (R Z7446 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,⟨Z2182,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2182,Z2182⟩,⟨(R u120 Z2880 120),Z6644,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z574,Z4170,(R (R Z7652 u40 40) u88 88),Z574⟩,⟨(R u93 Z1495 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6020,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3205,Z6868,Z3205,Z3205⟩⟩,⟨⟨(R u84 Z923 84),Z4476,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),Z6244,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3464,Z7059,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7370 u40 40),(R u65 Z128 65)⟩,⟨Z1193,(R Z4952 u76 76),Z1193,Z1193⟩,⟨(R Z1950 u40 40),Z5610,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u84 Z2664 84),(R Z6472 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3963 u60 60) u124 124),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z441 65)⟩,⟨Z1385,(R (R Z5099 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2210,(R (R Z5780 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2939 113),Z6738,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4220 u102 102),Z7713,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1526,Z5237,Z1526,Z1526⟩,⟨Z2329,Z6084,Z2329,Z2329⟩,⟨(R u120 Z3304 120),(R Z6905 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u84 Z972 84),Z4535,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1770,(R (R Z5473 u102 102) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3527,(R (R Z7080 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4615 u102 102),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1834,(R (R Z5518 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R (R Z7416 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z4993 u76 76) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2755 u56 56),Z6544,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4109 u60 60) u76 76) u124 124),(R (R Z7487 u16 16) u80 80),(R Z509 u76 76)⟩,⟨Z1414,Z5133,Z1414,Z1414⟩,⟨Z2239,(R (R Z5840 u60 60) u124 124),Z2239,Z2239⟩,⟨(R Z2996 u124 124),(R (R Z6789 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4334 u102 102),(R Z7774 u40 40),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5283 u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2384 45),(R Z6140 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3361,Z6952,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7265 u40 40),(R u65 Z62 65)⟩,⟨Z1111,(R (R Z4698 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1858,Z5545,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6384,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3820,(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨Z1343,(R (R Z5027 u76 76) u102 102),Z1343,Z1343⟩,⟨Z2164,Z5693,Z2164,Z2164⟩,⟨(R Z2810 u56 56),(R Z6602 u40 40),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z557,Z4147,Z7598,Z557⟩,⟨(R u29 Z1477 29),(R Z5160 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z5976,Z2273,Z2273⟩,⟨(R Z3051 u127 127),Z6843,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4412 u60 60) u124 124),Z7831,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z5424,Z1639,Z1639⟩,⟨(R Z2458 u16 16),Z6196,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3434,(R Z7001 u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,Z7344,(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R Z4915 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1880 45),Z5579,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2616 113),Z6440,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3875,(R (R Z7451 u16 16) u80 80),(R u8 Z356 8)⟩,⟨Z1362,(R Z5064 u102 102),Z1362,Z1362⟩,⟨Z2186,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2186,Z2186⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6668,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z581,(R (R Z4180 u60 60) u124 124),(R (R Z7660 u40 40) u88 88),Z581⟩,⟨(R u93 Z1499 93),(R Z5213 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z6887,Z3209,Z3209⟩⟩,⟨⟨Z927,(R (R Z4502 u60 60) u124 124),Z927,Z927⟩,⟨Z1723,(R (R Z5451 u60 60) u124 124),Z1723,Z1723⟩,⟨(R Z2487 u80 80),Z6260,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3489,(R (R Z7068 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3726,Z7380,Z141⟩,⟨(R Z1198 u88 88),(R Z4960 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1994,(R Z5618 u102 102),Z1994,Z1994⟩,⟨Z2681,Z6496,Z2681,Z2681⟩⟩,⟨⟨Z455,(R Z4055 u76 76),(R (R Z7468 u16 16) u80 80),Z455⟩,⟨Z1392,(R Z5106 u102 102),Z1392,Z1392⟩,⟨Z2218,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z2218,Z2218⟩,⟨Z2953,(R Z6756 u40 40),Z2953,Z2953⟩⟩,⟨⟨Z671,Z4231,Z7734,Z671⟩,⟨(R u93 Z1530 93),(R Z5249 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6102,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6925,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z988,Z4547,Z988,Z988⟩,⟨Z1799,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3533,(R Z7113 u88 88),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37131 ok37131)
