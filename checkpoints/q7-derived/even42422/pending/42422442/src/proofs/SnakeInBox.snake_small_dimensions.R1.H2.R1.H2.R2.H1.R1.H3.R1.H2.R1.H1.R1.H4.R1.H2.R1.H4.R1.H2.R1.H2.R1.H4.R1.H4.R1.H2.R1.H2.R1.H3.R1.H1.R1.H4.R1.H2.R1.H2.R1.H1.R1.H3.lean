import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s41731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 118753161936944) (lf 57349)) (node (lf 100617059360903) (lf 774711505488019486) (lf 100617059360903) (lf 100617059360903)) (node (lf 12396716473473078755400) (lf 891797947766325260) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9224444023324234301610) (lf 1153002877594271752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342520455) (lf 3424633) (lf 1153049061244076102) (lf 11342520455)) (node (lf 62125695688749) (lf 17047027838) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 140754333892628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129722695729) (lf 76971183046668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 131954482937968) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 7822320302841473335342) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1098969578946330662) (lf 8389369885) (lf 8389369885)) (node (lf 7986913369) (lf 1153040261392826382) (lf 7986913369) (lf 7986913369))) (node (node (lf 10478020865789331144716) (lf 17046683715) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99135754527527676485877828) (lf 139654889193596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 140754334302278) (lf 7852597349) (lf 7852597349)) (node (lf 3416479) (lf 1153040261929697302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3244369) (lf 1062968266563715120) (lf 1597579)) (node (lf 3154485291) (lf 918834390145531934) (lf 3154485291) (lf 3154485291)) (node (lf 64327135158341) (lf 698140415144149006) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127639725) (lf 74771354484744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3506559) (lf 1071986461069115472) (lf 1155085)) (node (lf 134702859460757) (lf 1008923975550238806) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 1071941933532561430) (lf 6510288981) (lf 6510288981)) (node (lf 7986913395) (lf 8707836057283482812428) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 11677319203) (lf 117110136348821) (lf 117110136348821)) (node (lf 581699) (lf 17047126142) (lf 581699) (lf 581699)) (node (lf 778327) (lf 129752774836272) (lf 778327) (lf 778327)) (node (lf 2089211) (lf 140747420860436) (lf 2089211) (lf 2089211))) (node (node (lf 10671546511) (lf 1080980471888609364) (lf 10671546511) (lf 10671546511)) (node (lf 13758980235) (lf 90170356359204) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1130531064315183192) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 140748494766116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 1098987168514752580) (lf 10000343173)) (node (lf 130303739125925) (lf 900814494748966956) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269854716114) (lf 1062934733740933134) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298226494919463764140) (lf 8707754990291166740488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472325) (lf 1080949679992627228) (lf 1153052360986968152) (lf 13758472325)) (node (lf 1107989974220062870) (lf 1008906383632629804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778333) (lf 90170356006948) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 7969732108252646506510) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145171) (lf 112163273736268) (lf 118209782145171) (lf 118209782145171)) (node (lf 6912925767) (lf 17047142526) (lf 6912925767) (lf 6912925767)) (node (lf 1585320401457348688) (lf 118755510911044) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513899808129212) (lf 140747421122580) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1400995) (lf 7822131141761518780444) (lf 1400995) (lf 1400995)) (node (lf 130305886871693) (lf 85221278515208) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 1130538761970434152) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 8560262117887677497380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1108015258624950340) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 116560313516116) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038939215151126) (lf 137998641954836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 1153051256106614792) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 1135014319085289502) (lf 11745222795) (lf 11745222795)) (node (lf 1564827) (lf 9371954890327439704108) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 91269867372582) (lf 1728715) (lf 1728715)) (node (lf 7986798679) (lf 1044913185855406094) (lf 7986798679) (lf 7986798679))) (node (node (lf 729111) (lf 13690830883) (lf 729111) (lf 729111)) (node (lf 48933703852103) (lf 138552156323916) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 108862053679174) (lf 1925349) (lf 1925349)) (node (lf 141304359002337) (lf 891795194289618966) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436549) (lf 1144013271868620828) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449665551) (lf 1107970729612066824) (lf 7449665551) (lf 7449665551)) (node (lf 128108474212521) (lf 140754334679156) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178801) (lf 7969885243834116915238) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 17180426288) (lf 155659)) (node (lf 8486322021408760414342) (lf 1134999475678314526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5704933395) (lf 972862741059141644) (lf 5704933395) (lf 5704933395)) (node (lf 68726792478765) (lf 8707538817509052563464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 110512261111941) (lf 3375485) (lf 1153056757825585222) (lf 110512261111941)) (node (lf 167133284016172) (lf 1008916278968844360) (lf 167133284016172) (lf 167133284016172)) (node (lf 9076798002144061472918) (lf 85222217875478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312605488510795824) (lf 972854491232108556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 11543085091) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 8855392014166615818286) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 140748629696550) (lf 15101304989) (lf 15101304989)) (node (lf 974937) (lf 675621311187435540) (lf 974937) (lf 974937))) (node (node (lf 85837127663780156267462668) (lf 963880284506996808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119310502125705) (lf 8855446071655795523656) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 138004279394384) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 1153051257046138902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342675) (lf 1062977062656868400) (lf 1089541)) (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 1130494775464869902) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057823917) (lf 140746615554056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42333143932933) (lf 878288799225069596) (lf 1108016358136594512) (lf 42333143932933)) (node (lf 1098981675319574676) (lf 1144046258022760560) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794713) (lf 1130538756467507222) (lf 794713) (lf 794713)) (node (lf 16443662547) (lf 1153051256375050252) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519248530) (lf 900815593925050414) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1663171) (lf 954875283268862028) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 134150821412912) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 1044916484390289428) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140077751713934) (lf 1080981571400237142) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388921925) (lf 698134917183275016) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274535) (lf 1130537661385048152) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 8707755005684329529380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 129749620490308) (lf 11074183301)) (node (lf 1062952877763674276) (lf 1080958479844114476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269653364884) (lf 1107970730014720014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826572574767) (lf 1044909887320621064) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 107213659291678) (lf 8781713156148537688168) (lf 95118293049477)) (node (lf 1007677) (lf 117659287601196) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 1130522264732368932) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 9002749776382260445198) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145159) (lf 1491107) (lf 118209782145159) (lf 118209782145159)) (node (lf 118210990497927) (lf 963882482657837132) (lf 118210990497927) (lf 118210990497927)) (node (lf 17248821471) (lf 138004279394372) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902398014) (lf 1153049057888632852) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1315106069726666786) (lf 11275567132) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1062970472097464460) (lf 85221278613512) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 8781695104366632828964) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3359083) (lf 1062958370958999622) (lf 13355786375)) (node (lf 96218744414351) (lf 109963377967176) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 137998642053140) (lf 135804250415315) (lf 135804250415315)) (node (lf 1080995317913796782) (lf 1152999579327774732) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938911371) (lf 1376419) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056371) (lf 963870387493060654) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 891803996086911014) (lf 1663131) (lf 1663131)) (node (lf 135805995245751) (lf 891790796914212878) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 729097) (lf 14227767363) (lf 729097) (lf 729097)) (node (lf 48933166964745) (lf 131955623329876) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 1044943975603830854) (lf 1925351) (lf 1925351)) (node (lf 141304291885296) (lf 140747555242006) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8412526037914533249156) (lf 116558702215196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920488879407022094) (lf 698136016963354636) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8855486620552901755048) (lf 639585918440816648) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 1044926379995037734) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1062958370958917680) (lf 1204357)) (node (lf 128104447402121) (lf 9297933719155262193694) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 1062934733606715404) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429645) (lf 7969732104954111623176) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1006739467) (lf 3473789) (lf 1098997064119550032) (lf 1006739467)) (node (lf 12282388627) (lf 954875282463555660) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 1130512368188047382) (lf 5973401685) (lf 5973401685)) (node (lf 141303419363561) (lf 8560181039900245147660) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46731190509587) (lf 900827139401121836) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819292319) (lf 1491124) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 108862053597232) (lf 16980353229) (lf 16980353229)) (node (lf 860249) (lf 1153003977911222292) (lf 860249) (lf 860249))) (node (node (lf 121506572181645) (lf 1144024269602144328) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303624) (lf 9298113888429124780108) (lf 118760746303624) (lf 118760746303624)) (node (lf 6778560549) (lf 130852286480464) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 8781397866791225835556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 1108015258624950320) (lf 4630585349)) (node (lf 1417261) (lf 139648580960286) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 891797947900542990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127590605) (lf 1044909887320522760) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 783715955829489692) (lf 8781695132953935151192) (lf 9887797121270128132100)) (node (lf 100617327796375) (lf 12081004588) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 90170355744804) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 6051207674188580175886) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 1144031965176905814) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 17181138992) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 8560181044298291658772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843357) (lf 1080987068958376032) (lf 1843357) (lf 1843357)) (node (lf 59928551710733) (lf 698139315229851656) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798663) (lf 140751984877656) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 1153030367264423972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 17180524612) (lf 1543577607)) (node (lf 1062952877763625100) (lf 11678318638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106488855) (lf 698140415546802196) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449927727) (lf 140746615816200) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046286980775231620) (lf 10603749406) (lf 9076897090125446414440) (lf 7527046286980775231620)) (node (lf 94905178124558540946620442) (lf 139649520484396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1130533259848810532) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 7969741115451901263886) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 109964250497096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035937878814244998) (lf 123158724870216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17248821465) (lf 138004682096708) (lf 17248821465) (lf 17248821465)) (node (lf 141304358953183) (lf 738672807629848598) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 95119098552453) (lf 1134999475544096796) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436432399) (lf 1044920334828765192) (lf 5436432399) (lf 5436432399)) (node (lf 7584161893) (lf 140754334613612) (lf 7584161893) (lf 7584161893)) (node (lf 3260711) (lf 91264834207782) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 140750776565830) (lf 11208417415)) (node (lf 131403384938639) (lf 131953610522736) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 1044920335634071572) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 1153002877862707212) (lf 1974385) (lf 1974385))) (node (node (lf 1171597) (lf 109964250382408) (lf 1171597) (lf 1171597)) (node (lf 9224227824150015983770) (lf 112161863598126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 972868789379727398) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 972855590743834638) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 15033720928) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 131955757547606) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1071965573368102982) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1153030366324899862) (lf 3162371) (lf 3162371))) (node (node (lf 1324114368627269666) (lf 138548935098396) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7583965261) (lf 738675560435449868) (lf 7583965261) (lf 7583965261)) (node (lf 7449976939) (lf 5534689829625983565832) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 8560262118987189125158) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 129749620490288) (lf 1204359)) (node (lf 1044928033423917192) (lf 12080889886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134419) (lf 1130537656284774412) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091627) (lf 7305658325498614562824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3383707) (lf 1071984262045827152) (lf 11476787339)) (node (lf 99517816152213) (lf 1135019267558703180) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 1044920335768289302) (lf 5973401673) (lf 5973401673)) (node (lf 140753663541484) (lf 1044912086343876620) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670547) (lf 1008913530458210348) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325151) (lf 14362771542) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 118757658394672) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 747678907372978196) (lf 1040507) (lf 1040507))) (node (node (lf 10551960965571011592206) (lf 1008918479804039244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127557845983368) (lf 8265105231896812109908) (lf 127557845983368) (lf 127557845983368)) (node (lf 16443613413) (lf 135250333057104) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 891802890871013412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 972886377069330500) (lf 2483200005)) (node (lf 59926672416781) (lf 9372080983420424912926) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470319253) (lf 972862741193359374) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298240007368016167116) (lf 140746615717896) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112710479093899) (lf 900827138327379996) (lf 8781713147352444665944) (lf 112710479093899)) (node (lf 855784546461073558) (lf 1080962878159061036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159866687700) (lf 891802896575283236) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852679253) (lf 738668407435853838) (lf 7852679253) (lf 7852679253))) (node (node (lf 5838659591) (lf 1474595) (lf 5838659591) (lf 5838659591)) (node (lf 97926681115941660810297348) (lf 14362787926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 138001997414468) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 1062930883168305172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 756691609286066204) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 747682759421771784) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 1071984265065775208) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1071946878650286116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 1098997064119550020) (lf 2617368583)) (node (lf 61026184060943) (lf 12215287976) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426781003799) (lf 1130494775867523092) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192090799) (lf 9002983960264349253640) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3154239495) (lf 918841536971112478) (lf 1153056760509939822) (lf 3154239495)) (node (lf 1548443) (lf 9298077842039919706156) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130537657895387172) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 140747018207246) (lf 2023543) (lf 2023543))) (node (node (lf 188437) (lf 13422362659) (lf 188437) (lf 188437)) (node (lf 44535120453701) (lf 116561923440716) (lf 44535120453701) (lf 44535120453701)) (node (lf 827427) (lf 135248185573444) (lf 827427) (lf 827427)) (node (lf 9445881521099733975230) (lf 1153012774138593302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130181) (lf 7527046286976412385308) (lf 125905424130181) (lf 125905424130181)) (node (lf 6376005647) (lf 1071941932593037320) (lf 6376005647) (lf 6376005647)) (node (lf 132506789404841) (lf 1130538762373087342) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359023) (lf 91264834371622) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1153040265150922822) (lf 1122313)) (node (lf 1071952929991475342) (lf 14362673238) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 1071941933398343700) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 7969732107153134878732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 116561320149076) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 131953073193006) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1062940781927301158) (lf 8389369941) (lf 8389369941)) (node (lf 1112522164304265398) (lf 140747018469390) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 16107724912) (lf 1269899) (lf 1269899)) (node (lf 57730333810761) (lf 138553498501216) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 1107994370387132486) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 1071939182068891670) (lf 3260675) (lf 3260675))) (node (node (lf 96218610196615) (lf 9298077833243826683932) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750395977) (lf 85221546786828) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726059) (lf 666607517010395144) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 9076861025044543668262) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 127550328700976) (lf 155653)) (node (lf 127005875364007) (lf 11275583518) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 675614714117668872) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3449251) (lf 9076861042636729712710) (lf 13490004103)) (node (lf 167129056133164) (lf 918844286421270600) (lf 167129056133164) (lf 167129056133164)) (node (lf 8191327264458147414166) (lf 738675561106538518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129722499121) (lf 972854491231944716) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 138551552704636) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 8855337970971087274030) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1130537658029604902) (lf 15101305045) (lf 15101305045)) (node (lf 974965) (lf 1153049057485979662) (lf 974965) (lf 974965))) (node (node (lf 10478164980977407000588) (lf 17047249022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 7822338331533634011208) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 118757658394704) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 1153049058022850582) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1071975465952673840) (lf 1335443)) (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 46734814781461) (lf 1130485979371716622) (lf 46734814781461) (lf 46734814781461)) (node (lf 130307900154029) (lf 891787497708060680) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 24740957888523) (lf 13087604771) (lf 1099008059235991632) (lf 24740957888523)) (node (lf 134702322458773) (lf 1080981569588297814) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1130534358420930582) (lf 5973385289) (lf 5973385289)) (node (lf 7852679251) (lf 1153040261258608652) (lf 7852679251) (lf 7852679251))) (node (node (lf 117110136283269) (lf 11678277678) (lf 117110136283269) (lf 117110136283269)) (node (lf 614467) (lf 918844287226576968) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 138004547862576) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 891794094777991188) (lf 2056435) (lf 2056435))) (node (node (lf 14966579351) (lf 1135023667417153620) (lf 14966579351) (lf 14966579351)) (node (lf 15772246155) (lf 129752774959212) (lf 15772246155) (lf 15772246155)) (node (lf 7449944167) (lf 1130533263338471512) (lf 7449944167) (lf 7449944167)) (node (lf 3244303) (lf 891802891542118436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 140750776483908) (lf 11074084997)) (node (lf 130304812884133) (lf 918828893258481708) (lf 130304812884133) (lf 130304812884133)) (node (lf 990910679573217428) (lf 1071941932995690510) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298240007367613317292) (lf 8781541966586139164680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11611119757) (lf 1080971123422527516) (lf 9076897081329353392216) (lf 11611119757)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 90168208523300) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 8560027918612425900046) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 123158390014048) (lf 100615985488007) (lf 100615985488007)) (node (lf 5839052807) (lf 963880283634581576) (lf 5839052807) (lf 5839052807)) (node (lf 1585320401457315920) (lf 138003205521476) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9335178535360133824700) (lf 8781623037976501747732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 9297870667660967264284) (lf 1466531) (lf 1466531)) (node (lf 129757137707210) (lf 137997836648456) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040911015) (lf 140754334580840) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 8707836070477622345764) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 140753326932036) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 123157383282784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511405016791359471638) (lf 891797948303196180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203773452463) (lf 1153052355618258952) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 94569275613228) (lf 10671480967) (lf 10671480967)) (node (lf 2056383) (lf 12081020974) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 137999849750566) (lf 2056403) (lf 2056403)) (node (lf 69826975260759) (lf 1062927584633323534) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 172041) (lf 13690830915) (lf 172041) (lf 172041)) (node (lf 57729796874311) (lf 139651667968076) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 138001997496390) (lf 1990885) (lf 1990885)) (node (lf 141304358904033) (lf 82468741349398) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6641602578041397330052) (lf 12215091228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12322920488879407054918) (lf 1130538755527983112) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 132506789159081) (lf 140754334695542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211569) (lf 8560181054193896308774) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 108857020432432) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 94568603549726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7718232147) (lf 1130522263121756172) (lf 7718232147) (lf 7718232147)) (node (lf 68727060930637) (lf 1153003977105915912) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490266249) (lf 3391869) (lf 1044953867785797712) (lf 13490266249)) (node (lf 12282405043) (lf 1080973873006903368) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 85222218039318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312605488242360368) (lf 140746884153356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341871) (lf 8855401021365870575662) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 140754334040102) (lf 14832804045) (lf 14832804045)) (node (lf 7852597337) (lf 675621313334919188) (lf 7852597337) (lf 7852597337))) (node (node (lf 10537312397) (lf 1080973874818842696) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147913) (lf 9372026963314640552008) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 129752774836304) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 1153052356557783062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3375445) (lf 1071984262045827120) (lf 872488965)) (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 85221681004558) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091597) (lf 891787497708224520) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217674757) (lf 92369916755996) (lf 140753461166160) (lf 42334217674757)) (node (lf 1098977826827436180) (lf 95669054717996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729161) (lf 140754333909014) (lf 729161) (lf 729161)) (node (lf 16443662515) (lf 6051198666989325418510) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 900827139535339566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1728707) (lf 963882482523619404) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 138005084799024) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347516) (lf 1062930883168206868) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302685) (lf 1135024766928781398) (lf 1302685) (lf 1302685)) (node (lf 44535388921869) (lf 1130480481410842632) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986864231) (lf 1130538760896692312) (lf 7986864231) (lf 7986864231)) (node (lf 3391773) (lf 8781541981979301953572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 738671712145571973) (lf 3375457) (lf 130849266335812) (lf 738671712145571973)) (node (lf 1062944631225090188) (lf 1135001675372658732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854716052) (lf 1130538755930636302) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584210991) (lf 1062924286098538504) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093893) (lf 878296495940796446) (lf 9076861061328427384936) (lf 112710479093893)) (node (lf 516139) (lf 123156845821996) (lf 516139) (lf 516139)) (node (lf 680011) (lf 1044925283906158628) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 9076536752677232869390) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 819742003734659206) (lf 1491011) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 127008023044231) (lf 112163608428616) (lf 127008023044231) (lf 127008023044231)) (node (lf 141302345474265) (lf 129752774836292) (lf 141302345474265) (lf 141302345474265)) (node (lf 14093884496544365527102) (lf 9076861015148939018260) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348923200854310916) (lf 900812294920405020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970472097464460) (lf 137997836746760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9076870068535266164902) (lf 1108015261108060268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 9076843009546522525732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3391851) (lf 1071965570347958342) (lf 10134610055)) (node (lf 131403384971431) (lf 112162401222732) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 972862741596012564) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788374702) (lf 666609715228344332) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 96217938911367) (lf 1376323) (lf 96217938911367) (lf 96217938911367)) (node (lf 1400987) (lf 1080963977804906542) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130512369261789222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323415) (lf 7969885230639977381902) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261056275651919880) (lf 14228676692) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57729259986953) (lf 138552693194836) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1130531063107223622) (lf 1990887) (lf 1990887)) (node (lf 141304291885280) (lf 891795194960723990) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12322920488879004368910) (lf 698139315498287116) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1049465172316979368) (lf 7305550239107557474312) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506491) (lf 1062940778772955174) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 140750776483888) (lf 1335429)) (node (lf 128104447385737) (lf 95668115193886) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309199059) (lf 1130533258238197772) (lf 16309199059) (lf 16309199059)) (node (lf 68726792233005) (lf 9076536749378697986056) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 3506557) (lf 1108004263508508752) (lf 9597722763)) (node (lf 16308953267) (lf 963882481718313036) (lf 16308953267) (lf 16308953267)) (node (lf 5973401685) (lf 85222218137622) (lf 5973401685) (lf 5973401685)) (node (lf 141303419347177) (lf 8707754992490189996044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946329093) (lf 918828892922937388) (lf 1946329093) (lf 1946329093)) (node (lf 17114325175) (lf 13423247432) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 138001997414448) (lf 14832738461) (lf 14832738461)) (node (lf 1693418338862825560) (lf 7305649324896429572116) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 8117414155484147122316) (lf 954875284275494988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127556839325832) (lf 9298122895628379537484) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906709733) (lf 138004682096720) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 891802890870849572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 140753326932016) (lf 1409392645)) (node (lf 26941055131661) (lf 9298077834343338311710) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400518164) (lf 1130512367651176462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104127590573) (lf 1062924286098440200) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537246859) (lf 878297595318222876) (lf 9003056061838852423768) (lf 10537246859)) (node (lf 135801968418967) (lf 900818893063913516) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622493385) (lf 90170355908644) (lf 123709622493385) (lf 123709622493385)) (node (lf 9224480056519836713138) (lf 675618014800035854) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 1080971124630487086) (lf 2080563219) (lf 2080563219)) (node (lf 97926681115943860034904130) (lf 13423263816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 17181925424) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719085) (lf 1153030366190682132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15033680028) (lf 1144037463741677664) (lf 15033680028) (lf 15033680028)) (node (lf 59928820162629) (lf 698140414741495816) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 140754334449752) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 972867685371740196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 1044953867785797700) (lf 2617319431)) (node (lf 1433647) (lf 900815594260594734) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 1130485979774369812) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523735087) (lf 8560262102494514708488) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 13087522846) (lf 9076870070726705397868) (lf 1171471)) (node (lf 1564861) (lf 7527172396562072010796) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1071946881670430756) (lf 1810635) (lf 1810635)) (node (lf 1135041812513849524) (lf 1153012773601722382) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870386419851398) (lf 117660831891542) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8486466154191170060422) (lf 131954818023496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942040) (lf 134150821412932) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358887647) (lf 1153011674626949142) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125905692598437) (lf 1144006674798854172) (lf 125905692598437) (lf 125905692598437)) (node (lf 6376005703) (lf 1130531058946473992) (lf 6376005703) (lf 6376005703)) (node (lf 7584161865) (lf 1099009161364930670) (lf 7584161865) (lf 7584161865)) (node (lf 3309863) (lf 972868784883105830) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 8560262136579375169606) (lf 13355901063)) (node (lf 131404458745999) (lf 13423149128) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441649815) (lf 1130531059751780372) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 1153003977374351372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171593) (lf 112161460944931) (lf 1171593) (lf 1171593)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1130522264866586662) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365782) (lf 1044913185855504398) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 57730333745221) (lf 138552827412566) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 972859988790345750) (lf 3187075) (lf 3187075))) (node (node (lf 10847144907794593103878) (lf 139648446742556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223433) (lf 1130493675819008012) (lf 6510223433) (lf 6510223433)) (node (lf 109412288176133265261412394) (lf 666607514862911496) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195205) (lf 8781623047872106397734) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 130849266335792) (lf 1335431)) (node (lf 127554691580040) (lf 954862087652933662) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929188018558074372242) (lf 1107970729880502284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057873101) (lf 747672310303211528) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 3408255) (lf 1099005860212703312) (lf 13624270987)) (node (lf 134702322573477) (lf 1144026466813460556) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 1130531059885998102) (lf 5973401673) (lf 5973401673)) (node (lf 140753663541480) (lf 1062926485121794060) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117110136283283) (lf 1080971124496269356) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019320927797406) (lf 15033860192) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 794719) (lf 138003205521456) (lf 794719) (lf 794719)) (node (lf 1007731) (lf 81368424251412) (lf 1007731) (lf 1007731))) (node (node (lf 10551960982613777399830) (lf 1080976073842098252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663051) (lf 9372026969911710318676) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 138005219033168) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 90165322743844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 1044943972181000260) (lf 4630683653)) (node (lf 59926403915789) (lf 783720904437121068) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007239381) (lf 1130522263255973902) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368016167084) (lf 891787498379329544) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552835723) (lf 918841536836894748) (lf 9076861052532334362712) (lf 112711552835723)) (node (lf 1107989974220161190) (lf 1135006073687605292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311374647496) (lf 891802894427799588) (lf 119311374647496) (lf 119311374647496)) (node (lf 68727329415253) (lf 738668408778031118) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256777031044682629126) (lf 1474723) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926681115943859833552900) (lf 15033876576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 10402529348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345131228) (lf 1071938082557263892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 417827) (lf 810734804814512156) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947140) (lf 1130494775062216712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 1098968476817162276) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 140751984590916) (lf 4764852231)) (node (lf 25841409253391) (lf 1474728) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426780905495) (lf 85222083657748) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735783) (lf 1153040260990173192) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3154370575) (lf 954870333990141982) (lf 3154370575) (lf 3154370575)) (node (lf 2056381) (lf 9371864818334892130348) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1107975678689460260) (lf 1827019) (lf 1827019)) (node (lf 8523800691) (lf 891790796243107854) (lf 8523800691) (lf 8523800691))) (node (node (lf 5972877333) (lf 13423108168) (lf 5972877333) (lf 5972877333)) (node (lf 48933166964805) (lf 117661435084876) (lf 48933166964805) (lf 48933166964805)) (node (lf 876647) (lf 138005219033156) (lf 876647) (lf 876647)) (node (lf 9445881521099197104318) (lf 82468741185558) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413499013) (lf 95667980976156) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747471) (lf 1130534357481406472) (lf 7449747471) (lf 7449747471)) (node (lf 128108608430249) (lf 140754334629998) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457327) (lf 972868784883269670) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4899020807) (lf 3457393) (lf 8707908146763358076998) (lf 4899020807)) (node (lf 1071961176664260750) (lf 15033761888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164759) (lf 1130534358286712852) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856913457) (lf 747674509326467084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 117660831776854) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 138550143057966) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1130533259983028262) (lf 6241820701) (lf 6241820701)) (node (lf 1144050110474928310) (lf 8560262105793049591822) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 139653010145376) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 1107967979624726550) (lf 3293443) (lf 3293443))) (node (node (lf 127005338443943) (lf 9371864809538799108124) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843418185) (lf 137998104920076) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943819) (lf 7969660047360073564168) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 1153052357631524902) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 129749620391984) (lf 90119)) (node (lf 127005875298439) (lf 900812295054622750) (lf 127005875298439) (lf 127005875298439)) (node (lf 5839167571) (lf 85221547048972) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930667) (lf 675614716265152520) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11342520453) (lf 3187075) (lf 1153051260267364422) (lf 11342520453)) (node (lf 1369155862660497452) (lf 954873083440300104) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798002144061571222) (lf 747682760361295894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129454063665) (lf 891789696731480076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 16980091037) (lf 9371846805035894243374) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1107976778201088038) (lf 15101305037) (lf 15101305037)) (node (lf 7986815065) (lf 9076861011850404134926) (lf 7986815065) (lf 7986815065))) (node (node (lf 10478164998020038606868) (lf 918844280247222307) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99135754527527676485861384) (lf 8855355999663247949896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 138003205521488) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 8781713111068560949270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3162451) (lf 1098997064119550000) (lf 1597587)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 738675560569667598) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091621) (lf 74772159791112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143932939) (lf 1597475) (lf 1108015258624950352) (lf 42333143932939)) (node (lf 846776247694688404) (lf 1144037461929738336) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 729173) (lf 1130537656955863062) (lf 729173) (lf 729173)) (node (lf 7986896979) (lf 1153049057351761932) (lf 7986896979) (lf 7986896979))) (node (node (lf 810733704834072708) (lf 11677491246) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 680003) (lf 954873084245606472) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 130852286480432) (lf 6376054815) (lf 6376054815)) (node (lf 2056427) (lf 81369229721620) (lf 2056427) (lf 2056427))) (node (node (lf 14966579343) (lf 1144030866671910996) (lf 14966579343) (lf 14966579343)) (node (lf 1053954476615417994) (lf 130852286586990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986815079) (lf 1071975468972752984) (lf 7986815079) (lf 7986815079)) (node (lf 3277079) (lf 7969885242734605287460) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 118753162035268) (lf 10000375941)) (node (lf 130303739076749) (lf 954857690277511212) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 1130534357884059662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1957999) (lf 1153030365385375752) (lf 1957999) (lf 1957999))) (node (node (lf 13758603405) (lf 1135014318951071772) (lf 1153055659521900632) (lf 13758603405)) (node (lf 516157) (lf 112161729380396) (lf 516157) (lf 516157)) (node (lf 761931) (lf 137999715794980) (lf 761931) (lf 761931)) (node (lf 134706483601589) (lf 8707601871202370748430) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532423) (lf 131954483036272) (lf 118208171532423) (lf 118208171532423)) (node (lf 98531217821732469624815622) (lf 1080973873946427464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401323098192) (lf 127553751547972) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089087) (lf 9002983966861419020308) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 774711505353801756) (lf 1351717) (lf 1351717)) (node (lf 120960038027404) (lf 891797947497889800) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 8781623046772594769956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 972886377069412422) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 138550546071676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215052822) (lf 1130512368053829652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144046262788374758) (lf 6051171644292049518604) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11745222791) (lf 107213927809068) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 12215238702) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 91269867536422) (lf 1728667) (lf 1728667)) (node (lf 140204310421719) (lf 1071934784022282254) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972860937) (lf 13691805772) (lf 5972860937) (lf 5972860937)) (node (lf 44535120453641) (lf 117661971955796) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 972886381565771846) (lf 1876163) (lf 1876163)) (node (lf 141304224686305) (lf 1044917583901917206) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 8412526040113757855906) (lf 109961632350236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12322848423588385046542) (lf 140747891343368) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1080992019110461640) (lf 7305541231908302716936) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244337) (lf 1153030367398641702) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3440973) (lf 972886377069330480) (lf 1106053)) (node (lf 92919941079177) (lf 7527046288075924013086) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839151123) (lf 1044920335097200652) (lf 5839151123) (lf 5839151123)) (node (lf 68727060930605) (lf 7305649318299359805448) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812293645844612) (lf 3416479) (lf 1062968266563715152) (lf 900812293645844612)) (node (lf 12148170899) (lf 1135017068535447624) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 137998776172566) (lf 1777753) (lf 1777753)) (node (lf 132507192107241) (lf 891789697402585100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 9298122879135705120814) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 10402431024) (lf 16980353237) (lf 16980353237)) (node (lf 958569) (lf 7969669061156398088212) (lf 958569) (lf 958569))) (node (node (lf 12684861589) (lf 1135017070347386952) (lf 12684861589) (lf 12684861589)) (node (lf 128107668906121) (lf 7896161338824648720460) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564549) (lf 129750627352656) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 7305658340891777351716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 140753058463792) (lf 1409359877)) (node (lf 15771984011) (lf 131951999451166) (lf 15771984011) (lf 15771984011)) (node (lf 102762974726248130400632900) (lf 85221681168398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091565) (lf 74772159954952) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217805837) (lf 107213659275292) (lf 140753863868496) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 747687708499165220) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 666610815545278478) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957683957892) (lf 918829992434565166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734412161093) (lf 1144026467618766924) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 135250333057072) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675216444) (lf 140747421024276) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15100797085) (lf 1144031966183538774) (lf 15100797085) (lf 15100797085)) (node (lf 59928551710789) (lf 698136016694919176) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927751) (lf 140751984590875) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 9002902910864219226148) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3408225) (lf 134148203872324) (lf 1105927)) (node (lf 1062952877763674252) (lf 98967724818478) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 140747891392526) (lf 1761367) (lf 1761367)) (node (lf 8523735147) (lf 1071931485487497224) (lf 8523735147) (lf 8523735147))) (node (node (lf 112711552835717) (lf 107214464598046) (lf 1153051262549065832) (lf 112711552835717)) (node (lf 516123) (lf 131952938975276) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 1130531060825522212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134705544077493) (lf 1153011674090078222) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963857191810515078) (lf 1597622) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1035945575462789314) (lf 116561655005256) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101305049) (lf 138004547862596) (lf 15101305049) (lf 15101305049)) (node (lf 115457101795695841518534718) (lf 1153051256911921172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1315106069256880132) (lf 918826693429919772) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129757137707148) (lf 972862740790706184) (lf 129757137707148) (lf 129757137707148)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 9076861023945032040484) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1098987168514834502) (lf 11208351879)) (node (lf 131403384971407) (lf 116560447733844) (lf 131403384971407) (lf 131403384971407)) (node (lf 122610110881991) (lf 972858891627593748) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144046262788341934) (lf 666609716033650700) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 783713206178758790) (lf 1597608) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056363) (lf 1144014372588208174) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 91269867634726) (lf 1810525) (lf 1810525)) (node (lf 140204310323383) (lf 8560181040999756775438) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 139652204838996) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 1062958374113345606) (lf 1892547) (lf 1892547)) (node (lf 141304291786976) (lf 8560181045397803286550) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 5436448841) (lf 1130484879725854732) (lf 5436448841) (lf 5436448841)) (node (lf 1080992019110232232) (lf 7969633025762309292040) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3350935) (lf 1071947978161913894) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 118753162035248) (lf 1597573)) (node (lf 92919873962120) (lf 8855220868584682405918) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295916691) (lf 1071941932861472780) (lf 14295916691) (lf 14295916691)) (node (lf 110016824881924623630630988) (lf 1153011673687425032) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 3539325) (lf 140751984590928) (lf 11476770955)) (node (lf 16308920467) (lf 1008918477992099916) (lf 16308920467) (lf 16308920467)) (node (lf 6510288983) (lf 137998776270870) (lf 6510288983) (lf 6510288983)) (node (lf 1153054011731837160) (lf 1153030365653811212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5704491029) (lf 918841537910636588) (lf 5704491029) (lf 5704491029)) (node (lf 12819226783) (lf 13691682892) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 10402529328) (lf 16980353181) (lf 16980353181)) (node (lf 2056315) (lf 738671708118220820) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 963882483530252364) (lf 1302559) (lf 1302559)) (node (lf 1044953874296258696) (lf 9298239989218691383372) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443580645) (lf 134150821412944) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 90165322580004) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 140753461166128) (lf 2483134469)) (node (lf 26941055082509) (lf 9298113863140357341214) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704738771155) (lf 85221681266702) (lf 134704738771155) (lf 134704738771155)) (node (lf 130307497500845) (lf 1071931485487398920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988683) (lf 10469531676) (lf 9076843038133824847960) (lf 11610988683)) (node (lf 135802505322647) (lf 918833291573428268) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008925627905638600) (lf 137999715696676) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2007157) (lf 1153003977508569102) (lf 2007157) (lf 2007157))) (node (node (lf 2080563207) (lf 1135014320159031342) (lf 2080563207) (lf 2080563207)) (node (lf 97926090784102505085681668) (lf 13691699276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 108862053597252) (lf 17114587295) (lf 17114587295)) (node (lf 141304224719069) (lf 972858889278717972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 738675560167014408) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 1062977065811017832) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1044925280483409956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 1062968266563715140) (lf 4764803079)) (node (lf 26941189316623) (lf 918829992770109486) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426781003847) (lf 738675560972320788) (lf 65426781003847) (lf 65426781003847)) (node (lf 110621361578709332567834670) (lf 8707836055084459556872) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2080497675) (lf 900809546275553310) (lf 9076897092324469669996) (lf 2080497675)) (node (lf 1548467) (lf 8265060173910305767468) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130534359360454692) (lf 2056413) (lf 2056413)) (node (lf 1103514964915290292) (lf 78070694674446) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551422750854) (lf 123158390030432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1035945575395639430) (lf 138551887888456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843877) (lf 134148673929284) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 747680006079299606) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063557) (lf 810742501396021276) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449747527) (lf 1062934733338279944) (lf 7449747527) (lf 7449747527)) (node (lf 13282160193960349040712) (lf 1130537662861443182) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 140748628820006) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8707836089169320017990) (lf 13356032135)) (node (lf 855780147877691534) (lf 13691584588) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415255) (lf 1062934734143586324) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946257) (lf 7305649320498383061004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155209) (lf 112161461657676) (lf 1155209) (lf 1155209)) (node (lf 4094009373) (lf 117659421818926) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1044926383417786406) (lf 6510321693) (lf 6510321693)) (node (lf 1144050111280365750) (lf 1062927584633421838) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 139652339056726) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 1098987171132375110) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1044917583902015510) (lf 3195139) (lf 3195139))) (node (node (lf 1324114368157466630) (lf 7527172387765978988572) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7583965257) (lf 747682759690207244) (lf 7583965257) (lf 7583965257)) (node (lf 16040960235) (lf 666607516205088776) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 9002983976757023670310) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 134148203872304) (lf 1597575)) (node (lf 127554691563656) (lf 1135006072748081182) (lf 127554691563656) (lf 127554691563656)) (node (lf 1744981) (lf 140747891376140) (lf 1744981) (lf 1744981)) (node (lf 132507057873069) (lf 7969741112153366380552) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 3441023) (lf 1108013059601662032) (lf 13624500363)) (node (lf 134702322573461) (lf 1080980470076670036) (lf 134702322573461) (lf 134702322573461)) (node (lf 729175) (lf 1062934734277804054) (lf 729175) (lf 729175)) (node (lf 140753663525096) (lf 140746884251660) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 99516339626117) (lf 1135014320024813612) (lf 99516339626117) (lf 99516339626117)) (node (lf 1597507) (lf 16107602032) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 127553751547952) (lf 8523620447) (lf 8523620447)) (node (lf 1007723) (lf 81369229557780) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777399822) (lf 1135019269370642508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 630859) (lf 9372026971011221946454) (lf 630859) (lf 630859)) (node (lf 16443547813) (lf 17181139024) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 972867685371641892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1062958370958917700) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 98967590600748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510599237781) (lf 1044920335231418382) (lf 121510599237781) (lf 121510599237781)) (node (lf 8855504637150434525356) (lf 7969885227341442498568) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10537246853) (lf 954870333855924252) (lf 1153051261475323992) (lf 10537246853)) (node (lf 1107989974220161174) (lf 1144013272942362668) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159866687688) (lf 1130512369127571492) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389566565) (lf 7305649321597894688782) (lf 8389566565) (lf 8389566565))) (node (node (lf 100615985488019) (lf 1474627) (lf 100615985488019) (lf 100615985488019)) (node (lf 1630279) (lf 16107618416) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 16844980292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345131196) (lf 1098959680724140052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351843) (lf 86871887822876) (lf 1351843) (lf 1351843)) (node (lf 100344237589254090412032012) (lf 85221278351368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 1130537662458789992) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 1107975676206120996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 1099005860212703300) (lf 2617434119)) (node (lf 34637770711055) (lf 109963243749448) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151174) (lf 137998641790996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192058031) (lf 1153049057083326472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448981879698046982) (lf 963877533244899358) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 140748495478820) (lf 2056415) (lf 2056415)) (node (lf 8523800679) (lf 78070694838286) (lf 8523800679) (lf 8523800679))) (node (node (lf 188425) (lf 13422362691) (lf 188425) (lf 188425)) (node (lf 57729259987013) (lf 123158993305676) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 17181139012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 972859988790083606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 12080873500) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033746447) (lf 1098963530357309448) (lf 5033746447) (lf 5033746447)) (node (lf 132506789388489) (lf 1130538762775740532) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506479) (lf 1044926379994939430) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4899020805) (lf 3482023) (lf 8781695123058330501190) (lf 4899020805)) (node (lf 1071961176664227982) (lf 16107503728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804653068487) (lf 1130538756333289492) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856716849) (lf 76970377740300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 123158389915744) (lf 3422724115) (lf 3422724115)) (node (lf 12685058205) (lf 139649654702126) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1071947981182058534) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 8781623034677966864398) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 33537050976269) (lf 16913031292) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874249) (lf 138554572243056) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 140750777180230) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 140747555340310) (lf 3326211) (lf 3326211))) (node (node (lf 100616656707719) (lf 9298113862040845713436) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192781) (lf 85221546950668) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943787) (lf 8707529810309797806088) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 108856349327408) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548871) (lf 3424585) (lf 130849266237488) (lf 548871)) (node (lf 8486285992611741450374) (lf 918826693564137502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7718215763) (lf 137998105182220) (lf 7718215763) (lf 7718215763)) (node (lf 68726792478797) (lf 7969669054559328321544) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490004101) (lf 3219847) (lf 1153052359779008582) (lf 13490004101)) (node (lf 167133284016174) (lf 963880282695057480) (lf 167133284016174) (lf 167133284016174)) (node (lf 9076770979996205891734) (lf 1130494776001740822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577312605488510992464) (lf 76971183210508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8855355985369596788782) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1130538757541249062) (lf 16980386013) (lf 16980386013)) (node (lf 974953) (lf 1153052356020912142) (lf 974953) (lf 974953))) (node (node (lf 10478164998020038606860) (lf 918844288233209928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107668906183) (lf 8855392028460266979400) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852630117) (lf 127553751547984) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 9076861016248450646038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 140751984590896) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 747682759824424974) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057823949) (lf 972852292208689160) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740957888517) (lf 112163272884259) (lf 140753326932048) (lf 24740957888517)) (node (lf 1098981675319574692) (lf 1135039058768003184) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288969) (lf 1107970730551590934) (lf 6510288969) (lf 6510288969)) (node (lf 16577896691) (lf 9076861010750892507148) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 13087653934) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630403) (lf 1144024268595511368) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 138004682096688) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 972858889278619668) (lf 2072701) (lf 2072701))) (node (node (lf 14966841503) (lf 1008923977362178134) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 138005084799003) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 1130534362850115672) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 8560181053094384680996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 127550328799300) (lf 11074117765)) (node (lf 846771849111306380) (lf 1008900885806055468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098997070630109332) (lf 1130537656418992142) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523751535) (lf 972852292208951304) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758734477) (lf 1144021518205829148) (lf 1153056759033544792) (lf 13758734477)) (node (lf 499739) (lf 116559775957036) (lf 499739) (lf 499739)) (node (lf 778323) (lf 972867689868099620) (lf 778323) (lf 778323)) (node (lf 139104664461525) (lf 8781388847497343172622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782210711) (lf 1490979) (lf 118209782210711) (lf 118209782210711)) (node (lf 127008023060679) (lf 1144024268729729096) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321433) (lf 127551604064324) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902529118) (lf 1153040261795479572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1315075282931302404) (lf 98967322066972) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129756131049612) (lf 1130512367248523272) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1153040262869221412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 1044943972181082182) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 1491112) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748167) (lf 85222083919892) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762366017710) (lf 639588118269378572) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745353871) (lf 95668787241006) (lf 11745353871) (lf 11745353871)) (node (lf 1466523) (lf 900819992709759022) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 137999849914406) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 140747018371086) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 729109) (lf 14227767331) (lf 729109) (lf 729109)) (node (lf 57730333745223) (lf 123159530176596) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 1130522267014070342) (lf 1876131) (lf 1876131)) (node (lf 1157564759124345056) (lf 1062931982679834646) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8412490009117514285188) (lf 112160655638556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920488879407054862) (lf 140754333794312) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1080992019110461608) (lf 630578719991365640) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309873) (lf 972868784883367974) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1044943972181000240) (lf 1138821)) (node (lf 128104447402149) (lf 8264916051025648255006) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438002440724053245970) (lf 1130531059214909452) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722466349) (lf 738665111048454152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 3441021) (lf 1071975465952673872) (lf 1138699)) (node (lf 16308936883) (lf 1144024267790205000) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 891797948437413910) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419363565) (lf 7969885229540465754124) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1946329107) (lf 13087637548) (lf 1946329107) (lf 1946329107)) (node (lf 12819292335) (lf 9371909855430677545006) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 16844881968) (lf 14832803997) (lf 14832803997)) (node (lf 958553) (lf 8707538824106122330132) (lf 958553) (lf 958553))) (node (node (lf 14832345229) (lf 1144024267454660680) (lf 14832345229) (lf 14832345229)) (node (lf 127557845983430) (lf 8855392030659290234956) (lf 127557845983430) (lf 127557845983430)) (node (lf 7852564517) (lf 138004547862608) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 747687703466000420) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 1071986461069115440) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 138549069316126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762089264516544363790356) (lf 137998239301646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057627309) (lf 972852292208853000) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797112474035109892) (lf 878296495806578716) (lf 140753998102608) (lf 9887797112474035109892)) (node (lf 1098981675319459988) (lf 8264925065921484406828) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441764553) (lf 1130494776941264932) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 1153002877996924942) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248516) (lf 918841538044854318) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 55531042086981) (lf 1144030865665278036) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114603743) (lf 138005219033136) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050138345532) (lf 891794095449096212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1843359) (lf 1080987066810892384) (lf 1843359) (lf 1843359)) (node (lf 42336231399437) (lf 1130481580922486792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 140751985139800) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 9076689887159191650340) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 135247849717828) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 100067236446254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254343) (lf 140754333843470) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523735143) (lf 1098953083654373384) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552966797) (lf 10940039198) (lf 1153052362060709992) (lf 112711552966797)) (node (lf 1007679) (lf 138550008840236) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980628) (lf 747675608838094862) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870386419851410) (lf 109963377926216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 963880284776317062) (lf 117661166649416) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17248821469) (lf 130852286480452) (lf 17248821469) (lf 17248821469)) (node (lf 141304358953199) (lf 7305649325995941199894) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413531813) (lf 1080956280015552540) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436432455) (lf 1130522262853320712) (lf 5436432455) (lf 5436432455)) (node (lf 7584161895) (lf 140753327317100) (lf 7584161895) (lf 7584161895)) (node (lf 3227943) (lf 9076870031144286797860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 1107994367903793222) (lf 13355835527)) (node (lf 131404458746023) (lf 117659959361622) (lf 131404458746023) (lf 131404458746023)) (node (lf 122610110881943) (lf 1130522263658627092) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144045712696983726) (lf 7969660049559096819724) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722761) (lf 109962437656611) (lf 9597722761) (lf 9597722761)) (node (lf 2056347) (lf 109962840309806) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 137999850012710) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 1153030365788028942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 14362894422) (lf 237595) (lf 237595)) (node (lf 57729796874309) (lf 123159664394326) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 1130533262130511942) (lf 1892515) (lf 1892515)) (node (lf 141304157569248) (lf 8707754997987748134934) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1324083581831888902) (lf 131951865233436) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 6510223437) (lf 698140415009931276) (lf 6510223437) (lf 6510223437)) (node (lf 1080992018976014504) (lf 1152999579059339272) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3547567) (lf 140748629082150) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 127550328799280) (lf 1138823)) (node (lf 127554691580068) (lf 9371729702649489375262) (lf 127554691580068) (lf 127554691580068)) (node (lf 16309215443) (lf 1130534357749841932) (lf 16309215443) (lf 16309215443)) (node (lf 110016382146554406048989228) (lf 747672309497905160) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 3359103) (lf 1062977062656868432) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1080976072030158924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288983) (lf 1130522263792844822) (lf 6510288983) (lf 6510288983)) (node (lf 132507124990184) (lf 972854491232206860) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339626131) (lf 1008900885470511148) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114325167) (lf 14228553812) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 16844980272) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 747678906567671828) (lf 1024123) (lf 1024123))) (node (node (lf 34636696838159) (lf 1008918477656555596) (lf 34636696838159) (lf 34636696838159)) (node (lf 1044953874296258696) (lf 9372026965513663807564) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241445) (lf 138005084799056) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 972867685371478052) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 108857020432452) (lf 4630618117)) (node (lf 59926672416805) (lf 9372026940224896368670) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307530389) (lf 137998239399950) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127393965) (lf 1098953083654275080) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 13087506460) (lf 1153049062452035672) (lf 13758472331)) (node (lf 135801968320663) (lf 1008905284121002028) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 891802890870751259) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 8389566579) (lf 6125057700878335901710) (lf 8389566579) (lf 8389566579))) (node (node (lf 5838725143) (lf 1144021519413788718) (lf 5838725143) (lf 5838725143)) (node (lf 97926681079912863791333380) (lf 14228570196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621446814) (lf 108859906113604) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224653533) (lf 1044916484390387732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 319523) (lf 1144052856904466556) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 1130493675550572552) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 1062939679261327396) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1071975465952673860) (lf 1543626759)) (node (lf 61026184060967) (lf 1135002774884286510) (lf 61026184060967) (lf 61026184060967)) (node (lf 47834326425623) (lf 747682760227078164) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203907735787) (lf 8781623031379431981064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497671) (lf 900827138461597726) (lf 1153055660864077932) (lf 2080497671)) (node (lf 1548459) (lf 8855355984270085161004) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1098968479434702884) (lf 1810587) (lf 1810587)) (node (lf 1135041811574325428) (lf 972855590743572494) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1543675913) (lf 139651064447102) (lf 1543675913) (lf 1543675913)) (node (lf 1646665) (lf 139651399532616) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 138005084799044) (lf 827459) (lf 827459)) (node (lf 9445881521099734106302) (lf 747680006884605974) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229469349) (lf 94568469331996) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436399631) (lf 1130533257969762312) (lf 5436399631) (lf 5436399631)) (node (lf 132506789404873) (lf 1108016360619688046) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457325) (lf 891803990382641190) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 8781623065464292442182) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 14228455508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1130533258775068692) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856946225) (lf 738667310071709708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9530605704) (lf 112163273637964) (lf 9530605704) (lf 9530605704)) (node (lf 8389107757) (lf 123156980039726) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749)) (node (lf 1144050111280234678) (lf 1071934784022380558) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269907) (lf 16107044931) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 131956428636256) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1130537660177088582) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1062931982679932950) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 7822338307344378200092) (lf 100617059377319) (lf 100617059377319)) (node (lf 7584096337) (lf 1130494775330652172) (lf 7584096337) (lf 7584096337)) (node (lf 15906726091) (lf 7305577260705321746440) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 1153040263003439142) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 17180524592) (lf 1204363)) (node (lf 1400875) (lf 12215107614) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 698139315632504846) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104127639757) (lf 1153012773199069192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 140753058463824) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 1135023665605214292) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 1130533258909286422) (lf 6510288981) (lf 6510288981)) (node (lf 1990771) (lf 8560262104693537964044) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 107214598946862) (lf 117108525670533) (lf 117108525670533)) (node (lf 565315) (lf 16912908412) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 138004279394352) (lf 6510338079) (lf 6510338079)) (node (lf 2072827) (lf 972858889278455828) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572064459407374) (lf 1008922877850550356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15772262603) (lf 9372081014206750490710) (lf 15772262603) (lf 15772262603)) (node (lf 1099008067021611172) (lf 17181925456) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162383) (lf 1044925280483311652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1071965570347876420) (lf 9463472261)) (node (lf 95119232770189) (lf 11544100908) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 1130531059349127182) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007368015970476) (lf 8560181037701221892104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11610988677) (lf 963856087936163868) (lf 9003083083436616695896) (lf 11610988677)) (node (lf 1107986125593821334) (lf 12215222316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159866671304) (lf 90165322481691) (lf 123159866671304) (lf 123159866671304)) (node (lf 8389566549) (lf 738668409583337486) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532435) (lf 1597620) (lf 118208171532435) (lf 118208171532435)) (node (lf 5839069255) (lf 16912924796) (lf 5839069255) (lf 5839069255)) (node (lf 1585320401457348696) (lf 118757658394692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345000124) (lf 1107966880113098772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 7526983236581629083676) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 137997836484616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 1108013062084804712) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 140748494864420) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 140753058463812) (lf 4764917767)) (node (lf 61026049777679) (lf 112162267005004) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 85222083821588) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203907735727) (lf 9076861008551869251592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480971) (lf 1080971123556745246) (lf 10671480971) (lf 10671480971)) (node (lf 1564843) (lf 9371909854331165917228) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 140754334023716) (lf 1826971) (lf 1826971)) (node (lf 8523800663) (lf 972855590743736334) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972877321) (lf 13423370312) (lf 5972877321) (lf 5972877321)) (node (lf 40136939708425) (lf 131955086458956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 17181925444) (lf 1892581) (lf 1892581)) (node (lf 141304359002353) (lf 140747555078166) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125905692565637) (lf 918833290499686428) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449698319) (lf 1130537656016338952) (lf 7449698319) (lf 7449698319)) (node (lf 132506789388457) (lf 140753864188020) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522863) (lf 891803991053746214) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188989884648439812) (lf 3252619) (lf 9003056051943247773766) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 16912810108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 140747891441684) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695761) (lf 891789696731316236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 131952670539811) (lf 5570207763) (lf 5570207763)) (node (lf 16980091061) (lf 7527172397661583638574) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130534359494672422) (lf 6241755165) (lf 6241755165)) (node (lf 7986913385) (lf 9002983963562884136974) (lf 7986913385) (lf 7986913385))) (node (node (lf 51129237020685) (lf 17046986878) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745161) (lf 139654083887216) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 140750776918086) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8781623039076013375510) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 9298122869240100470812) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192777) (lf 137998105083916) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772246187) (lf 8781316786604770230280) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 5369266224) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p41731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19562de81bf056e11d410586f704a61d147ca8fbf0e9e3ee42f886770b5a1952932d25b24c701fc930c79310921f4c928525f8b6a06dc02a81f50f9622143c6925d80fe496e0188f9aa4b33ee492bc6911f7d495612a81f2a4a707dc3355251836e16d40fa524f84a603b2926c18b249701148db5249864216c42278344a48f154425e5239a47212e2922d2390979490e89a87fca48301cc91fc15d1ea148f642487d2a477136c1e152398aa23efa91bc5710ccd48d6237846b09d548ce8e58860a463095c0f9522f8c7648b62b886cea4570c7c14382830cee08c47db8fbf0e6618ec31f8571074e1b3c20e8334a45305a47d9418d831a1b4a913c74f1f7d122637a86610af5121e24384d90911489603a9164a44710442425221805e00ac73b521f8b62116c1a2521d90921e4a90dc06501190b062e2806906a50afe15f82dd058148662ca85eaa37706d48dd520d836e483290bc1b704aa07cc90ac0dd0f471f3c43f87a2a42711cc1a95211802200340a5520f801a0532906c5a900ba07d21a6c3270699482e0378350855f075409182ab855e0b54155513380ea44ca904c47106991b5e58f82f71561054e26a84cf06261d620a7c1530032053a0f1c1bd008e078a369c1010249190e36b85630da518fe32185610c7d481e28283cc8faf21f43eb5205856e085a901c5f50ccd480635386d0a3fb0c3c15c51f9a3f247f484551ff820205328fec70f213547ee3f68866839706d401a823b039547e6388870d212147de080812aa3eb048415446fb8e421c7c3b546f78dee15ac37d51f3a032406c3399016a3e306fc8f7c5c7041547b637a86f3056e120a8f5c4130d6547a60e08225004d479e00d857aa1871c3438890c2a3cb0c840308344a3c70a2c17851e1837e170c2bd51df8cda1e328eec10908d6106a445c36511151f0e03f87c323b7221c3c747e590fe1f928ecc5d503e6475e3368860912f22143f0488b911601fc442878c9057225c44c882aa3ab0df41b18bc6a3a71afc530482f910620ba43cc71710f147462bd87230d5a13aa445c1b70f9607d2440c5b70bcd1e064458781109a14fa3c1c7831101473e2798728a39b0c7c19b51cb910a1fea8e4c4d709d20f128e3c1b503951cae38b872aa38b09d433451c38b6e17928dec7232379470618f858306de0cda8dfd1430f8946f635484eaa377161401c81cca3731b2c39f51b78202049a8dac39d09e20ef28d9c53506321d6a8d8c50b078946be39085310dde1d628d6c1710612036c0ce51ab8d8e1b042bd51a98e321b7c3a351a785ee184c39751a588c2468e89587b88e8314443a051a187ee191c855412f8e3e1cfc3a086a70b3215ea094c129002204ba001c00900060ed4057477780161ddc3ba519f8bf60e928ccc073233146762a0874b2337438c42547a791061e9a8ccc32708fe17141aa5197862e1d728cac597041e17a28c9c585039546461898756a31f10fc25c518d88e20d4a8c5c5950bcd462614982f0a30f142c1e4518585160aea84ed18521161c2484e51858e221c1c849517382e645ca8c1c10102a11d76390875ca3031044275517f8446091a621cc45188613aa3fbc8490fed45f644387c2a2f71a9c37c51798b7645c28bbc10305e145d608087c980920a8c095477f8efe1f2204fc179013d45ce27582db03250d3e193834ea2e30c9c1a85165864e45928acc1d1004d1ed68ac87b4a2df191413d516d87ca45ae3c287baa1e3166c31e47298e2e1ca240cd0f1103145a62fa8664a2cf1c8410585c30b8e1d728b2c5c906a1458e2e38208a2c306fc105515f820e052a8aec1010295456e2018442902b20548acc8991095455e08f8119004d4556111827aa2a7142c221478b8a3613d41f2878b102945461938354a29f44bc2a0514d864e17241aa514b837e17241055149844618b41265147882211228a2c7f5228721fc3cd51418ebe2d7a89fc899102921c643f8870a27b1a9c367513b8a0a0f1289cc50705fe44de38f8740a26b221c3f951338b920822003c0070002162430b833710e221fc3fa4833913220ca898c7ab10991e163c288188f171e2c4258540a25f43ac426512d90662264444512b8f0620da894c7f710921f1a893c51107951d5e3908756a24b1fcc4438862a24717d431d51218b7e199288fc22304ed44762dc85e4a237088c31a81d304912e1e2af86f48bdf12945c345ed8bda157c2f751198ad615c433251178abe158433251158f0e224a889c0a10c06442243dc78510f543e617a90f8a223438c444510f8e32149c3238746a21b0b0c172827ea21707040e182f0a213088c1265107874213aa882c71f060618dc3a148578e2e215a3d5c88d0f55440e0e782fb048d4406194832b09d543fe2488405086143f62028460a1f7043435a8444a1f31404306872ea1ef0a2c87ac22305f60bc2879c16f0a02061242bc5010e591f7e3e0866d910a1f2a335c66b0ad219b23c4c7890fbd1dce3b988570ab943c643e889e8fb721f43ed47d991321f62877c101004d43b6208844490f31a24397887921d7223444550e78e32439a874c8990f69439e29481710c8e0c343a5819d21cb22843dec8550f79438e44c8896a1c3028412650df85f609223d8c55d10c2221442b47878f0e1ec286ec3f70a3615022a2c39f0785150e2a284c10a85436e30082eb09d5) (q (ReplayFast.packedGroup 6 0x48d488088770052488404b8026a4b321943c9c8490f2601fa920c075229921de00485a706420dac922844d068a1ff444387f310ee4a828fdc79523f61752913d1fb0f2911f634085d488ef11f423b52138faa15743f6885ea33b01cc9094fb5886e13aa1a8c5bb064e489a105c32700e611fc1a9400980123ed42dd820b06ae0c9c8ce806906a1489e1ab8350a33b383c00492410012082c1ab91791f6904ee28e919c80133e8c004925d1c1e018c75f8fb50276489a92bc1611ea1489e004925d1c1e3e8c0318ebf1f6a49649138fbd07c23ee4951820b06ae3ed492b85e4a4b3082c1ab8fb524b217b2913c0091f46497470780631d7e3ed493985df07c23ee49139116a4e7002492e8e0f1f46018c75f820b06ae3ed42f2925987c24962437c88710dd497692e8fa29cef08440464897832a05323cfc8850f3d1f4611c8589077248f23e5c89705091aae0768253050908260db9276801300247d1408f80820232004c2091f1e16d403081b706423ed47ca925d1c1e002494e85650ace157c2b085931f363edc9448ebf04aa07cc3e687cb110e22143f987e124e61f443558f1502020104013808f242e06541f0915d1f72445c3348313045209d2355cf9b0afa1aac01d833a8fa30ee494747a58342053209dc5b707c23ee2004c20924ba383c7c78f950b6a01841058fb51ea249443e687d1110e21d43cc87a5253a164c7cd8fb701e63afc73b921700120cfc09d4e7781ea39dc06a803704720ee4058529d84123e3c0308f9524a21f2c44287e124ba383c10583571f6a03cc75f825507c249cc8e18fb8a4e719c47da9273050a3edc11c928ea51349740798e0ea4bb497410542099f6a4a741048fbd25124a8e2ca87031f754a767a88fb504160d5c0ae8e0f04224a7404652899f6a16f41058357251217aa950cfbf0aa212fa3f4c8990fd20b42104cfb50b7a06fc10582b704124a261088e0f24bb0d7c7cd479b86ae0232105cfb504161e6c0378ebf00d2383c0398f5100ea3e3c026801d25123e541c385bb24ba1e4c42487d324aa16cc9048fbc8f37082c3cd8fb4a51f03d473b5255836e4952932c6a70de51aae2ca86ab1f351e6e93280651ea21e6c0338065071a0204947529988a24a62932ce0f1f46013491f807124ca3e3a938c5930bea1a3431e4877a4e221da94fc5710cd14a6619085b525314a76020877582b23c52105c20b1c1e3ed43ba927f864e16ec1c58350a26706fc899444b887e12fa223c44709a2112a924c06124911e6e0b08fb28eeb082c7078fb51f4649fc3cd838d1f6605847a880f51cee03cc7ca8ebf0eea06fc2de8209056e1c247de479b811a010401f8f151cee05647a880f31f2a3afc3cd87758eea3e3a3cdc5bd0f3615f42f5527f84223e3c93f8f94a53716d40308321093a4a669288739068949fe94c8f5101ea49fc73b52998b6a018419092510faa03d407987ed1cee3afc4008091242e04dc1a252978ac219a294ac5b90bcd4a4627084db090149fe93f87758b6a01840db832104aa02440f992170f9a1f540ca88870fda1dd44008345089a47fc0a68f1501f200cc005528f9f1e03cc7ca8ebf04aa29a452991fd061e4a3617282748f373e6c01b85bd064217ac2c98fb707720cdc3fa887f0f363e5411c80b1012249fe0798ebea4ef07cc1438897912e1f2a938c43f251d4926924925b8e7249a291ec5f10c2d484e2dd8327242548ae2a6843d097d484e1c39212a4531054275518d8ada15bc01347e78642487c9288739a47a1ffa23bc47709d51aae2158fba8cab0c9c2dc83872319082e7da86552452082a2abc6ab05e109be3998768841715642aa8fa300aa082c2de85b71f1e3ee492d807f0f2621243e9927103e5082e7d1927700aa4a3492d807f04163e3c9488f9484174a342be927f1f363e547de80550aae496c03f87950fda200490f8f51037e15541a2844d0f2621243f3878f110e1fcc946857d198a33042c68fbb252a082c129927324560a0c7dc82310bea1994137826b0c761ce439982f10eb2041c29a8154a52b3ef402a855724b601fc3ca87ed1002487c7a88555068a113494681f724e64a0c7dc83e11d7e058c78a9293834247fa93bd2771f454a462ac85550f2621243e981f304a6095c7dc927d8d1a4a0a93bc0550aae155492d807f0f2a1e4c3f6884910021f4c1a2844d24fa49dc947cfbb0b1a3e6a93bc6a724ee1be2946cfb70b123e6a42cc88710b21572945c1bf04114a260af8fb2a50f007c06846559f6a48a432a525f836e014c92f5285863e00c419c52838bea19a293cc68d0b6e19a232acfb50caa49e47d152818d1a19a293fd2730bcd49e602a925b00fe1e4c42487d324f249f69288f8ea4f301540b48fb324b601fc3c788870fe6496c190859324e63e6c19c8337083a0e9c93c8fbd0e063eec7df873324f748b431c5279a4ee05740b18f511e2a11d48c15277856e48fa93ac6a70e661b3a939c6931f7d19567da92290ca949c612b8f94a4df1d3c335526d8f561eda935c22b05e1476e8ed87f2a45348e49145269836e497e2d981f4a47316ec193838706a119567db8fb51f4648a402a925b00fe1e543f68801064219547de85b1068a113402a925b00fe1e3c44387f3064248e443bc41d06723e6a32ac05524b601fc3ca87ed10ee497c7c78655247d499e446884d0a79) (ReplayFast.packedGroup 6 0x1e8c0f74fcb80ca02347e591b300ca0d3c7e591dd07ae3b0c3838ecaa3d70ed48e051dda37246ce90291b3029d46e67d387071f5d3f2e032834f042e46e443391d907ae3f2c76051d99f4e1c447d251b9a36a0f5c76081671d5546d67d281671e2546ce0d784bca35f46bc1b183591f3d46be032834f1f4e0dbc7cc4fcb8e121c447e540b38166009a8d6c3d71d5546a688c86f2a34f4464214519f87ae0f5476351958faa07ca8c9c5c3040d459e8b38fa506b23e728b3c36d06c23e628b1cf930d0a3e9a87cc5c906a5436e2dd8352911716cc4454899a20249da244c5bf091122362e391ec910f016490b44238b52108a23ec57f08f922162df9236910712ac94d487f80c24a6243ec1bf22cd21d639290da90cf01c4433486b809e49723e8c6770fa121a602992548fcf01843f3485f8642487a42ec1b52325216e38b91a690ab1c7c8dc48538a4646a2424c3ef236906160b78184833b05c40ce47318e2e1cc20e4c1b50391071e0da81c6839b06d40e6418782de061a0c4c16f031106060b78180830705bc0c14333863e0cca19ac31f06690cee18f833a833f05c40cf419b82e2066a0ccc171033107be0db81ee868b0c841a241f3836e07ca0f8c1b703e11d3638c874c8e931c643a447478e321d1a3f7c71721f11cb638b872c8e5f1c5c397474b8e321d2a3dfc7ef0f7d1ece3f787b29023215442947ed90aa20423bec7ed0ef91e563f687948ef721243bd47ff90921ffa3cec8490f39203e43e880e901321f440448079106201a423c88d108d209e44688269017223440545f3913217ca414c89910511de643a8778904321fc4104799910e1e62412c88510491dc644287708be721a42f9484790d617ca2aec85f0ab9210e42e855c9083216c2ae44cd908e133241fc841099920f642184cc905320f42664827907e1332207c829081d2096412840e8ef3209c207400b8ef2002a3b8c77100151dee3bd800a8efb1df4005514b8e66166491751058ae218ea7dfc5c106993ef603092509f770c9c9054fb98e4647aa0e5c58b03953ede19591dc9f670ca48cf47418e3e1d027d1c52923593e6e2de9194821705dc08546b38e461aca117c1c1045d1d5639087548eb31c843ac475b8e421d6a103c1bf040d0e9619483a4832705cc0c941eb837a07aa0f4c1bd03d107960de81e483cf06f40f346018e4a180239fc71f0e7d1cf638f873c8e771c7c39d4353864e0d4a14bc1c3052d106e195841a835305d40d447438e3e1d0a42bc2f910ad3e560389162841717141054f51862646ba78ac72123653afe03a914a908b144488247f380b6018475b433785ca0b7c15d400980123e8c19b805b0fe51fae138866a84a31044240400986aa09440048fb307121faa150c6710cc90636150818c8fe71fcc75f47eb88e649123bac0df004d0026388800884a30d547a88f1500ce09440798ebf00ae459419b42519ea205847d9835506ae0e243ba805f1f45092e12582d704a10b4626682d10fd621127c7c5c522e13c567a88f8f00ba3e541ab83551f1e017419b8069001217340ac8f15042e023a7cac77524ae3eca41bc06922e11dd61aa8337001220dc1608fbd0b4a383c7dc87751f1e108c7ca4e0f8712330e0348cbf8b8245c23bac38900d24592160c389064e11c4160433780123e8c7dd83368ce717d431c43378eea04c40048fa30b4e330c65f87110e0e3ecc41b8f9b1c1e3e3c3399251066e3c52707c0090e22383c7d947759ea21dd47ca8fa300123edc7ddc35d1f353ede0048fa30b4e1c447d991d9246620dc004870d0e0e11f47dd8fbd1f7e3edc21f8a4ca3b348c47d150f7861e43da3f5c8550fd5219e08091d88fab1fb43ea4673906e00242d383210e1a1c1c7dd8fbd1f7e10fc3538a4d1f6e48fc3ea87ed1002219c1a285d5089a19cc2148fb8a46300242d38321068a113492d4e0f8e0e3ef42e38475056e383a8ecc2b702a120de00485831f351fce0798354885316fc9184423836e095c33d91d88673475c2ea433780760c843e687d5110e1fb43f98801066e0ce41a28429084614841ce84cd106e11828b1c1bf056e458a5a1c45b16854a261cc9170a4131714904482d911a20b293bd1bd09d6042420d5237a46e1bca1aac3551f2949d60db825f03e549ce18f833883eb06dc0fa523f836e16a40fa52318e9e1bca8f7c071037e0adc8f74e0f80121c3437c86a71f7529362cc927490ef062c09243559c1e05a41aa446f836e48c21aac46f1f66383c91f846f064e21dc707815d02c63d4478a8073020247fc0a8831103420d5475f85c50b92170415d8f8f04fa0a2c12a8a4ca4cf11742668837906e220c420525d8b52495291fc473247d496e004870d1f763efc21f85510971488603791509983160c2d1867b0ba911be2378fb28ff7499c416446f88de3e3c7078fa300aa00241b585a7064205747a887fb08ea11347de925b06891fee00485cd07264912237c1bf1f46383c02a800906d6169c1908cc1089a0d143fd888502ba058c3c68f511e2a01c423784af249a488403f4cc19f460024707836b10ee17341c98cc0998b17d43a78664998306fc00485cd198a3304478870d0e0e3eec7de8fbf0d4e171c37987510e9e3ee433d8a8b0d2e1d8c2cc84b50af610d421d922b8bee13aa43bc0090b9a0872237c10108de01546628cc12456))) (q (ReplayFast.packedGroup 6 0x45162cb81e69f9f429484183d71f9303cc7824fb59f6a432a7e0d17d10c617527dac71121753b2e1eb8eca84b7418401e8591217640c407980f51e0a4294753836d046a0ed4048825a9f5f03d47534fab807a16447d58fad8ff21dfc0e64fab884e49ca75ec357071641848658ebd21493e662db925a9f1b16f42cb8f4fa516081c0f490f703cd3c4e034927e9d97420c764c06922f13b0e15f8a6e9d7b16a40778ea707b21a148184ebba14a418478283cd20613ac601e81cc879b16a47e443c7878e134c1e64e658e9e469a551c03b2561207613885c322c11dd6080877523fd10f6138919287b348bc8f5417f887a3ed20bec5c7056e45ea001c3d902fa3ac400181611d81000e1ec80031d760e347618009103a3af41ab85a701ea05fc732417d87b2207475e817d000600248eb8f951d962a8c3848ec095473e5476585b101ea39941ab838d1d863aec0bfc17f23d50f6600483d702fa0f64108806701ea000c1c5835700123e6473a83b515463e4c3cf92b71f510f6600483d707b13b1e29f882710993ae614582a48fe7171c10343d980063ae41c4848d07b21fcc0044ec585263ee275cc81d23b13ade115857a954745347d5481f8ad218e240ec17d00ce45323f9c7070e1a3ebc7d68fb1236a3eaa04ac5fd012a08ba1ecc3d91f4e0e347d243d987120e2c7e0417d82fa3adc004800307b23af42da8eb906ae1fcc760838d24ba3b0a3f9c17d1d6e002400191d707b23af43f98eb91d8a3b1c761919f154616d475d835701ea399401b83b50802207c40e913523960cd4249834495473b343488aa29d8f467c382870b1d923b2a762c6850d0619f47618ec5256e3b1a44bc5bf23510f6675c835707163b0c75d85a90d0a47b4431913523d603d4732417d80120f5c004817d1f1a01a41ec479f8b12024401b823904b702c48a291cc82fb0024001808302fa3f3c7cc838d1f4a3e4c12a8059036e0d5c07a825b02c23d3a12dce75076a00dc048831f04b63c4c21383350fe21e7c3b8889701b9096e8ff819504b52a8e24b8aa29f9f3e4c1ab8fa722c649dc90b866d10c247b495a8fce82fb0e241c5817d25454af629c81b2a577110409552b9a22e220295bc5b70b261a342f352a39f4a01a4951417d80d205f295ac7111f4d4ace1d991c09f9f3e741c48f9882fb0f6c0be91510e0a17142e08fcea563109c19a52af8b2a4a52956c31305e14aae88c86fca553141c39d52a780ca47fa952c5c122a14a8e1ed91510b823f12950c8290f51225e07c8896a3af022c0014fcb8a06110a7e4d2170d0a475a7c8c18b02513b2676491b51d993aae28283c287b30f6c8a885c11f2105f61ed91510b823f22001c009000605f41ec80671f963ac4950808d00823aaa950c06721f23af41088ec31d72169c92ec68524ba218c89a80f51cca47ac75d525da3da3aea7e5c00900060f647e5806721f20f5c92e529b8236042a8f5c03723d546d635384289f97019c87c8fca87b305f400191b52536443475e8eb70b6a3ac402e8fbd0fa61ffc1a2845107b14a6e00483d725354a762c69272a537000c8da910d1e9e49767d8924724b946d60be8003236a3ac48d78ebd042e2a1c7cf8451035e12f47605299a24a0cca947c1f50e720d128dac17d000600248d782171f9603d41eb8fa71f1a3e4c73a85a901222a1c443c137110d3f2e1eb8f4e9f3f2a1c09b8a0482fb3e7c00491b5221a05f2755c1591d553e7e7cf91af1f960f5c00452778b5216d47d34f9f9f3e002292ec1611f49496e34885e4a4af16e4932525188562e0a922c5552399490e9218344a47f142c91bc443246713841e2523190421fd27cfd16700d2436c7cf8f9d06de3f028dcc68515153eae1ed83d71f5546be034834ea21b01a486d4cbd8a6a06a265dc3a1013d32de65c8cbd09d52e26187910c8f470b9416144b78ef61f4a001c0091712010400183d71d56059c1eccec1248e3b3212ec3b52399000e9198b89002201940a6819504ba000c86d8041007e00a40048ebd1cea3e647898091076a3e4c0d7825b0b7a0f6419a87f5228602c41ed82391f563ea42c9868d0bd10f6620e8427096e3e9212dcebd1cea3e4c12d8f8c84bb019400190db0012459c923825c85a30f5c7d8425d80123ec41ac8fa084b7024402c82550f4505f675e83591d75000e5c4803f005200440328009246646bc918814d00063e540be8ec31d7a399475d85a723d605fe89a8eb910c61a148f6417d87ae46e2001c195008200fc014800900063b0c75e8e651d763adc8f587f101fb19b47de400387ae0f441ec8fa7196e32ec73a8f991e263e34048831f23d606dc02c87f10fea1dc43cf914301fe03f400180dd02fe05f412d825d05a148ce0428b88a46301941a7522fa24a47b28ebd1d723d93e7e1bc836d1f3d487e8f685830076218c89a9272a42f016492e520b8b5207ca8f6c5830ba947762e08352a36b3b0c1b78ebaa35b1a1433e8fc8971300248d68b88a3671ce47de51ada48e01941a78fcb07ae3b327e5c4bd0aa23ec25c4c0091f9601941a7808d01ea08448da91b30fe60f5c8cf8eb91d823adc2db85b523ba059c8d691ff035e3ef43e987ff068a125c76686911711477633886831d8a164c2f251b3869e46ca8dac00923660d841eb8ec0a3673af47c68f931cea016412a8091236a47fc0ca87a381ba) (q (ReplayFast.packedGroup 6 0x1d2a992c6df0e914c8e29480db033d4c862cd81e8a63f073c98d931d8e66092298dc1cf054d4c662088482a62f1ad41545315873a0f9a989c06d004d4c463169136a61f224c408853aa61b18bc985c0c704994c268b583e6a55716fc9555307861a1d24872819ca60b16fc37953038b8a0d3240cc81907c54c068de86d4a5ff194c3a552fd8e9620641f352fb849a02742ff83a4a5b70ab496bc2e504914b460508188a59713e435f872ca5931afc42b5293821a110a8b0c82f0859443621a84eaa1970cfc232508381ce09ea3c4c7891035418640787ae9ff3171441b47ed8fda224a7e6c3a509d53e1e12382270c7117be25585ee9e9704c436c82bc9d6307dc13a4ea78b2e079272fc073069d383e2c891d69b9b165c531c04303cd0a1e1c5910c83231654971412d808a04b40b9819109d5096e143878f22fa3ac412d42879c1e4b5c8b0425b9f9a0a1c6e68ea71e0a420c7a58a63041e3fe42da92d71f0e096c72f906106be4b6c865878ca1df01ac87750318b6a07ca753cea7206145867c392da9d4f096c72f8f8706ae418401891611f9a164493092cb1d4d49863e191d6a2c34184964908304b6397c0188f4b14c60d5c7c3820f25b649847fc50cb8cda07d27c3cf4b04b6397c02880551f0e45848414f4b84b6397c7a5805521953d2e7a590cba592420a7a5c25b1cbe4b4412d8e5f21960dac2d392db0f1a19b48e58f4b06892076036881c9f5f10fc3e447a580d61e927a5c44d1b9a096c72f92fb1f5e3e1c0b192931e954bee6e6806d1f7a3fe297bc02f0f864bd2975c05100fd4b266e6806f25920a1a972c5a90b0a1a142ea52e38b6e1a442f352cb81e2373293fc52f0eb1383e6e6828706ae3c1470790829e0b01bc65f4a63850e096c72f8f0524fe0d5c65f8a62a4ff3c14143927f21064b262e0915125ee4b8a93fc25b1cbe4b2493f529d88564a72964c2871e0a373421e8ff925ca04042da825b1cbe014c6e687a5251f113494750a58f261f4a782cdcd00d64b9221ec06d08793736965825b1cbe3c140279061006201fc3c7913525924b946e6855524e6473420e924d1d4e0ed48524dcda596096c72f8f05009e4184018807f0f1a19b46e68ff924aa40c2965d2cb0f1a19b412d8e5f1b9a3fe4782804f206209540f752cba0c2096c72f8377219600c4782804f25954a7e2b5929ea593096c93f8e5ea29b011c0f350d588e6454285dc7d306ae1e4a6e6c25b1cbe4b2412d8e5f206237347e6802f229a432c782804f25961e3c8be92c121aa05a40b190bb1e9610fc830924d0b22475c7534eb1a0c216447584dcd84b6397c8a690cb1b9a372c10792e525d63f2297cc0490b3a0a8c0f4514d84b60a1c2e1914d210601d42e6915122e20e6497bc47325c94bd62c291d6a5e7119c7d9c0971f654bc603f92ef8f1e4bb68be81cca5d7012493f52e98fca0a128fdc5a706d600bc2c291faa5cf17f411752e59f5e3e1a966c5710ac21b52869c5850b4619ec7e091d688db00ac027807e850f11b49668ea721a60a1c86585a3214a19e41ec9060a5c742ec12d81691cbd4b86015807ea5bf00ac2d1867923f747ec03f446d850e432c12d92df1cbd119e236846709d54b7e1be90a4a5bb0e9c8e652db84b601fc72f52d9a49a10747d69272a59b03c478292cd21a54b5e12d92d11cbd4b5603f878f22fa08d40e34287a1a60a1c84183d521494b4e93991cd09ee101490cc3bf101e20f2143c25b1cbe0a1c02891611f0d0a1e90c90a504b6397c96992d1050d4b4e12d8e5f06e24182143d03121a60a1c852806f04b6397c03f878f0f1a44d4336846f1ff24b549698ea6a5ab4b540248fcd04ba418296acdcd1b96418412e8fcd1f1b083c7c6446f8b5e11ba969c0f1050f3c1412d8e5f050e4b460189060a59f16542f2428784b6397c02790312596434c12c87910fca429433e8286a59b0f6c85252cb84b6397c03f816902ba42ec7c3919d14c7298c84152c982ba3e1a963c07322f14b161d392c38b22473292ec5af00564972960c58f039909762c8825ca57f0e7c30052b585160af2958d27325471fe43ca807ea4ff058c7a5527780de45e290cd2191e95497612f925b80fe477c0f9522f870e17aa90cc25b1cbe055c0b28f87233a42ea8b0c25b1cbe46740b490ba9f9301c47c64faf84b6057472f4ecb8b92081a707c25b1cbe298e1b290a487f31a141b185d484b73f24852825b07f20e3476543f9a1964294818906107f20dbc34283d91f5d0fe612d83f92196168c2d390d31c1e420a1fcd0a504b60e341fc8ff90b6a16bc8418cc321a50fe612d838d0b4215546e68dcb00ce08448b09061011e48647e6803d1e960aac86a919f085629743e38a6106b21fdc841833b21f20fe42568a62a3af00d411a91c6a33f00ec0e64fcf871a010c109921a9f6b01740fa4ebd905e20fa75dc59d03d11e6e145830f0579096e6e68dcb2176096c7e680431f9e01a47da919f21961e6c7fc91331d7a172410390f71d76079a75ed19f21963ed412d8fcd008642ec0f48ebb8b3a1c2c86a479b9f9e475c8cf90cb0f363af475d51d98abe45c28ebcfcf00d23ed412d8fcd2353010c04651a785f644228cfcf131f9d464e06383c68f373f3c0348fb504b63f34021879a9f6b096c7e682131f69458e033808ca2c3084c02180671f19453678283d72149) (ReplayFast.packedGroup 6 0x16f410348cb89ae13a41e5881700860b64175824d11964ef40bc8175047224ac1dc8aad25be03b49ea52df955a137c17082070b8e1d743298ada925708e45e0892b19ca081c2e485bd1a6a351402a836b0afe4b7c69d492b84ae28ea465c049008607549de88cb178224460b18c5e920f11c415e48cb84720ee455a481785b20bac12684e902ee0b8426b8179102e24440de81c517464f3401383cb064e232c4838239278a30545fe8c0117ea4f0c13b867704ae303449982130bc62ea41af892a920f0c9c26b84e907960bac0b982e1182237146a58d6d120e09dc67c8257125e02b445949078b5a00dc106820f17aa36d41af805500fe19ec91391ec91970b64175824d09ae13a41e58913119630444838d4a91970b64175824d09ae13a40bc817712220f2c0de8027279a071440b82e1278a09dc4654911902e0b64175824d02ee0b840bc93cf27b24efc48993db04ee06fc01393c7277e05cc4578c11199e02a448853dba77e05dc0bc93c127b6232c6e28ccf04ae00d467c81bf1222009a465d3c102f205d4076817702f24f540df88cb004d4f6e9e0817902ea30549ebc25901da2fa29dfd3d7277e30429ecc4e909ae0f2a9ebc2350472333a9ead3d504b2095467e53d589d2137c26b84e5184e095c62153d382f205d407653cf85b20bac12684e909ae34849e78bf8a7a303b4615481785b20bac12684e909ae205c6908bf9279a4f3e1e58cb10476244c1db8d14a79b2fe469082d905d60934274817709ae05e40de8ba3004e0f2c68683270772162401b8d11279a261c8e6808b0ff22ef43ca93cea79b0d741af8d1d04262ef26e5cce504aa30b25d1c17702f2372a40bc81705b20bac12684e902ee135c0bc8ba3046e08e45f881bd004e0f2c5fe83270aca30040f393c7180a1a0c1ac899b130e4f2604585e30725493e0bc817501da094c92d4dcb83ce06f42b2802697470b64175824d102e135c27483cb278e244e0bb81791226245401348cb82ea245446580db185a0ee45f4481782ee05e440b80271a960b64175824d037a333c608823509d2135c1e58913120f0ed46c5481785b20bac1268dcb19f23044322817902ea0c9c6a58d6d006e16d40308817199e08d42c891c7120e1f0240bccf9064e35b403085b51a9600dc2b2817902ea079c40b8db504262f541af807f0f1a241e336925503e6493c620481799f20c9c6b680610b6a352c01b8ba305d605b40b982e106ba160c9e487f70ffe49cc8e691eb068a13dc1d784050a42209c40b83e701a6095413a88b3015a241a9e4c5b510ca0fe46c54dcf8b9a086a6e5c17702f206fc2e18027064e15942b993cd1822352c6b680372792333c0f3820d041e2f546da837700aa169c2c1807f243a21942ea86710e0e19946e7874f1b954f266a58037046a24464888db51a96164411a8037064e35b4472821117aa0d7c9e44911864e35b46a5835d10ba244447287c7011648745ea93cf80aa01fa9e6c4d709d20f2c9e284d709d20f2c11b8915278f4f1c5fe83b318094f2e0b48c08a793015493053c58aca0c9c9e28239122a4f1e1dc83b71a754f160bb817317fa30045f8858903ce08341078ba9181a00c41bb86810b4e1754431913524e610740b1812717d54f0e60a8c110afe0b64175824d17f205dc170817917ea09dc12b93c1046e2fc40de802717fa0c9c600806106ba108a9e0c17702f2241c4828026a77f08dc5f853bd808601245d4816317d54eee09b819890ab143417f8854a77302b40c3461b8c36189c2bd53b78b3211029dac7250bf613aa9d9c1c1037e09d29d8c13f028a009a9d7c51d0e3205bc27a8826a75b121c2458411097d4eae20884af0885132e15184caa75308a413d53a786520f0a9d2c4f126b54e8e31286190af54e8636186c90af54e7e28c851d16e94e762b5855f0da94e6e1cc83910b7645429ccd1310a81032e0658192a72f138426d8484a72b06749c9c7b50a7d4e4628e851f14614e3e8238e4906be419a9c6c1f704f14e2e2fb83a4a7130c1439f53879f6613aa9afc51526bd4c3e16b82d303f24cb2265c59d03d50ea626583a9085d09f6298875884f309f416f827890b713c4987885aa70b18ac1e15383880a20a29c0c1f7057d4dfe3b1937d8cbe4dda9bdc33704ed4de62cb81eaa6ef0c5c3ad53758832042a9b9c20b21f20aea9b8c30d0a561d2a3c4c59b03cd098e06d82630f120f9a98bc10d262d4dbe27e872ea6db1ab420d516f81a645ba3eec7dd04c507962cd81e48fbb1ef43ee536b83ee09da9b4c2d705a60b540fb82770e9e0aea9b3c4ef093e14ea9b2c59d0b361d0a9b1c49f086108f6110828104794d8630984fd0e614d7e1829136a6bb13f442d535b873a0efa9acc405092211829abc13108c14d5610091fca6a70cc419793518ef6210a9a7c6290c3a15ea992c52326494c9e2939326a69b2254964482b880a124436f843110561d22999c507060614bc3b08313226e1d643ad862126654ca61819328a68302fc9a0534b84460c5c13d53498a520c349935347839e0a929a2c5bd0bc94d0e324874aa68302d4013533f839e085299ec28b05514cee26d83c8a67307f415c47ed8fda0eea99bc39d07754ca62839328a66b197c18b827700da09ea999c5bf025d4cc6871874aa65f0804996c0e504e94cae3d98830a6531d9498853278c8e)))) (q (q (ReplayFast.packedGroup 6 0x18f40ed81d114bd205e62d8d2518ea010c5de8d1507aa205c6884c75800a164c025838d0bca31d40024dc598ea17926dac5931a431a342f24c758d2634c2355c5bd0bd5001600286ab1a192ad602981f4902f46740ab8c888d5700145fc8d21102e1aac11d8ab519611aae00288170d562ad60218049177a28360b18c5a8d57135c27483cb000a2fe469083b90b12205c01482d905d609343558bbd19620ee42c481cb14861f1c10e87f7239a0d5c1af91791a211aae65880290082316c0b991c70f8e1fdc355833a800b205c16c82eb049a13a426b800518220f2c6a58c7517aa010c9df8a0d010e35b46c583b506b22b4a506c005102e31d45ea8043199e352c6088029141a2ad46da836f1b152ad6002881718ea2f540218ccf1a9630440148ab4941b383c3e387f7141931d600288171a9600a46088c75199e01244ec4c759c1e1f1c90e8c751b6a2ad46b6805506be01fa63ace0f0f8e48741bb846d00fe434c62080531b8a4f4c1388cf8956b383c3e387f706a2283612e8d8a93b3058c63a46ab822a2762003c0910161001616c82eb049a205c0038005141a00a427484d7156a0f245e480f70d562f0260ec69117c91aae11c83b702ea1a0c0bc8589183a0d5c8e687f50fca1aaa60ecad31e0a0d645e24ab5941a13a426b83cb04724f1c465c04100860b6417388ca941b13a416c84d705ce2ea4021804107964efc9e388cb854a2ad2002c007102e00144658c01183a303450686810b8200a40248beb17fa0ddc2bf8c05256644d443185d502ca16948a88c0908e2306a60ec007000a232c60085c1102e13a426b83c9180a1a0c506804917fa4f1c5f5917122a20e1c9d58c09084e30743488b8e941b0014602868300f2205c01493bf17e2162c50693d89197001440b88cb06ca3012465c02900aa01fc3c791350052232a9ecd3bf238e2fc29cac05502f205d4076827117ea2b6e2da924e95ab351456a8ce4800b4f1c0024a0d8f8a1f94488c28504a64f4c07b4005922213a426b83c9000a01e4003881700520b64175824d02f205d407b8a0d1b0e3584782835701da09c46768ad580a616a49274a0d81a608e40ba8a0d02e6276403c81790d062b5c34e92e315a60e64246855115aa14a407684f5272a197c1868adaa5c70d5c1be8f051ad1244627484d70792001411c807905b20bac126833d278e4b8c1b28910a5c70cf403c8d8706d624461c98ad2800b001c40b80291222162c002805524c20d7c56cc3651a7500169718079005200141ab80f71e0a2b62002c58b23ae1f148a1823924c200149e380b095b3135c16c87430b16475c3e387f7047200a4175824d1aea13a426b83cb1a6a0ee419d86bf15b14b8e2c591d70f8a450c11c8029278e02c400292e324c14f360b48daea5c70d5c2ca807901ee3c147cc8d9d06ca35f2488c239102e0b64175824d09d2135c9e692e327b201240ea83cb156a0ee448853d980f208529e7d2a323994b8e11c800705b20bac12692e319ba1a44524868300114b8e00382d905d6093427484d70b2e0f2c11c8a4325c60ee46ae53cd800e21d49e2c17902ea2ab613880ec90eb01e407b479f87721e7a439c8730fee473234fc0f304f5001e175869f04a6205c16c824d000e00a443a8677155a2ea40218bfd277e2fc42c48285238e45f43f14aad8cee08e414287e310de45f43e881cb1782010c659487589d2135c60a8bd904720f2c9e28d4e800f1a7c12988170052001c9df88750b16471c3e287e5050a19dc3418d90800f0bac170869f04ee09ec40b82d9049a13a426b83cb0092094c0148007155a19dc9e793cd04720a143f1886f0fa224429e6cbfd06be4f329e7c67700fe1e3c3c891350fca0a1411c88cb97fa16249e391cc800f232c028805502ee05d49e18007029a4f3c9ebc16318c54f3e028800708e6058c96fc16918d5001e33b85f117de322c11c83b9000d232e02a8357279a4b7c4658d70a79b0d5c4658c00a5bf19dc11c82850fc621bc3e88d35119717247dd4875a77e2fc46698677050a1f8c43787d119651a7e46593cd0d3e2ed416c82eb049a205c96f8677277e05e40ba93d7043a4f643c887e5279e21d29edc51f27294f6601484e909be135c27293d900fe01540288169196e320c8ce8cc6a7b305a40ae8cc719064674659835f19714f5e0bc81751476096443ac0ed18491a7e34f82d905d6093440b88cb25be4efc33b81cb0f8a1f94144469fa79a0b64175824d102e232c96f93bf09ae137c27484e510ea00a45f88ba90b16471c3e0866d27ae1a7c5fa8ab980a611ba34fc5f10cee2fc42c58029238e45f443187c1036a004c00a82d905ce4f6460685bd17fa0c7c9ed87730d3e15ec2ca85df054e2ae29edc5ab0b5a306c600865527954f662d185d506ee2ff29ebc2d905d609340bc817527ae28ea9e6c2d905d6093440b88cb25be4efc9e68bf10b1619dc2f8802927b2471a9e6c4d709d2205c1e582d905d6093446592df0cee17c49df93cd0b16072c9ecc7c510e24f1c30b53cf84b20a129e6ccb3278b0ee40428a42a5bf4efc669858b182a072c3e387f725bd4f0e0b18c78a77b03b462152df982a00a4274817309ae0f2c6a783b913b2473419d92df17b2010408a8c78a5bf0dc46c848cb902e0b64175824d09d2135c1e588cb155b353c60a83b90472290c0ea8ab49257) (q (ReplayFast.packedGroup 6 0xdc45fe4aa390d20d4455153fd82c6319a9fdcd9106e2353a9fcc0050b260bac0bb82d902f217d4346863d0bd2091c0e881bd004d2a8e0aa8869000a164c19384e905d605dc16c84d702f20f145518dd78bea1a3431e8247037a009c0e892b6954700ac193817702f2375c0de802700924fe4029807f0f1e1e3489a866d08de36446a78c79076a2a8c91c8da4a7f3375c0bc8177064e06f4013804918ae055c0b28c85233a33c26ebc02b1bae33b46728cad27e3383c894825c9baf00ac029807f0f1e1e348be866d08de334c7078d4e90d312d40aa8c0d17a2361c67a8d4500a600ac1da837100fe1e3c3c691350cda47342aa886903e6375c61e53ef87c2309a9f4d18d0bc94bde13b93d2a4b300ac0188bfca37308542f64d9582d234fa66ed1d7190746fc0584c6b8b7a2ab25f5c04909952e0e336886918792ab610785e6896b12d4488c91117920dbc5e0491186ee0df469d44b582aa4fc438884b51812301434293f917d62fc42c2802f27f6487443285d50b4216949f793e8896b05549f887110b9a00ac6358911155a0e4c3428d831ac234ec6ce85a700aa160c2a8807f0f1e1e3489a91cb24e64f9c20e844d0969244627484d702f205dc63583c5000a166c0de93f1005605545c18711064e009c64185f50c7a18e411881d119ba50043c78791226a1f94a0189110d0a34ec6ce929d0e663652488c91102a9375e12993d299bb17346c183992371320e27484d718d60f140aa93f117061c442e68c830d0a337469f8399076a2e1266ec1550e224fc46358c830d0a5012641cd831b2234ec33d8dd698d705549f88711190631ac92c92f521a633743e393ff243a1a14a008d90a4b30554004868524b2334c2d183d9196549660aa80090e22331c9f88c8318d650043c7913523d632ca8fdcf0501ed320e015817902ea169c02a92f719052e0e0aa93f10e2205e40ba867127fa00ac5c18aad18d6169c02a91fb190700241ea83d719a6309492780ed04e232b2635c5cd09d2137c26b84e5196e4bdc8698053009e35c46748c31043a10f256acd3523f632ca556c02b0b9a13a426b817902ea0f141c98c6b1a6a34ec1ea83d71a9e30b45568ad498d700ac6358d610b4e015492c4c6b837a05dc0bc83b5130e2a0c01381d516452e0e9f881550e224ff42e684e902ee05cc26b84e502f20c9c6418d8319ba331c0de80271a7e0f141cc8049076a110c63589f5022a2e0a66ed2f721a6014c0278da519e24f1461c4c8382aa1c449f893fd0ce24ffc66e856702ba320a66ec00502aa4fc438893fd19ba19c4a02c32702ee05e40de80270092375c62f856702ae322a6ebc3271bae218c89a940323d6055c2b38c929baf33048f685a10b4a4fbc6eb4cdd8ce24ffc193802b0bea1a3c2e094010f1e487489a886519ba06f42cd94030af635748f591ed253a16946ca86a71b31500e0bb8179037a009c0248c6723d6317aa00c02b08da01fc02980510ace32149e28c20a7ff08d497a92f70f8a013c02887e5050a094c2b393d318414ff63388c0927f22fac5f88585005e4bbc9fdc07f00a24fea5f5d3f9064e05dc0bc81bd004e01245f5815727f7159c5f753f99802169c02a8bfd0062496692c91eca7ef2fc460091fb80aa47ea9f8cbc10e222f345d4815517921a149f883d8a7eb11340a653f38d1e16fc66253f18b4216942d38be1178a4fbe2389150a7db1a3c5f253eb8d1e18ea9f4cc1b19b64bdc8698053009e375c68293c518914f9e02a8344a7cb05dc0b98d798092049a47ac5f523c1205e6bc8d7d149a35d20aac8171a3a1c4440b8d1d02aa34341b78d148acf05dc0ba84730299055640b8d1d0ace4f8c0148bf902aa010c6868cb11a2a3eb48f54155902e34742b380291a3200145de815511ea01fa9f1c5831a1934c60ed824691eb1e3c89a80291a1a160c939841d11ea1c346948a4d1a6105560bb817500aa014c0288d1119c232242398155056e23d63838d2c8acf205c68e800505d605dc16c817911ea009c0de81bf0ace15d41238ce10b524f8a976d2ed10c54f8e68a8bf909d2135c68683c506de0f64338863c91eb345440b8d1d17f213a426b83271a1a0f14688836f076a261c1c980f311570f5c615481797f20014274817709ae05e440b88ab004e0c9c6868d111a2a0f141da88f527c61a341ea8d24a7c72fe468683b51a62266c68c855107ee266247acd0d0ae6164c26b84e5091a34c434986390e6634a42208425132522ae0de82d905d6091c2ba8817231a00142c988ab11ea178c6e2d1c90c7923d62c98dc491572fe40de82d905d6091c0b988e3115602b48e488f4a31b05dc0bc918ca7c30f5495b8d24a7bf19c42f353dd85d60b840bc81750b6e16f49ecc27701d94f462b48640a5d70cec3fc877f233d49762138a90902f205c92e8bbd02d2346292ecd0d102e34640208c5b084e139426b844317f234548e483b5010a2a4240bcd0d17f20bac17088170b6e16f42dd8d2519c209dc688925d177a0e3468a91c9076a0d640428a82a4bb01840bc817506be49749e848179a1a00a40028bf905d60b6440b804100922ef41238cb11b6a349468a837107aa097468887f9233a1e549758c88a78f0e1c9dfcd1107aa34526dac59309d2135c34685f518eb0f1431e48179a1a00142c98bf9102e1a342fa8db5071a34548e4804b076a) (ReplayFast.packedGroup 6 0x16f434fc69f040d241660282350011239e6388bfc86a327d41a848b189d2137c26b84e5180208d465b435185d624bc1a88155000a0b8413a88e711624f544728905125a4bd43e387f723d6372a496cc3d04aa33d2482ccad04aa3092472c5f524f122c647382e105d609d416c892f048e05cc4728905116202b48e4892c91cb0d4417082eb04ea28ec08884e902ee135c0bc83c511ca371401348e785c20bac13a8a3b06a204440aa8c0117ea2fa412a832702ee05e46e2918d004e239c8b84dc589d2135c1e28087010a294c1f68a5494770d444fa8dc51475374e04280269b8b0bac4fa84e905b224bc12383510222055426b8dc5078a2b6c1da8dd71ba608d40438ad29baf244c11a8dd387ae3092473c08b11cd37161ac8ada9b6b0d646a24da585d60b8497b4c71846a32ca497c3510222055400284e905d605dc17084d702f206f402183c5231a009c47289f504ea28ec49793d5250619c43468c7107ae309a638c5b504aa30b41ac83d9187924be49783b515b70f5c6164a3b87ae2fa24fac0f302212396193811102aa300469a83b501e60c9c67482eb05c209d46188255125d0d46088817702f20d446b0832711ca06f4021802691cb33b4602811102aa0bac16c82e1048e002411a80f304ea30d412a8a3b010a4f021a8cced02220d44472498581e630d2472cc05022205544c2800491c705dc0bc88e311ca009a4c2c5b500c205e40ba80ed186a49543e683e122fa36442fa84b50cd216dc8c68d8700864bd400444b58d1e36721a8c2eb05c20716079827482230bac170817902ea0714638811117920d446b0805524b2055460284b500124b541af8d3a896b055425a8351130a04442de80050b26083c2f386931b3907160e280050bea055425a8351130a1a342db866902222f246b0805524b20bac17089f504ea2b6c67649f5800a17d40aa84b506a2261434685b70cd209c407b41c586a2055425a8985000a0d5c57f4111838a49640888155096a0d444c2800507da35d41da8c0113ea2faa6bacd3500aa0f541eb8d4f185a17d434685b70cd209c456d8ce497d72fac60041c582222ea41da8bc0822300140aa84b506a2261427484d7022207145da83c51aea49c42db868d037a164c0bb81791b4a266c01381d1152d36962fa86650c720b9c27283f717ca1ccc66287610d6626642bd41c585b20bac0e282470222055400284b506a226146da8d75978a331e1ea8bd898e34f6407b4aff8b262bfa088c35102220d941b88d3495ff1a348e1411186a2044457f8c0097d70f5460a4affa4b20f5460a89f587ae4e545f4411182aa12d41a88985000a13a417582d909ae00ac08881c515fe091c1e28d3524e215661ea8d4e8223055425a8351130a001427482eb05b2137c26b84e50222091c65b83d50ab10446088802b02aa001425a8351130a13a426b83c517d631c41078ce900a601fc3c7878d0f3219b4003846f13e931c60bc8177037a290c47b802703b6297a551cd4f154630b25f5c05509d2135c1e281110056055425a8351130a001403f83d50f1e1e443cc87e5000e2fac4fac20f037a05dc0bc89f524e207440e78941004d2fae0028155096a0d444c2859302f205d407b93dd01da094c9ef8284954710f467249f589d20bac26f82e109ae13940bc817504ee4ef2088caa30f1a19b43c78155046a08c40158005096a0d444c289f518e20f5408885599b6a334a088c3d5064244d4118802b09d205cc26f84d709ca0f149388d4f239a15542ac858d1ba60f5c5f58c4318f2493c67e820f022131c689a8235046213a40b984d719720f1469a9271063e47346b885590b1a11bc6ba8ce917d6083c6318111939a028c08849f582aa12d41a889f513092a8e0aa8235046212d41a8898525c227d602a805319d232e41078ba300924f5a4c2c4e902ee05cc26b8179181a2f446c38d6900560d9419080551546331c11a8ccb037a0f141c98d4513ea26144c380a3004e012463881110f1e01fa088d1350eee044419a4cc7981a2f446c38d6915460d94274817709ae05e46638ccb037a0f141c98ad3130e009c0ed8b229b2b476c19a4cc7954601541b2802b02f205d41ea807f24c236e43c785550f32001c61e924f01da09c467a4aa3876a35121a8c155096a2a8c5e883511a8a05e40bb8327037e009c0148c0d1b0e2bfc665804918eb058c6384aff86e24fc2551c351000a0bac16c8593154617d434692b7041e091c6e24aa3800a45e41c38aa315fe1a4c9e64aff954645e41c393cb154645e41c38aff02d2360a57fcaa322f20e1c27484d7078a0d446ca815505d60b641da81691b4a19f454b820f048e331c11a8ad6954745e41c384e909ae0f14002859306a2172417582d9179a21a45f2870f0bce2f741078733048e18fa434c69317c90d46434835115462f245d488690b7600142c9832709d205dc26b84e502f22bfc2fa868d18ea06f401383c5178201249fc863d076a2ec41c381d1179a110c92e4c75800a21a457f868d0bea164c27482eb05b2135c1238c7495ff2a8c5dc8bc910d2055417582e104ee2f6412b867d17922ea427484d7078a2f041da8a5515fe178c5834cf182ca33c2551c15510d200142c9832709d20bac0bb82d909ae05e45518bf500a64ffc1e2925900fe1e34336846f1bae30528efc07f23be11ba9ffcaa3180a))) (q (ReplayFast.packedGroup 6 0x324c4458ca697df30345f78bf518360dac3f34581811221d403585811b8b00ac7074581811201346cc887500da00143478d7d0b0237149318cf48b0315ac002868f0ce217d4044804d09be0b841b585a700fe4874432866f0baa1d642c086a71bbd3b2e26f82e105ce139435987330eb1383e0ae8bee989b31242df8dd31899375e2c191cc9ba717d43a7868f0ccd372e0fc86689b6b36d41b58dc586ca361a6dacd6906fa35826ccc08900f235b26c5c5af08de07cc12f8c2a9adb01bc07b4d4ba29e1cba667c047199d33e6038814c98e331c46c34ccf8b3609140f34cc58106304264ec0ef011131c66da8d6898830b6426b863f0c7a166439f457582ee05e42b98575004d304607a8088925f34544978c2a980b16fc3344bd58082049a4ecc35700fd1e4605791430f2100160028d8a916305dc0bc81bf00ea009a002cc05199e352c26b84e9078622c46208005182205cc0bc8c7117aa0dc402787c30462034402289d898e30bac16c817302f200fc12480d08f87164401e87c3238d30160028c1102ee05e40de8047198a33e46cc8c71004e352c1938d6d00c216d460280ef17aa00c49274c05800a30440bc804702ee31c40de8027064e30146b64c7198e201cc0348c9c9b3337146cc8bd49b8b372c0348dc49b9700146088047037a05dc0bc8027064e37166a583591ad936661b88d4a998b33140338071193b32740ae8bd4998b00146088047037a05dc0bc8027064e31c66b688b1180b0f5c62048b1800a03c46084005980a2f546388c410142001403588b0980b31c462080a1180931c60508c7117aa0f5c6b68069000931c606980a110e9319e33681ee983b03940444c158a560672602c06300092ff603793d297e30d949714beba46247325f4c57f0ba92ea668a8d91174711bc6764aa38a020be43974a3b94a6036c50249f591f624be1ed892d87ae35c2489c0751d952416280872e91f713a426f84d709ca30d462183d5186123269fb8c0c9163057464e455981122ef42ac8bad00da22c416c82eb119209340268bd5175208e447d8c1d17522f5411c84e909ae2f241e48683076e2b5a47dcbb9177a2f64465c6770f9523265de88cb11922f6433e8bc891c7331409748cb916202242ac8bad00da01ac17082e7057223245dc8bbd05d60b845ec827704ae21a457548c991622bfc1ab88c88f97095c3e5846e91932f2445880890ab22eb40358bb300da2ee40378bc50fce0f545f08bd90b721a342fa80e50cd122c60448559175a01bc5e2806d177216d45d48bbd17a22f24342836307b22f0234fc48b08b62ba22acc0d301ed12d61d7882886a3164c2f4415586d221fa088c03d0b22232c7074089822200141a880890ab205546c38211256d05560888351037e156469d817702f2173434f81550086009c1938d6106ba0c9c0bb817302ea22b446488f1071e12d447c84af029a23ec09b8c92896b107408a93e518cd05562ac815501121a7c0888d3b000a17d427484d7078a0bac16c84e5048e24144718a430082021c52084b5065a18f4522859908911a7e0888351037e156469d8583180a001404485f509d2135c1e2815505d605dc16c8179041a091c00491d722fa218c0428027064e15946b0863d06ba169c33891ec8ab304441a881bf02aa05dc0bc85590d3e084410688b1064e374a458c8b11a8a332c6b483b5006e08d42c891c706b2232e89491cc916313a426f84d709ca1a1447388b123d60f643fc85a70efe4bd465b48b19a6a32cc2d392f50b0a3f0234fc69f1162232c473c36306de34d2465c8b106a2022432281ed119634d41eb8aa29197055434f86850ab205cc0ba83b523d61fd441092bd080122c61a88111037e02242e1817702f20c9c4fa80268d3f00141a884e909ae04440df83c501124adc21e81550ab20bac0bb82d902f235141da869f064e009c0218247199608d4465469f987a0f5c6b44559811200142ac869f256e303234fc3510112156421e8be9022206fc0bb81790d3e010c458469f837e2ff41b78be902ee05e434f88b1804e0c9c1eb8c008d3f010416c82e7054a021c52e455982220d440df8bfd02aa08441068c0d17e2021401e858302ee05e401383271802169c97683f8811304441a88155125a1564106869f01122fc46068c1517fa00f42c2836f147502260aa811106a224b42ac820d0d3e0224473892f1161239e274815502220d4426b81bf078a24b42ac82d905d60834123869f000a02144894089837e05dc0bc83270b92009c04491708d3f301469d8d911b0e0024869837306ba360c6b082c10e0e36622acc92d02220d440df815502ee05e44738559180a36446c3867b0d3e0c9c765802704a6010c0048ad3a5ea261697487c48d3f15646c881111ac20f844c2455982220d4417582e10ab2010c8c6869e8ab305540888351125a239c27484d7037e0f1400282eb05b2091c48985590b9227d604391708ab313a426b83c517d615641da808715a60d641b78d688ab3156469a491382ee05e401389130aca15cc320863d0d360fbc3b2891891cf08c44fa88e7120927d60218ba291cf239c4fa836f181a08d466549f5837e239c0bb817913ea22c41938027005231c411a8ccb235a334c2d183d898e32fc46068c150b2228ee9768cc093eb0cf45f5892f846a0f54669492d82220d4417582e10422) (q (ReplayFast.packedGroup 6 0x7400d807f278e0ed43c7878d1a4a44d433685f50b6e49c48e6857b27c2091c2c6820f1a52338435392691a59217632a807907211e4e1b28d148cab195442e8d0c8cab19540378327099622c46708053005a00144968d19070e2bfc6928d8b0fa623243c9492d8caa01cc4a74655864e132c458802d02ee05e401388c91a1a217432a8d19125a253e0af8c88925b346468681bd196216440448fab25b2316a32ac2e105ce19548ce83870586253a42ec3711a29132e0068089008a28340068089008a132c42e892d27ae058c0068089008a31e41f08c1e925b0034445c0f101112176016888b0b7a00340448015000a164c2fa868d10ba4782445c88b099600340448013002a00140168593125a00346748cfd1b4a4fba56cc4df05c21d843ad488b899600340448013002a0014016859310ea222c496c5f50d1a16dc2bd885d90ba17d4009801511c70b6426b866511c63b2a445c1ed005200346d288fb00a607b403f878d0cda11bc4968ba890eb21d41af83711ac121d656c8d3490bb18e4066863a8997058c265471b8d26452a2c0c591233d132e016800d0112011496f800d247100b603c802d122200b46a283711b0d00b60168d1d1a8a00c438d8cf510ba35a426585b500a601fc4458b830f19132e016871b19ea014c2c08079000a132c43a8cca90bb00b438d8cf500a6160468e8d45006200140b9817910ba003403784cb187a01fc665878f0f1a091489a866d01a249541d3924490bb0c9c016858102ee05e442e8ccb15ab06f4023802690bb160438d802d19ea014c42e486ba2fa16440e6471b805a160443583270e3622c2435cd691b0e03c4432c3d718792176265871b808a31d2265cd4502db1644018817302f201fc3e1878f046244d496e80d0805b05b401680311a7500b60b6802d09962174026806f1a2a1c6c676485d899605b467680531a2a16a4927871b986a4294435456780a6108a265c581005a0c9c458804527fa05b6016858102da132c0068045008e1c6c56a868510ba4f145f7856719824f0a2b3c00d10ca487403f805102c631442b392de97df32cc62f85851a9e168c2ea8ba590c645f48dd485d808e2e946598c2d0b0a21725d2c685001a011c0228ba502ea1fe489a879510c601fc8f6804f00a216946108c49056e48425d2c5830d0a49cc5d2878f00fe013c02884a51842159c61c4ba58b0645f45d28865243a01fc02781cd18492e968be8583174a073462a4ba5a3da1694660917d0b060c9c002929d039a334c66d8cd70bea1a9c2cc91e095ab16040b684cb008e32c49f180f11856217602792f08e3716042658045001a05b4016871b00fe014c0288c57190a159c678471b8b02132c023816d243a219438d858525dd1c6e6598cb1195a160c34285a90ba9132e0b6802d064e05dc0bc88b109960e9c38d885d00fe1e3c3c691350cda2fc48e08cb319ca06f4435802700de30b242ec17702f201340298027037a32b238dc58102da132c016832711621c6c1d3878f243a44d44328bf123824b9467244cb805a0c9c458816d0b0205cc0bc80d10462132c42e87c7243a1c6e03f8053009e03c461344cb800a05e40b980d1048a0c9c4588cb1195a1a1402985a900fe1e3490e866d10ca21ac90591ed099505b601683270b0201e40028029006200bc458816c899730b41298bfc82db21d4659402d8b0200145d285f517de05b40148031005a34ec3428ad518be0914265870d1aa505b65fa871b014200140b981791ac2015403f878f226a306c068824502da34ea60dc3a71bae34ea5fac71b17ea1e3c03f8055181b013c0788c3097eb028400284e902e6137c26b84e502f244d48be8bf523820e9c0688231048a21740b68cb697eb34d456dc0f115b51c6e023804501421c6c3c7807f00aa4f5a38dd17d0e3632cc5d0c58503991c6e8be91350b0605b40e68cb882db160c18f816d00aa169c03f878d243a472c4328345181a1c6c38e8ba1036a1dca5f7c00502e605e468880550b4e232403f878f243a44d48be886517de2fc4068804527c6343462d85d524e64a74338841d1a52452c6204bf1874e34548e08d0c97df0014118824510ba32c25d2c58102e62fbc5f88ba51ae234d4660858310c6219489a921d24e601fc20e8051191e058c9258c62974b02840b680550b4e01fc3c7878d243a44d48e58865068a2fd45d28d4f181b14842d3858307f247341ce92d297eb0f546608d3a97e300c46a78d3507aa34ea5f7d3bf1a4923260188d0c9117014c0068029249d21d610d8cce8b0302246cc887500da16044458ce919fa0f54676488b811221d403685811b3236d4445806b1b8a0224026807f0f1a19b490588c904ae4efa464c08900d60574650488b8112013468e8c0d19ea36e401591de8b03160400285f5011221d4035806d1b32232460e888b1ad233d464c87e7180a36fa445cd9910ea2324044804d11161f4c90e925900fd222e6cc88750b02307400285f5011201ac0368c05111633a49068c8e9117022443a806b00da013444548c997e2361c1b58d608b0300142fa808910ea01ac0368d99009a2fbc46480e50b012326338808910ea01b46cc801b003a01e400281730c3615ec2cd8629072636d410c88c9139629040568a8297df16fc4458d69180233a46478d6100560df4852920c91172fbc015815d190a) (ReplayFast.packedGroup 6 0x5b45e28bc106da0c9c45888ab008a2ed47d58bb082db132c016816c879b132c0168bc90b022eb41e683d717890f36096802d09962f345e48bd106f22ef42c08bad064e1c6c4588bb9079a2f0238dcbcd17922f441bc8bbd001a2f041cc83cd22ca2ee22c0c02d0b02132e26580631939132e2658c1100d204b426fc4df1aca35841b68d3489bf137c69f83611a75137e1ad83591b05132e0968c1105d6137c17084e502ea01a4041806700ca020413a848314a63e7c6448c8504aa3082096c4cb025a01a460844cb805a1c6c1ab812d17820e1c5e883270f8622c42ac80451762011c5da8bbd09962f645d28cc0899700b42ac812d064e1c6c3e188b1018205dc03a81bf268200141ab8bc1070e2f442c18029008a2ec40238bb509962f742cc85f527da18f23e1cbc1070e2f445de8bc90d0a0d5c5dc85a9079a47b45d6886100de19b43e185c117fa4544129847303e601745d947c380de369238dc02d0ab203c401680050e361f0c5e8471b922200b42ac80050e362f4407887c3975a2f2457f83db17b11c6e016855917922f045de812d064e1a1438d88b1177203c41e68bac8e37160c006871b10c633042ea8bd90b4a47742388be0825b04b40168bc502db05b45e4471ba2fa160c0148047039a2ed20b6c02d0ab20f5c0b6412d825a304232ac8e71ac20d7469d412d825a195417582e102ea019c03182750f86358461888e70e351f0e09682e100ce0bac031827509be13a4032800509ae13943e18c35184e30841b183d50fce313462147c38caa04b4170806705d6018c13a81750e360d741b18d3a8e37020451d412d825a35a40168bd11b0e1c6c6084655998a195238dc06310c91956096839289973eb494e416d81e22eb2096c02d000a05b41c68869005a05b41c68005025a132c2fa85b7125a00b41c6858181e21562096c02d02da0e345e08bc9178a15641ab8005115616040968cc70d4e2f9421484af149904b65da803d0b220bbc274817705b2137c17384e5054e2f7496087c70fee49cc94e841d025a2ec22c0c38d005a2f04002855911562ed41ab85930caa2f9439987c30ff21dfc3c9858104622ec421f871a8f8700f42c892c324e60e9c20e927a8cab2f843818bdc82db00142c9816d268a001457f86548f1f03d410a465582da00142c9802d05d60b8417382770caa1e3c3e1806327aa02041a885b90576293a3e1c02d09951e4e01e8591238d1e3e01680890f1e00fc265478f800a05b42c993e88cab2ef432a8089007e4fa232acd111a4a018c3c9416d805a001417582e105ce1a340b685bd0b72176413b86550112156403180650586293c9ea892e8cab0014346802d0ca905b6002868d005a05b43c7479387c230aa3c7c655011105b6002868d005a05b432ac0f509972f146638bc882db00142c9802d0ab202042f5402d82da00b443a435587c23582016c079005a35b4044402d81e2001419384cb116200b417582e104ea238c0b68357005a4b1c0b693fb0f260dc41ed8c2c82db1f0c1aa8005005a217432a88ab1972132c69a8c0d02d919561aa87c310ba132c002817302f233a40298655048a34d40688031074e01fc3c7878d226a19b419a91cd24d210742c688168cab1f0c1aa8ce900a6195442e8005005a32e4017807f0f1a19b42378d710bea1a342db80f1125b0bac17091c48f8721740788327099622c43e18053009e309a3e1c2e1064e132c45882eb04ea19540bc8177125a009c0de857510ba00b400285bb25021f0a496c85d005a001419384cb11621954175817305c205e4026807300de09d447193d50f86091406883a7129e00c403f878f0f1a44d43368335239a24b420e85550e3607cc684494f82ba322a496c031239a15542c681f31a01238e2dd927c8f871f0c4718d3b175200c485247c382e605e46698d4f005e1f0c03f82310f1e034489a92c491c705cc0bc867d11c608c406883a7125a11bc3e9921d00fe0f6c0188c2c925b32b4672802f25464b0a471c7cb195a1f0c672485d80f202246b6865506aa02248e4804d00360074002802d0b2601e4600802b00fe1e3433680f700da33a42378d710bea1a342db885c8f270574649435586aa1e4c92c485d8cca18e442e857a8f270d540188adb1a750d561aa8793067a03c447d89f507c23642455c20f199d0d563c98005005a164c2fa868d06aa18e4063863a86ab00b42db80050d1a17d43c980550996164c03c82eb02e60b840bc88ab119201fc3c791350cd203c413a892d01a231ac1d388e325860d52471c0050b2617d42db88c9067a238a496c0050f2608c4122802d00f224b41aacc2507ae0d52496c055067a00143e188e39aea34ea464c01d23cd22ae2db868d0bea15dc2bc88e290bb17d416c84d71d961d3c097479381120014016879310ba01ac03685b70bea1a3402a807f0f1a472c33686690cca094c8188c8510be34143a78d0890bb16dc2fa868d05d60b848e292b70b6e1a342fa8dcb01111e4e32a879309d2137c26b84e510ba310c1eb8d9090bb0f541f08c348f27015403f878d0cda0224036879307aa2e8a3c9c05500fe1e34044806d0cda3ef467e4655800a00b42c986551a4a16dc3c98d208cab19549df47938f26345432a8d1101e222aa3c9c02d10ba34340188d15000a1954688879300aa164c27482eb05b2135c0448bf9078a))))) (q (q (q (ReplayFast.packedGroup 6 0x142c8c0409981324b9a5ccc4a517311d0628887410c3e374a6b0c51305fa35825c3c6a7170e1b3a6b4c319028e35a2977c41909d54bb63658d24932f265c4cc8026a29b4b948a682a4a5d333a41e44da58a560c3487490e31b494b96152859d0551430e18890c298eb0a2c63a47dd84421f7290ec52509264872971c4fd0c161cc2970c2a70b3626c296fc8a10e994b7667482f0a5b314443158742a5af22843de8afea5ab166c89152d3828e4822962c53303513f061458fc0a58704548dd52a38a66051c0d4529d8b8a1bd294bc6ef25691f7632587dca5031e1c45051f58f6647d293ec4e309aa110a93dc53522012e8e2928ba2a4c713ec93152798a4e4bf2931c1150309374e38f894f1e2a14d42df8dd2a4bb045487f52598ada15cc332512985f6076c8945255802a0094093524f8b86199a925c2fb0d9218cc39e52458b7a179a6dcc6d9026236e2921c4f90e5143ce17c90f2a4731ad4153521d880a2e8a6dac30d0a5636d49b8520b86ba38ea869c30d21a5482614582b899e30be467851838142460a6b8c2f90a0235c28fac8950e6147c6032814aa3cf17642bd51dfa1d6215a8e4c2e5048d471625c90c698b7143c62d51c38b721bd28ddc2f921e61ecc9a651ad883613aa8d2c30b2649467e14c82f0a31b224c3c38bb8a3071e1c471516f9f02057472d51659f56453e0328150a25300fc12350d3844609d488f80d30c8a434c60a50fd80ce4a2a87cc21d042e019c8f850e5807a4b62869d0e526e1430e0a193389a030c5c68050318a4630b27e4c31521e930f63148c3c9f83051c15e4c9d8a1e32727d6c4fd076e1cba678d0f310ae04346784f4b821a3d2a40ec535063220727d5c28d02020a927cfc6ef0eb93d2e0508180925b18b44964ecb8db219143a64c4985f631241524eb7839e092a758c663232d340633186611a01383e317824a9bbf166c1564dd78db24d5a6e9d101025d21f639982a8903b21f440e8ca09b9b18ac3a04dcb8c8a1b646504dc58a4e4bfa6dfc33f093240326dcc7491b6b43940cd4da58e923d2c0cd4d99838634126c5c65f1e29361e101911e9aeb4dc48b78c149ae31cbc88a88e29adb1c9411382f099eb033c67a4d5382ee0a3487a40eb8a020be46a9818481d303ac0744d698dde0af26b2c4750971358608e80ca9aa7445442b47d78fae1eba0c7c18f019e4e1a6a7c071040d351636782a89a7f045c08e80269a5b0b9413b4d298a160f0a692c2fd23e934862fa82489a3b0bec1728299048d21f68f7887d00da219268cc55f252d207640e887d00e206a268ac0a111c5344617282d705d63382686c2e505ae0a9a074c0e9004d342614786b293630a9c15489198092079a48bc917123215ea4d7c9af136215ea682c28d004d340617d90f522160a3c2bd4cfd8a16318c22047dd9f460c243ee4cf58a26064a678c6b50559324e3768c9299db0bf40b9828b19c933a61cf83a1045d339618b87210dda1b9c670d10b1d6e0bc266dc0472289335e14782f08b3f1b342cf4cd38ac6157c37c4ccb98920ab2663c8710f893316178910b044e15ea65ec07110f932e60ee824a996f007c0a84cb38d5a15ea658c399071e01a48a84cad813208ba653c94f180a3c52650c53506321d7264ec12103253266331857a99271b9c2bd4c8f9f1a092a645c4130881322611392be990b215c08686b5088d31e633092be98eb0c441784c71839e24b41524c6b844e1802631c4e10785316e17d8121019e064a62bc60b26dd31560eb821c989b079c021839898930b941274c418d76216261ec2fb03ba30e611182488cb3196432e857a82771c6409d4bcd8a1e2f323e1c35d0f852fa62d48be8875313141d44c3589de4d8a1fcc5a707f130c61078fc887b30dbc1ec4c2d86164d0a51dc5191475195632a8c7098570fbc9d24c278a4a4eea612c52b260d308617d931a983f00e40e3425d806a097238ec05924a917ce38e85f2904b0c944124779864a1de2207c325081d211e38e8846983b0bd45e847498a561d22471c2f911c5306e01e92c2982316fc6e94c0d80c240c2605c03b2539302617b936082fb11d40be4c01864e482242fc05f10bd2ff638390c290bb166c42e48b1864e22c25fcc51527112fd61098dcc97e301d487c4be1861a43a48718be097df4d248cd90dc97c314ac3a4819b0db204c42424bdd862e198c0fd911e97b313c41fe854097a313fc9dc4bcd999e166c0f48bc1823e064a3a4c30d0e912ef617c85010f5643ac0c2931710ad2ee627c811505f206125dac1f723f92ece29783130eb12ec62828552975b0bec0b980c321ee13540c94ba98a3213d429f4ba5981630242754ba3a34a066a5c1c2df05a6092257fc525026e066a56dc53f15ab466c3a44a3b891e43f2506c30f1d61253e29a83190eb124be1ce84f7099924b617282d5039e0922488c27704f6024c98948e785f6073c96b931a91c714040c348ab8c6e1d0243ac3170cbe1d5a434c455104d219618c8cbc90bb011c12281ea902f166447a47c38b4e00c42c184a5093a490c939471b8a5245b40cc45818b7217aa2acc0652305132e0bb817915a90f362fa85c10cc90ce62cc927a82db0ce40f9412d80d603b2016c00505d60b8401684cb0b022eb45e483cd02da2f142dd812d04ea0f6c93e8bd8825b04b401684cb179a2f241e68559000a) (q (ReplayFast.packedGroup 6 0x73c66554b98a0214ec8978856a96f21343d590eb11c62a8c05093e2a4574edc31c872524554d9e879926d03350eb624f86bf09fa1c5c202851926ce212c426882d21d610b43968729058e0eb441454b58d1221ec42854b38952150aa58c62b0ebe1ceaa57c5bb06994afe30f92bea95b18c43638742a9570c3499254a781b64c2224ac519092a14fa9b9c6df08c94cc61858ada8f8701543e14c79845631e26e2c30b1b894c7e175802d0c060b641264911a68a2442811c05718cd20ae291882a9d870bec98f477582623b0a035c06b0ee9352e2798d4a9fe701cc9b9429582ee0a527e9c51d266214fa76bd4a701a1394e717836f1ca53b467e98ed11dfa095c76b4fd39fe6408c7e954a985ee1cb2a53c01f024d529627984f51189528e17a818693a714fc425884d21c61eac3a3818313a5528616982bca93f4d744eb547b85ea51eaa4ec017001a0342a4dcc1d157d526645e86bf1189525e7ff8e2506be402aa4ac7ab1771524e88a935ca92301c48ff548f8f56238c05082fb049a0b945de50e1977a238c17290e0a91b51242f5435380e60d4aa45c5c90af55226186813a845b08b4300548789c2134c224548585ea0612a41c2ff0e852b5656a8540a6634cc4425548185ba0b4c153547f851e3ee2082c105024d51f628a8742a8f70be45674ebf9d7e086aa3cc011051a046c98d4c9d85fa327294dc41525355136147944ca8ef0ddc8224c7582ea31d2a3ac62d2775082612b8208a8e751cc829835f20e551ce1b58377207151c627884ef16b151be2cd8640a8db04c4243542985fa34fc6cc9428a8d7180c0165469861a4f6aa19d43320313a6e11b82351d3548b62cc922d0c81519e2ca8597054d08262d78208a8cb13cc2778b6a93ef13d427884ef13ed518e27884ef1325518617f93a10e852b6e28e8adaa8bf14441e1545d851a0ba414791aca8b70bf46cc82a9054e06f469f54598a260f0aa24c1bd2891515e5058c1d137951560608026a8a70a2c18982b8a5370a3494d4a638b36298a9e8c55f27a14e4e28f93930331514636682a6a89f008c2bd49f989e613d427889f8a89b1b147dc544b88860a8c220510d8d8a26c221dc43b2219331617d8cc4a83b105c372848493fb13cc27a84ef13f95066a0e9418a89306fc10a54478f563072a22c30915e1510e189875ca5b70bec96d54418f6a066aa1fc51f2726066aa1ecc930eb94ab6390828b255950ee2d185d4a873125424f8b64a86f1afc8e754358d7e4242a19ce8107723ffa036c06b00da4822a18c4f309e228caa17c4f309e22d82885c2fd02e634168858d0505e13fce12c82551fe5408e12f90229f2f15ac2af86ce9d073a0c11d8f96a85b15043da819ca8570c249ed4b9189e613c42778b90a853064c01384d10215509e71381631e3d509615486a71a8b4b946a254239eba389c0ab8f1ea843146422e541f95560bdc57d4cb7802e32daa0eca7f05ee28faa0dc5770ada1be2a0cca77259629fa6bad0e321d2088c1878d748e830c643a0423d815a183c11e41e586122bfa0f1c1e503c60f1a9ffc50d23561cfa482c2f90f5643ac471890501424ffa888d1110e5d505e2c99122a82b167436854138a1e110aa08c67f203d503e0ac8f409967440465984ea8e8305d4390910b0e8133d6357829697830c0467a40c98a1e0c040648bc0a81b14cc9114265861e09927eac25f1fa9502e0248246a3a317148e852d7861a4b5c9924db9861e07dc186852b176a36e415d48ab860622aa9fec1d127f9502618182f0a3cf177c8f35407848e17d4a02c59b0c71500e04d83a4a80318843198c929ba70c643908175221644dc3108dd2a7ff180c12553fd819a091a358c6b108320a5a75dcebb0e794fee0fb830f21a54fe60fb830f223d4fde7288f4102ae3df214ac723052a0bc29f8c1bd037e085a9f7c1d1019a092a9f6c32127d94a8e2f1869c9f3f0c4c7cf4bd18b7615ea3ebc311254508f611e87d717a12e260fb8b88a62707dc506827905ca4c4a9f6c061096e30329bdc30f03ee4fb43de88a10e924dc436c864526f54fb6186852b182a066c069813104db09b45064d2d833204c49c08bb50e9e34b2136c2e5176902661368098a7d3080413a42b1856209d26d2c29105e1099687490e31b4a0b946ba426184ca0b2c13053e58b2e092a9f1c603078d444e17c85010f5643ac8894d75861a35d29f0c04102494f7e2af86d0a227238c889872ea7bb165436853d981420f1a8fac50105f247d44714ebb849a09240238ebaa7af0cac22053d5808e011415253d38ebe362a64cc66119314f362f1821ca797050c43253c7801a049a9e2c2ff25c21d0a9e1d1b726354f0617f801527420aa402482a6a77f010410a514d831645329dec52b061a066a9ddc2ff0d9614343a14c15861a30529dcc12322a54e9628593958796138422453898f6620ea60dc35718350e5e1a38396817308a405c8cbaa70f165c2ca82aaa6df15c42b486f8a6c712bc2089152a6c3166431d535783c20aaa9a6d3770eae14c42e386f8a6271d3c9895345838206fc13b534384024d540358278a6730bf464e812122994c6e15292e503cd4c5e2cd863aa4d71c94935531384d60aea983c411095e4bfe2858440a5fb164c2f385690c754bde0a1813d004d4bc6038827499af1c8c66b52e784f609d42e1928aa303) (ReplayFast.packedGroup 6 0x2f8c0af8daa99ff0ba417182b912a107d60fa8bcf1ace0d7c6a141f583ea2f0c1b48d3883eb0d6c1ba8bc683df1c8c39091c280bb08340f7835703ea33fc02e8ff9257512de25b8d4306de361295dd2bb05d20b8c15c84dd0e42138ca79c4830ded4aee16082e905c60ae495d835d191a1c8c38f87210e1a1bd46ab855f0d9e056421f8c60a5770ba417182b90e461c7c3908c9102b2319438686f51aee157c906c43f0d9d01760fa81ef00ba1c1c6bd835d1ab512de1b983791a79017667f81f503de0834034832700861c9417684e705c61c840de80f501e609d404f802701f20174a8392ba80bb0c7c1b78c9519de301c61b805d241a06dc01b8091096d4aee69e8c2f07b635427dac7071bc533fe0f7835719fe3ed42398e5e9f6b07bc1ab8cff041607d4a7a8cff03de0d5c10581f504260de484e4cff83ea07bc614cc2906c60dbc69c4c299ac60d7469e4c238e0e366a0fac21303ea35ac6c480f307ae30fa573c7250e42541a0fac213041a1c9417682e30e4203cc13a95071b1230fc1ed8dba83df084c0fa8ae703de35aa573c1f5042653cc336820d05433ef467b41ef83ea084ca79866d041a33dc68f82a1187e095402c81ee8543084c10681f51a3e53cc3368cf72a1236ec2d781f184ae07c20fad4f30cda083417182e929fe0a84431913503ea0ae461485a9242e2b9c7da872309ba1c842718c23192e018c67f8ca92576324424180610dfa11bc2df8ca2a5771c9427382ef09ba13540de832723a2166c2ce8c8d193e3294a7e8c9499ff325c26e84e30db2492424281f11922095c9528ca295cf485c2d4920d18463ef40f88c9104ae0e247828ca283eb0834a7994ff0542218c89a81f50b4216a495d8c1083eb53cc3368ae703ea30a610694f329fe543461494f7038b1c9417682e30e4216fc0e2866e985333fc61454f7841a53daa86c20d29e653fc1508863226a5434a7b52bb85d20b8c106950d05760c9c02187250e46135427181bd0af6339c2ce81d71a06302c62c8559020211cc95d550d864e1c9427382ef09ba13540de82c123a233cc2cd859d19ce33bc67d94fd1a052b9e573950d0116082aa86c20d29e653fc336950f01e65432a87c20d19d6016c614c0f318512b9e10694f329fe19b457380f32a1a33ac02d8c28aa1b485c0308c32aa1733bc0308d62aa13022c7824ae780020c9c17482e3041a0aeca7994ff0542218c89a866d0e4a0bb439181bd2a1207c457382770b8215ec673859b19de4acc67d4ae781162b9aa84c20d29e653fc392872104a61c1c68382571bb2541e2e0866ea9ff19b467187071a5e1c4468d82c11f7a344aa79c2130e3e1fc4a798d1f0e1a34ac2ce87071a5e1c4468d8d0f227a160c20e9273087e00ec62e54f390c21fc4106821305c60ba41508cf729e635ac03094ff0db21f9c93482bb19361f4c3ff8873089a053c0d09503987e0f5c6c454ff8426083443082a119ee1fc4a798d6b0b6a01846e094ff03e61f4c3ff8873089a54142df9502aa0b36ec1ea8d88aa071c8c39086f2aa03157c37954ff842637041068cf70e4a1c8412982571b7616fc33754fd8b0e10941d98332a9e7084c39284e705de137426a81bd064e3524a798dc123a20b042be859b0b3a36846db8dbd084a0ccc1d98d88a9e7084c10683270e4a1c8c17182e9037a1b6415d94f30af616743818dbca9f7094c33754f399ee0bb417185c104ee36ec12b8ae7068e0e245748da108a6059c64d855918e50a861509305864e1c94273872305de137426a81bd260a47442bd85c129e653e63838d5aa9e733043838dd8a60b166c2ce86670b521c34681466788fa0fe63868dc885431c9439094f31822199c12983f919ce53dc8f685bf05410fe61fc8d3923da1a146b143f98e461c8460687d30ffe21cc22683f90e0e4c146ad43f98e42160c8f683f90e0e19c444b8d9a8ccf199c608c5a70b5233aa333c7250e4211f4a7c85bf0cce19c48f68d4d1822357aa7cc7071ab635ec2c183f91b3553de3838d06a9eb1c1c6d554f3a9e635cc6608d38a9e753cc6a8858307f2364aa79ccc107aa34f267fc66d242e33fc1f08ceaa9e335ac6a4835f17a52fae1d9858917d61002a77c5b50e3a1f7c3c954ed846e471aa75c05904aa05b273cc2371cf153a61fe860b1a9508662db85c30431539e2859233089105b62d4816ca5bf14ac1858fa30ca61ef496f42b185ca0ac2a72c6490275538e31786988fbb036c3ee54e185ee18346a54d018e423402a6fc51f09e650b2a1ec30f287900e601c858f238d537617d90f51ada19a2a6dc065011d536607a8e9ca9af059c7a0479d806a08d400394d70f3a15543e391d6a9af1c7400387cfa2861f3aa69d4d729b2534c83c54d986d20dec83854d79cb639441b08e449e8f3d1c72d81671c013d1e0b481631e8d5336a66907120860db483c54d582c2382aa69c35f20b55336a66905b06b24252a66c33d06c25332a68c0c5078d533e0b08f7ca3cb014c03f48738b6a47923e8c3b9006e21cc3e854cda0a20d6c83854cb8a061102a64ce2106b6388aa63c51f0a82466c3a454c589c2134c22054c38a5a4c62a60c503088252fe26c8552a97b03d41e34ad58a3a2b52103c067040d4f1e00c93c6a1af182c86b4a4b8c1e292aa5dc5052476154a3fdc4ef0a321fec87f50ed8a0612b48764ccb85f6))) (q (ReplayFast.packedGroup 6 0x17602e817d1a9201741bf87230e42350c3838aeb1ab505565e1805d864e1c9417684e70e460bbc26e82e309aa1c8417481bd063e05542c1837700ba18548e8857b0b4217042d2804d00e601bc034834b058609fc5d78bbb17c62f6c12f81b715d22bb40f9864d0dc6484a2d2c15506ee0d5c1b78bcb0abb01448d4405d82aa0dcc1bb83570b3a166c2af8583063e0b8c1748fbb23b20134039807500d22eec5e78bd717be2ebc2d4891f17b617c412f855d17c60ae402e455d836e1a848ca855c82ab01440be815517a60d5c2aac069235105f60de859717a105561b88d8880bb1c8c39085c5168501460aa805106ae4894028817d02aa083c02e8bc70fce35aa028c17d0aaa01446b1455582aa083c02881bd0c2a16746c4844b8e1a365a028c17d02aa06f4028859d0c2a34e40de815500a2167430a817d0aaa35bc1078d6b1a261a14652805d0e4a1c7c1c9844b074e0ed432082451805112e2c18031239a1fd441084010a7205a40b18d67089631922aac155041e05f40de80510b3a18546b58d130d0a017439284e70e46135430183c3072634e41d98987170a478434b4051994a0554107805d037a15542d28b230c2a15f459680510cfe175443191350dba057464640519a92326c01883b300a24f3a596c0750b9243542e4807525112c8e2d286030aaa32940be8155041e35ac689866710c644d469c86dd80624aca2d2c5a50aaa329436e859b03b2075c6a68d231b92199c431913512a6302c0ae841d18ee47dc64f46dd8b4a05f40aa81bd0c2a1c346bb46158e4a1c8c193948a8b4b05f40aa820f0e4a1c8c0de8d6b1b6e0c9c2e486148aab32940be8155041e01743928723037a16842aa85a51ad636dc19386158b3615ea2d2c155041e05f465285a100ba06f42aa85a50e4a1c8c2d183f90b3615ec19383931ae6262c3478d808b4b05f439284e705de137426a81bd0c2a1a142d28d131a5e348c193859b23a118560be8155041e1c8c68f8d6b1b6e19f4193859b11ea36ea2aac5550d0619fc68f455589ce135430183c30b421c9439186150766155462a857b064e0e4c4c346159a9234e42d28d5b02ba323423f86fc8aab139c26a8603078616842aa855b00620ecc8e687f510e2185459185a50dba35dc6ee8d070e2211c46d446dd8d7e1b72591cd6b00ea05a40ae8da121aa326a36ec4d50e42138c5968b2916461b7422084af1a0e1c346e04ca582fa0554107805d0e4a1c8c0de8bd3178e0c9c2e487c3994a15ea0bec05d02fa1f0c5e550a596ea194c57a4ca58b3a1c345ef47c382aa01740be83d517b6170c392872107ae19bc1388bae82fb0554107817d2a0a1c9439085c30cde09c4a81417d8e1a055485287c302fa36a40ae8ca50e0e37748bac4751a0d05f60aa917505461f0c0b1815d18de314c0be870718f945d6391871f282942963868d5702d2058c0ae8d4318c2323421f91748dfb1c8c39085c7056e1bf2683c7230e42171c3794ca98e461c8494e4ca397960de45e74aeb8b8a11c437949579aae1c2c6a149538b060ddc94249518baa489c8f249338e4a0bb4171872104ea30fc33783d70b8235aa48fc72505da0b8c39085c11e0a09d4337415580ba086c02e82e305d205542ec85b90bb60aec59981bd0b2e2f44a7a4739a57636120aac1bd0b2e2f4448f815500ba1c94391857b0e7234e40188933126f0dc46b149338e461c8449986f308ea53da499cceb00a635ec852925e8e730b8c174873906be2bac15d893305d20b8c15d8721126e254c2f1895092a70ba417182bb09ba1c84271895309024aec685493792ae1b7c439493385da0b8c3908d2f1a0e25442f18ca904ee376412b89370c8e24ca575c73906be1c8c39086f3089a11d4a7e8873a36621ca39cc7230e42339c2da8aeb1ab61bcc226847503ea3ef439c93e695d7339c2da82e305d21b6492f82bb0fa61ffc390895700aa1b7c1a283651a79247e651815500ba06f45e9859715d6247c5e14aeb97762efc17682e30e420ba42ec85b90b6e0aec13b8bdb04ae2bac3238aec923f2f445e38bbb0e4a1c8c390857b123e2f8c5a381f5251f11d43794b478b6a01843918721251e1bca48fcbbf17761c94171872105d21b6415d950712a2247c2f18b46aa0f2f1c1ac8bca97a31c94391832717a153fe39284e705de137426a8d5b1a720c9c8e854fd82d233caa7bc1691acd2c162dd821a96072c143238b0299531c8492c491f85da0b8c322825704ee247a651c05d1b9d32461dc91cc990f057464f4b478cca2f6a5a2c15d19352d0e23886fc8fcf0ddc69c415585d20b8c15c805d09ba138c10d81ef192217642ed85b70b76122c3f38be31a0e32a46bd81551b564aec6f147e785da0b8c13b82e9057253f4a7a87e71686321a3f3c7210fce2d1c5a294f70c92328aa7ec2ed05c609dc3908d1319d635cc12b94f795d21b7c57654f583ea4aec6c08cff9abe0d7c5f34c91837a0ba417182b900ba086c2cb81ef0e4a1c8c2bd821b19221374271832709160ba417182b929ea33fca7b8be31af60d7c6ad54f78e42254aa7ac2e905c60ae42f192bb09ba138c193848b0e42378c4a9c9570dbe254a95dc71f0e4215443b34c9185d20b8c15c84dd09c60c9c2458c9119d633cc683844f12a5324619381f509ba138c24592bb1952325c9248c90a5771c844ab89530dbe) (q (ReplayFast.packedGroup 6 0x19b46dd91e10541199e1e983350b4a014433383b30cfe2a5a333c5a7066a0ccc02e87230e3e345c340866687a70cd42c4833300760174391871f0ce21aec2d385d5243e218c20e842b226a4acc1e946bb8ce20cd42c48603066600ec2d2833d00ba014439282ed0e460b6c6c483b3150623dc8e683930fea010c43881e7046248f46dd91e1049a03bc49943358666169402e87250e461c7c19a8d8f0b3618e43388a6b1b12169c333d21f083a10ac1e9c6cf1b2d0cd619a87e70666043419a927d067a017402883d30b9a0e3c5428427085636a21e9c333021a0cd493e85a5067a0174028871515d610ac54288f907220e3c3d88b22866b0ccc2d2805d00a20cd41e986670e2a2bac2c6842b150a23e43d88db716461aea3d8c0510e4a1c8c38f81bd199e166c607857b0bae18e238ac10d00a20b6c26a80a1076a064c54881151399199e2d2833507a60ccc02885a70cce0ed41ec8a910d0a10ac695466786660cd41e9810d00a20b6c1748aeb08560aa453043d38e461c7c2ce86ce866b0ccc08685a500ba014426a84e30892167419a83d3095e12b454183ef15110f4e02e80510e420f4c3338715150e12cc1f78aa08e2b1c8436f8a8f09660fbc552466795361b7c54943d380a20f4c3338dc1256e0f546ec46678e461c8492b86f30b7e0f546dd43d38e4236dc92b825a866b1074392871f0b4e487c33886850c72348a199c5a500ba014426a872109c6297c97c83d3083a11043338333006e0ed454188f715360cd425784b30fe244d45498a950cda218c36f87b114ae1c542d383f707b1295e39287230e3e06f42cb857b0b72175c31c825a8f63017457687b10e2b370468382a08667199c0288a5f25f2138c26a83d3088210742d2805d0e461c7c3908a5714d21c5430183b315062a6c19984af096644d454988630dbe2bb46e18dc10ece10a434b4aed8b4e19fc8f6471580a24be45758a570e2a1c346db471580a2333c38a4aeb80a237246678c1894d3160c2c68dbc94af107402892f90f62295c57586bb199e16346e44a578b2e017402882e305d20e347e78581057a29a235dc05d00a22bac66786bb17ad1ec62cb805d00a21c94391871f0e4206f41d98a8311ee2a6c25784b30af62a4c2dc85d70dbe1d9c6f1466780a2297c97c83d3083a169402e8d970b1a345c3338bcb0d77015401892b087a7014452f92f90b4a0cf402e871f07a6365c57686bb180e295c1c987b094af014497c8d970e3e295c6c783b90e71295e2cb87250e3e29ac31c473995321afc54846bb80a24be46cb858d0b4a0cf402e872505da1c8c171871f037a333c6c78d170d76165c47783910e72240c2bd85bd0b6e33bc13b8d9304ae295a39cc48d0e4a1c8c6cf87390bae15ec35f88f891df1c7c3d8ca850d7e2a3235dc33d06421c7c6c483930b4e1a0454288ef151a2a0c2ea86bb0c0e1ec2576c3d314be345c2d2866795da014497c804900ba0bb416d86671b12451407a824c8ccf363c6cb858d0b4e199c4319135165a03d46034b2d806e3242576c7250e3e166c31c8aed1b261a3c6cf4aed87c203cc61b4a6b8d26367a1e9ca5f0b4a0f4c1d983b515da29aa591c59700ba01443928723037a3724591857b0b6e0f546e34b2391e223e41c684251b452bb60248051228a165c3928723037a2bac66783d51b8e16dc2bd80250186049a575c5970e4a1c7c60986390d1a0f5460b4a6b876a0ecc02892f915d629ac0288ccf17ae05749268c9e95d7014497c80f514d7306438ac70d181d0f4e2d2805115221694028871f15321afc52f80510b4a1c7c54c84f900ba4be43928715174e29ac6de85a707a63724667859b0c72306433883d887a7160c2d3867f0baa218c430913523964acc00083d3079e0d14574c4051d7a43fa535c05111ee1c9439182e305d206f42cb857b0b7a16e415d8a6a94bf297c6348aed0b4a017402884d509c61074224927d0b3a2bac5748c7295db01441d983b518ee333c5f64aeb8e422a0c54d84af1526495c36f8c7c95d31c9438f85a715d22fb41ec86710cfe18e463b4ae98b0601740288ccf18ee31741d9929908f9297e2d28c6914be1c8c38f86cf18d20cf402e80510e4a1c8c16d82e9037a0aa452e81e9002a010c2bd839307aa16dc63d4a5f80a20b6c174859b25ca31dc1d98a5e91ff193432388ff18822a723f3c59d0fcd29be36c833d09ba0b8c17484e31936122c15e845b14dd24de3838d48923f0aec53447019b92368c380825a8fcf0144391871f25f249f436746e38c96194c5c5455584ae294a02ec55500ba1b8c1b2835f1a791b8e5e58359178501762aa805d178e24dc69c45a580a2169466784e709aa0f0a2d2c4e709aa0f122aed1d517960dac6b145558aba018c02e801d0e4a1c8c0de8c290aaa358c6198d6b0b2e15ec2db83db1ae515562ae805d185201940338063003a01443928723037a16945fa8597046215ec3f386710abe30a426e835709c615541ac8d49191a16042db848b0dc51f9e17182ed04ea1c8433587e7186e20861ea8c448fcf1c8433583e107ae364a371c7e70dc6312a3f3c3e11bb21b8e22d87748d4335ac2d2cd4906b236222aec3570ab915566c48d1719de542c2db87cb1b250d2e0db93ec82ab05541a58d6706b236121a5c36d06b6358a0aacd391a7a0d846a1405d86ae01740aa80510aa9) (ReplayFast.packedGroup 6 0x169402882ed05c606f43028d4d0e0a166c32286151a1e09dc0b68ce68c0b0bbc0be83270002169402e8723037a00c439c8db70b360a8419a934f0c2a347c2d085c119ee36ec12b86048e730004018807905de05f41e987390732169402e858323821fc489a866d10c61e7c15087b10ce250ea3cfc0010f3e33ec2d48ab48f3f0bbc00081bd0c2a16746e486ff04b645d464347398b4a01740288a8285df000403c83d30b4a03f402e80511a720bbc1c987391ade333c60183b515051ce607e8d3905de0f4c00080790726169402e805107662a0a177c00101fa34e401883d30b4a017402881bd0b2e1ce46b78589076647343fa887105de08c43e18d730f3e19c444047c38cea48f2177c0fd1a720f4c39c8d6f07660004018805d0b1247343f8866d0b2e01443928723037a451400a857b0b7216f46bd925f19d500061e985a501fa0bb416d81bd0002165c0be8d39178e2fd417787391ade09341d9879f1ae603bc1ec479f8e4a1c8c2db857b13361a446c0473981fa05f42d282a10d263602177c0fd000205f468983d30b4a19c434182a11add000607e800105de2f1a1ecc3db18650bbe07e805100ba0f4c69c8d6b07b235bc68982ef01ea300a177c67f0b061f443cf82ef1ae610f461943d981fa34e41e985a500ba014466782a1066a300c6898671046200dc1da91eb0fea44d48a18863000e30cc177843d198235ca177cc1107b100061e985a500a2000439c82ef17ae2f0c66782a10f622eac33885a307b11ec619383d30b4a01443928723037a333c2cd82a10af619c42d085c107b2305a382c3270e4a1c8c0de8d4d1aa2166c2e0857a85df1ec419385a50e4606f43f382ef0e161c146e48ddd05420cd42e2934e85df0c9c39284e705de137426a81bd1b4636a42cd86ff23a236aa3d8c06900860144451473980020c9c1e985a500a21c94176872305c606f46db8d49199e166c60786150af6347c1da8cf70b8236ec13b816d84ae2952000c05d0e721f0c0008d4901e630fc07a8d1f0f3e303a000c069008601440008d51114606f43918725064e17042bd859d12ad0006021805111de06f400086150b3a0174028816d1a56375421e8c470f3e03d460c416d837a000430a859d09c6135422083d3076619fc30185a502da1a5c3d88da682db017402884e709ba1354271843d02da109468d8c3b0f3e03d45d2416d80a22a42000c3d3076619fc30183270b4a017402887250e4606f442f85c10af616740008d0302da1c2c679416d9a0601a426a84e30712023c62c844924a100062d485c10cfe15fc39287210baa218c89a92b3000253ec0b648ef80d2228e1c4808c8f871ce419387250e4606f45e98bdb0b821f0a39cc3d30e722f0c1d986750c8a180c2d2805110bf1a5c54b473987a619d432286030b4a0174028873910be1a5c45183b3152d228e2bf86750c8a0bb417188a301de09ec617891329d6339a451c60305da0b6c1268bff076e08e456b48618cea0edc11c923c90bf01741e985a510c2167433a86450c0613542718d0f0d2e34ac1d98b850712217c68d486180860f4c33a86450c06169402882e30e4206f430a81e71a1e1a5c88f83b3172e194c583473987a619d43018d490766347c6a486450b4a017426a84e30d2e2e141c48da10e7216746de885f88821ec62128b8e8e7301742d28b850c8a014417181bd0c2a313467b911f04ae2c1a38ac2e305d216e42de891e8d77014c0b64667a3b64792302c05324b5112e38394fe87a703f46b1817d1b12112c07e8d6302fa3624193872509ce0bbc26e84d5037a16748e88c22866b1c9438f946e86671c9417682e30e42199433585c304e90a86392871f280903f619a8051054203f463092f906650cd615085a50e4a1c7c2cb83d31a9a0cd431c43339aae1c346a440fd85421694392871f01fa35342cd863906661a3c6af4333866634f207ec2a11a7a169402e80510e4a1c8c38f860307a635242d3857f0cfe1754430860511e22a345418a8b0c26290434b866723c203f4673466780ba01440ee8a5c8c0b0a841e9805d067a0e3c302855f0cce356c35d8b4719cd1aee8ba81591919199e15083d3126d18161e982a11a9253e41508d3d0e4a1c8c0de86050af616fc1994605867a0f4c1c782a11a9215fc2d3805d1a7a19fc2ea88610c06169419080510e461c7c48188a311ee240430387730d3a1a5c21484af0d6e1b3c6ab43d38542169402887250e461c7c0de8597066a0f4c6ad85b90af6240c47b860b12010f4e028805d0542165c19a8d3d0e42343c3418aa9248a1b7c4398ce6866b34f46af869106670f546a842a18b4a0c8402e80510e4a1c8c38f8721037a0ccc01d83350b120a842cb83d307662a0c54c88f711e62a6c8e6857b0fe216842db85b90bae2a5c33a86051bb21b6c3b943d38542165c19a8589066600ec08685a500ba01440de83d30cce107493e92730fe2472c0b18bcb00860e3490d8581192a217c6cd46678e461c7c36743d3821a1c9439184d50e3e138c2248d9711de10ac39c8a9f11f2182c2bd85d715390a8619a8333007604342d2805d00a2135438f84e30542167422483d30b4e199c6cb842b153e2a44305921e8ccf4acc8928aec87a736246de83b308562a42150c3350b120ccc01d85a500ba0144392872307a6199c6c483b311ee473454b87f10cea)))) (q (q (ReplayFast.packedGroup 6 0x7400a808d0856229c41248fd91f238ac1b08e2c91f30db41ad8e3a904b0d5c2b68565064e23e47168e3b06ba209247cc3570ada159419388f906b20dbc2f58e3e91f30d5c2b68565064e38ac1b185eb1c61229e21583570ada159419388fd114e213430a854306e20d941be85eb207518561ba8614914f1eac87588a711c62a8c0508603078e23da478c48d0a7d229e21583570ada15941938871085240dc1b588258bd64e3a3f8c2fb039e440c17282a48f3f1e7c87947ed85160bec9a347c3a9263072385d0eb1546180ca4746e1909a150a1c1c42b094e150c42687ab11c643ac55182390c06215c879810f0a022144404867102de0e0c30b8941122a3adc47b46178a36129c2a1884b0e2e0e7442d88290d4620943f0828887070cfc0b18382899314043f68aa2885710ac01d8039133e045401d8039085646ec4cf40398c2e00e4213c5510a8e15346ce8d9f220100e630b86e1007236146c184c9212900e6215895f064e0e440458039084e23e2370c42b02f6009400a81270c2e1b842a794d68dc3153c84a4567a31a2a8a264c549220110ae4af842b09661c2a215c03b12e90fe61458bbc8077185ca5983f9296e00ea1fcc03907f22134214c7ab21d6238c1dc8aa287f3185ca59403b8c2e52cc453803912be0c74425884d10661eac875842b21e6238c42b8aa31326043401d80a107f21ad42c686030f861fc424684af0d6e26544a0810f0a321b84481891481ff525442640398c2e23c421489010c2e23c421480a100720c9c81b895f05f2140418e851b0a8221343d590eb21e6215c55192cb021a00cc35a85870d6e180c1e388a7132625043e184af132a043c1a0834301fe2454051860926a103fe1e389028073185c47884292966185c47884290992029405680a905f2212c42690eb10ae2a8c96586b70762181c48390eb1546215c2c387ab21e6185c478842912be14040b7871712260c9c81b8d3b1a7a15cc2b68565063a15dc28d882901fe00e400485671fb206dc03085b526a100e607f81b500721f043b883431049244e19393c8920f43ac55186031236523c4a24903999623da480c8e30f562134a5944c985f21404a748c570c1613243f648ff8d7e52e2478d0511a7a34ec47744298852257c1938391011623f2214c95f11e2185c45189a70e4e0c9c2bb9051206e23fc4818edd07c2412c214904f0dbe24044d949039a7634f4012832909721e940bf8f631e4a055c0798e2c920323fc69d8d3d06521b644aa83130eba12e421d904d0dfe411c348876e91ff0c9c81b89a7004a007447f904f0dbe116c4d98f630a6a053247fc56d0aee1d4437948a38aa2414230bc95f258625ac30b88a3096625d2478c4b1095e4b0c4cf48a387de185c28088f1109a228a478c7ab11c602848758aa30c060f1c4b246e1814618243b8877302720d0c37084649147123441046bb933e266428586ba9043146c29f4617864e0e3c30b88210e16178c4514821864e0e3c30b85e3104223f230bc821064e0e4430b88f111e7141435d48f182f6009400a870b024e1c9c2b985650c7223c44cd89a10f62045479580f5076e39aa478c17b004a0054385812705f223c43d988951546315c3418993022a3c6c2138f1e91e32ee41f889928c2f0be439385730ada1594012801d002a15dc01089af0c2e18e44cb87b118ae182c44990550f0e059c87946178ae615b42b285770c2e267c5dc87b3112a2a8c3f786032326245a477c5490a9e4402410c51b104221343d590eb0f8621c44718aa30142180c1e38bb91325228e96188f891030c9c1c783910ada159404585e690e30be43d590eb10bf3eb447148218a021f9e254853e8fa30fbc1fb899a8f871eac8758c8521e51ec61da83b31ae11e7e88a8aa288571eac87590f30856215a385c32b0a061c2c22187398d6a0434075470b8656532a382c54d0dbb1c8429791008d770ca49d383c50c06199e0508d70884f109421380ea8c2f0ca4195850b088234a41e286b50c0602848fa4615864e0dec1b49036867710ac19d460581ea3a5c0048235202916a601d859125d516962fa85f904f5168e2af85690c79156e38e855b0c2d163e1ab8593223915fe5308115138d159e0df857b119200547a7444b85ee1834279872e884708d401a83b7039646fc0034111876a04421fcc58916590f4e11c88ca866b163c11a898523ad0bbe89b935f0a0e06ca150c03d24e505f63888dc281fb1c1c3888daa80eb0f5c410405da5023712028c05311950006177805d00a244cc03a85c902fa000403c82e305d248948a8839908e6241a02ec0fd05de05f400083d300ba0a8433f857f066a343c67380530d76108c1298ae71aa10cd61e980fd00ba0004177817d054219fc36e913510c62fa49828ce28543352467b80310b120ecc33391cc82db16a4342895081fb03f40de87230e4a0bbc193816d1b8e17042bd859d02fa0fe46db416d81fa3534177817d1b6e160c18f83d300ba014438f8721037a191433c85a302da33ec30a859d1b921c2c6d1869723da2a2c5548aa710c6490425788fe82db03f46a682ef02fa36dc2c1800100ba014c2118d2281fb05b4177817d064e00041e985a500ba014439181bd199e166c1508335269e18542e080fd076a303c60b8bfb17ee160c2b340fd837a0bbc2cd817d01fa112c6a4416d85de) (q (ReplayFast.packedGroup 6 0x239e193838f114f07c44af486d8a5a1202430c98d0be222e23f8c7f11336184c48d47f18c16183448a45ad864e0cac2c6c52d090516268088f93047639fa1c1c8b7067717c44be41f186760d5c2b685650b120e0c2f2858d067616b41b08589070607c4348904b01e60f8476e45ad8b120cec1ab856d0aca0e0c2f2858903e2163419d8383064e1a4481f85ad206d162619d81f106ae007400a835b06da162404647df8b1653b22c6c32729990e0e193838320760de481b438386ce0d84823433b864e0cec1c1858d299a41143f8869107aa1f7a2c7c5070a5a154a2c6c33b0b1a1fc21c1c33b11ce07c43f8821310c208441ab856d06b200f47f38061114e4234436858f259e424c1c1909090db0cec1ac88a7211a1fc4193886c914f0cec0f888e70fe208441ac8fe70426218445388ef120703cc7784383870649a2477c23729dd0cee19381f12072239c19d8fe1042223ba47ec0f51d1d0cee193903911fa3e940f89065201a03d419d83b51d1d2406189931291fb0c9c81c88e703e2084c477d07306de4192473c1f106ae007400a808c914f40541ac900090db1a4ca664861864e459c0044825846a3a823f8c7f1208a0d7484547f186c60d6482947dfa11e0d6482b47b1a0020d7c806420f9fc2083c7d24797a8e60da41bf837520751aee29884ea83e307c435d47738546092a35dc3270d7638bc71e83591c8d1aee19386bb06ca0dc481c46bb864e41141af90648c2f112c45746158a0a4e9a2f8c42b0396137e2f8832706520cac26f84270aa2151c2a683591afa360427544df864e185c26f86148c2f0c9c0aa4615864e23bca6645f1864e0ca419585f1299a153c2a4815509be13aa2f8c5510a8e15346af8d5d22010e0e3ef92c0839710ac1ab856d0aca0c9c41281cb070616241b6837920761794193882503960e0c215858906da07c41bc903b091a5334348903f0b5b0f6c0798eda8b1307c4193848d299a40dc1b99067042608440048fdf201600f42c8858920d6095c2d686710d2641a411b898529d916b6193903706e6419c2c6c3570ada15942f24589864e40dc1b99067091a53341ab85651f310e0e21581f1064e1234a6683570aca0d841ad8367208e084c10880091fb23ffc03083831f32412a1c1c7270ae6159423787cd22fa0e0c551904911261a4c3c3863b21e608c460f4383846e232a0f8c615064e23f20e5c82508560d5c393856d0aca0c9c1c181cb06e21ec41ac836f0b1a391471f85e51f3219c43498e431c4639042c481f11c1a00f411b91c7198e48f20f8c589064e0dc41b783591c7e2f1c5e2801d002a3e3470c85af07b637ac2d6886d0cda07c22d6c32710c203c46f2458d86de0d642b98565064e03d407986bb0b1a084c1068eed1d2242047f183db006e41f42d6823104724fac83d45ad84aa01640038c670f2d16361ac836f0d7603cc07a83270be200f42c8858d042216b22c6c35906de17c435d858d0c2d1aee19390131202403a30bc3271fca24047f145f1864e3e9c4808fb08b1b0d642c645ad9dda3a44048823519b9163607980f5064e085c4808eef0f3a3a5219dc0f501e63a3c3ce8eea83970e0c41281cb0676028447187b3112a2a8c30188570d6a209417c817b002a0ca401092cb133e250c69488e701a1159e1bb920a867710ac012801d002a008419d832d132e0f1c214c6030acd0cee412842b0ae615b42b283270aee1aec19d87b3112a2a8c9ae86030772245c746835f06ba092c6f382131d310cee35d88250ae615b42b2857721e6307408689170fe2250a0e5c42b064e150c42687ab21d610a487988e310ae2a8c01980a10b1a180c1e3833b0ff21dfc0e580091282073c48a82392016525c1ae8213202d0e0e4539051064e40dc21583570aca0e0c07a80f11c5a3b741b590471f32240a1c1c8a71a7634f48288327206e10ac1ab85730ada159418e801d002a15dc74383831c5a01541b590470bca3e64349904b1ffe41242d685f107a608e47ec8f8d0012092c0da858b0396245c3e085430ee6213435b91de8707229c8288327206e03cc76e861707061a3c481c3e120950e0e30b88a71ffe3a1c4129049047225142a1884d0f563ffc17c9263078e0e0a30bc8a71ffe01e421585730ada15942bb89032092185c3d787ab101221344994617a1e6229c4819049085601e47ff893710ae3a1c11c83c7064e40dc41282f90a0205bc931810f128a150c4288809070a1a044cd833f0c2d25162b9856d0aca15dc48b8eb7128524de2b9856d0aca15dc4478893100e2044499c3850a861a044d7490385f21c9c2b985650c0618e455183a711261e1c408854324c61aea453c42b05f21c9c2b98565064e0ca44819043126e40ec1be8e2b01ea03cc7fe8685114e180c55188930f0e24cc31c9263078a142c4d04933864e24cc347903e914f229c2154933864e24ca49bc903064e10ac82189011c5615941ab856d0bca1a4c7cc903f128a03c449b4945864e40f47fe8d351a72007400a8e85078e0edc11c8051122a323c7eb493792060c9c821856508560d5c7cc903f12670f6c76d490388560d944818e3901e6241e1eb8ee6920710ac1b18365120638c407983d71dc1240e215836506ae15947cc890107aa38d2480c56506ae15b42f2869301ea229e1e38025003a005401083ed07e6265a412c42b06ae) (ReplayFast.packedGroup 6 0x142c4cf454b831e00ec4db851d0786191419488c509e604ec2a082c5109a43ac396872f0c0634a4a4c43c3831e0ca44a1854b078651641e391930e0a063c1f988b9122622b2382c0a109da063c01d8539136e072c28e891d05ea061c3d5884d0fcd195688893708a97152c0c7868d0c5e180c4a1803b064e2a2446388c5115e147427982f707e61cbc45c8893071e204447845f189e61cbc17b890e8a97063c4a185390707072c4be41f182f607c44db93710be2226c48e87ab2945063e19488e7091a063c1c189750a961954288945f078a18dc05080c50a360f2c4a84655870625d40c786550be2265a32ac38312ea152c0c78a8912a1152e1c189750fa2063a1e5c4f50a7e21343d5818705ea0fdc48d4383831e496448a83cb0706230c1f888ba8797141430a946b0db90e0e1c19259122a063c4738025003a0f2c2a584b3096249540a6854d0dba0fc446c8993132a04dc628454b91ce49640c7838307960fd44739259031e0e0c1e583f1130d0f2e4cd83cb1316152c2b68565064e140c2f286550db9152e48a89a124aa04541968c5f0e090f2e46f8915004a007425984b124aa26840a689a9022a04dc6288704870749645d588e6831f152c54d818f24b2239c00a832900420e0c48a875307963aac06847538a0e2eec16c913687072a6c0c788e7091a25d43a9890f0a8621341c187ab065222dc58382f509ea2ef40c347538a962a6c0c7832928b24d7c3f890a68c2f2b5c2f886168a972a6c0c7925911ce12343a98aa90a9625d45a1876f0a22150c42687ab160f22dc4878c1d12c92aa63909101000a4e9c4bc890f0c1e259254dc18f24b21c8430189b515521d4c54d4aa9a4b2063c2b985650c7618f439088e7160e2454554830517f214c48c78a68960f063c2b985650c76180c92c8b0712ea00b45dd4b07a4b2063c4da88a725792a6e0169100936b15cc2b28b070c790f2e390852f0a9a15cc2b2863b065244041e580050fe31fc44da891d0c1e267214bc329230d063e92c8297122a2d0c18088e70ae615b4334818f099e14c425c8a9b06022c8c2b985650c722fe421f8baf8186064a0c7c5730ada496414b866916460c040b987210aca0cac4e38639031e442214bd2590e42239c2b9856d0aca009400e80150aee2ebc5e38175114e0c64334822301ce09d44328bc5129e1dbc181873704920bc47a781cf05620a5a5e3cbaf03652f1623a82b728352ef605091269777141c36e4baf884e239a5cbc52f0e4200740448b96975715344534ba7a96a150a5d2c00104912e5e2a6910093670c347e946e18dc226ca5c7d05120e20d7484f4b8ba6e2234a2aec55d29e12e169cc8c1c847b0bd411e49b7936e17c44634b438ea6271c3b74b2d87ee52ca591c3290a26033c1e24b078a2218ea576c50f27ad2bae0b18f0c95af17c4461493586022a6a459c8b30be224d245ec4f509de22f21b5c36b1c592a5e24b8137287d2a461ab8a9095070c5c54148ffa88e2132470c3ef0a81229e0ba8a968b5b44c4931442b895242520f8c8e1115100ee0f888d3007606ac45b403b88562b9c2d6896b02ea2a5c01d848d0a3614e447f897d0ebe250c78a894f12ca19141ce88a701a60f9c3c288510a79229e6b288648b5b05d456b8a9683e310ac195893f03e225f4575803b0b5a110c09088a695d707c44be893f08561c8424687b595ce146c29d884b21d2229c0b98a8912ca216c4878fa3129a43dc49341f195ce24fc21585390ebe215417f896b03e212343da8531097107c619381f10076257c89b8391071e18b424f8bf50c0a243a573c4f309e225f44a189648f6b146c215937d124e1ed47d14ad78a1a143c1c14ab589e613c44ce47b58f6a14f2554c1730a26440247bc50b089110ae21588f7151222da215c8f707e6250c215897c91c317c447048f787de0fcc4c3891311ed2a961f78964954313d427888ba953f1ed4a594a9d80023d3a54dc0c322112a5e390927a952b0c0c316873c95270c0c98849438a22250a548c4bf03e12a261948513018a0f12543c3f126b52a160628c9c9507197c13d4a6b91421ef47d14a698a2603140c94a618656504a52fc3050325295e17f82a894ab0ca431b80c7224d27362868442938f1c7c0b98515220126ce45d88c50ae6159400a802101a21904457935d0c26224c8318ea910220ed42a146e18be226742b98565002a00840688641123a02b460e8e8b1d521eac1d986e0935f44c42a149a787ae3aba4c9c1151325267e2f88115134526660698198932f0fdc4da498d8f562134410495786163f4a430c4df096621824aac9a30be222f24a8c3f7118525168cd853a914f17c445b403b807225d401d88b70a1e1454289896507de16b64be896b007225d42b285770d9e127ca1a403b807225d40f8803b12fa1444286896512d6127c4b5817b03e2257c193839124aa045479a8f2701ea0ed473740398aca15dc0d888b70072141c281897d24aa25ac36786bf094a04547a2403983620ca4453832711ce0e4407a913b12ca22dc0f885ad0f6e1eac60e890f265200e44be45ad835e234c00e88a7064e0e4407a80890dba260c186852703362bfc09885ad12dd250e19493849283084c0f448e791ce15b42b283270bca245c2f34937a0d6423c85492491fd924ce283852f0ec2154a48bc08b072124560b985090db9))) (q (ReplayFast.packedGroup 6 0x940d580210eda215449f4021909a1eac010915512862c1a03ac01d035e25d401c8015004a146c0d58175004215b42bb89b7294a1dac254853f1096213487187ab21d622ec073831522aa09ec17691010a661bcc03a869903e2180c36f85f1135501d6a5285730aca185c31d88c5052e247201cc01d035e25d400a80250a3606ac01084ed0a1a142c01c84a90a7e1b8442590e3117600ee073831522a900e600a850d003a06bc3b5802592ea008401d8f15114e14343b7401d80ea00e448a8975002a143c3908173220214c4254803b15121f442a1884d21d6212c8748025003a053428b80210ae6159419388d312de25e44b28fa302e22bfc09b8c2709e20e7449382c5059e034c62b882712fa0c149a5863d121e0bbc307875104b611547b7403980ea00540d980391152218203ac075002a063c2568975091a12bc0d981cb0a86212c87489830042234c7d18c15124e2534069938d11d9072e5448868831f260c0c78039036625d428d807506562a244b28aa509e222bc3f386531096249c5f0826511e1063e01c81b3002a298409088cc80eb01d40e58015031e25d425984df11ad063e00a81cb11ba009400e814d031d072e00a8021039601d4246831d12ea06cc29b81730a1e271c88088df05c60bb406980db04f624c218ec4b309be26220e5c075002a072c4ba84b309be4b5c4c841cb804a00740a68015031f14e40d9853702e6143c4e391010ada0c9c2bb876b0de63604655845b1bc501d600a85650aee00e40d9853714c22bb44e381210da100560c789750796005426e84a900ea25d44be81cb116e06ac544842680eb063c4ba83cb0952146c01d8327063a250ca3188a512d6260c4b28aa50e320e742a1884b109a43a487187ab1b8a249c4cf8b07035622bc469864d0c9e05c41868c15287e04d409980d510520f8403a432987c242aa03ac40726a640da00ac3cb00ea0ca41c18943004a005409384ed031e25d428d803b12d6260c45b8965154a128438c816f022a0e747a08f251d8e1cd42108f3c8707063c1c188b686530f2c0c7897500ea13540d589c715120ca4246842791a625f455287b5127d0ca64ba803b00420c9c3b584a9212a41e41ea90c080eb063c1e580210ae615941948173138e2a24880807501e222e432086fb0d310ca61e5818f12ea00ec0d988bd02ea440438f807501ce255445989b709420c2c3298fd2831f0f2c01085730aca0ca401c85510a9a151c0c791010e3e01d4078869911ce0f143204075804201d20c7c01d1116063a1e5c021084e0f2c01c85510a9a151c36e82e10eb50f2e4b58427004215cc2b2857707961dbc3678f15036625e44be8a890d7e18e486b8964879725d421384a912d6008401280151102049c0d98f15114e1cd428883cb12ea150c42687ab09de22dc4b2816f022a498c28d839d05923b1c79e84211e4922062138a91138e14c425c888112bd22a60108ad91775109e0108327004a00544cd8039035e06c42a8854d0a8e049c4d288a9133a045446d8427134122a601c8021064e231c46188a9084f191c21390e707ae421a4d2cc8118fe44024cdc97512d6260c4bc84ef0942147429f884b109a438c3d58c2d124e267c48789a5116e06ac4cd8b8a934b0454a42499f8042088c4cf88d313470c54841499f8a3a14fc4258d751299267608a89a4932b14bc3aa48bb932a26da1e5c7d1151229544a888bb0142146c1e5499b92f2191c4c1499786261d6a4cacdc51165264e28e8c2c93170c2ca7249879db23f5481a491b8186091a14bcc1d29462674050829692271afca5448fb861a2bfa478c56d0aee1bd447848f389e652a2478c327004a00740a584870a6d237e4d589ad09e651a245dc329078a26d41e348ad81a651a23a9c2f524c51d3611d8235203118560008cc9196a109466c454b8f021cba1ecc3d51a4d0f0e0008009046e345a1aac2ed17490cee1b1837d1c5507c60108327215e43641ea908880eb07c403a8d9307c230da0f8c021064e35cc1ec8d62831f008419389f511f60d546c84021878625d40d8818f00420f0c4ba86150c5e250c45b83290a0a0f14301802d0dba237c0508645115a23cc4d184fb03e1008619d854b11761404010899c8a970cec27e84ff0042231219dc8b7078625d40c7833b0cbe249c0d788d31f461edc3d58b07265225f468a87528677237c4698983078625d40c788b702de25942a5874d160e4ca419d474d861a14ac38c83c312ea00e432287a90f6643a4871819b0e9a0fb41ce895f099a12c422c896e91cf00e42a680f11171237e1e181af12e922e600e808922020b6c1768001048d00861e189750072151c2a6818f003a0054010871f265244040688088915b218401c4753972e00e21d4c405022a0ea4414454b878625d42138038878722b43a983c30c8a22e455a854b035622ba45cc8b90a970f0c55088ad0ea61474322813b0a820c34185894d0a96234c49388d981ce1f5a45cc18f138e2b9c25488ad0ea614741e186450a76212c2a590e30a662e2a457d48911a522b61e18aa490d30fbc1f989868fe348341524753831e00ec4c14705a0a241c41af8e508a971c64322884b109a438c89f874b0e8e0b344b2896f073a21a41f143c39512063c4a183c3031e00ec3228329136e14742a584f502761504162884d0f56061c0c280a1078a) (q (ReplayFast.packedGroup 6 0x92410581f5038a000417682db0492297451e838306e2353411b8cb483eb2efc0fa8d1684170054a2491e683eb29741b88d0e838b0f0c51e40518e3e018c39081c500a2177c3b4405189c61c7c39181cd27ba13540e284410b2617b434880511a3634ac68b8d0f177e10941bd8b2480a307d4912805083eb000417682db04921c8c26e872109c607d4105888d05420004380832b176e05a4664432b846e2902105c0510541071600a80010e4a1c8c0e241cd802a0004392872305b60ba41539467067207160e28bd10af616f48dc81f50bb21c520e2c56f291905560be806305da0b8c0e681550b7a08446a780f304f61a44199415580c61c7c39081550d221da20aac063039a07bc1e582e905c60aec0e28147041616e417680f50e4209dc1958155080d0cae00a82ed05b6000412387250e460ba42bd859328ce0554150832b15650a861508d1287971bec39287230e3e1c841e5801500ca02340d78769029617642ef944e879706bc90841ef8e3e1c842a8876a839b018c26e82e309aa0ba427181cd248e154419c84bf08920c7415c81ef1d92122a18ec0670422023a0e6c4dd05c60ba427181cd03de071415c92250905073617182e9057a0734177c5bd042243f20e6c0f305c613740d484e3090a0bbc17682e304ea000407a8041039a023400182870796164c2ef815506390f2e00a828705da0b8c13a82db0002091c03187250e461c7c39083cb02aa0c742ec857b080f263c494802511a90c7626e84e705da0b8c13a84d50e42138c199831d1a4e24dc6218c170846371a0e6c2870e4202040aa81cc87971a4c31d42ef85de05640b08c6e85df314c0b38c9682fb018c00082db05d20bbc0be821707960a9407a8c730002333468f82ed09ce0b6c26e84d50e3e1c842718c0f048e45cc11a8abb157a27540b381590a02368464d855122ea2adc6e0851d0a7e2134875870310ad0f2e177800102fa085c03393f11a3e00540208001199a06d417684e701e603d461f809f181e02440138035046a03e408081c719361f0402b8771063e35220bec3cb14ba0f2c177800105b60ba41528041011a019c034817d1ad50f2e1e582ef080e01a400082db05d2023c15244078e460b8c39082e9244a101c10585c505721bd2203c2e305d20aec52c42ef800208745e9847d1b12109c912840705de370223ec001199a2f4c017821d1a3e35ac2ae805502fa35242c8816324c231cc607847d1b824394537447d9f2a2d120becd1f05da0b8c67b82ef1b822d1c2df817d1b75109e1b88d48880f082c5a243d999460df41bf8d84879730a435043c380022edc11b8bd687070f0c6c7432b80020e0c1958cd0870708dc11a8c12865708e45f941cd940a2a3c0128a5280a30bb4171827700020b6c1248051039a0cac1c18d8506e22f3a1c1c37506da2f2a195ca41065608dc2aa8cfa8657138c26a8441000232bc30a82571601073600082ed05b609245ed8da71b2607341bd8a4080a300046738d4d178632d46a8823700a10c9e1938b0b0c8e2c3a193c6530c962e7218ec6e316050a861ec8d16839b000466a82371b8d071639187210b721bca0bec2770aa9018e031817d03de378c38187091bc20ce46d9417d80021c8c16d871f0e420ba46e1817d0e1a3ed46d98de10dea2e1c2af82a080c707341938015039a06fc031800119be1c94176872305b60ba40e28dc30b7a15ec2c9946719fe37446998249046e2aca0e2c06317ce07140e682b71f6907360008cdf00c62f9c01782e30e420ba468582bb0572082c6c08fbd0f9a45f496081691bc236cc23a92571742370a0e2c15d1955018e17684dd05c60ba42718d33038a018c033806900ca313c13a8d0b1b0232ac15c825506561a7c6f141c5838a073418e800105b6135438f82e909c60ce46f082a7070608440478a650892474a1c1c72305c61c8417482bb057216e4947433980021c8c16d871f05d20ce218ec1cd038a000416d87230e3e0ba418e83398b2a1fc49ee431d83de378c3818de08543480421f82a4839b370c0e2831d058236042d3800119be1614699871f0706357c01e835d039a1f1c8be87f710c60a848e685d508fa10741d38671067237421c1cdc30e1a3782193d2251b010c767da8dc2838b071468592250e46137439084e3063a2234240431d9b660c9c37e831c864f36cc0b08caa838b36cc0e28cab064e36041c1887e864f0b8c17481ed057232a465581ed1b66000426e84e31bc6121422990db042e1dd20e2cdb3038a082c18ec7091bc507166c08327038a376c1f0831c87070d846cf432b80021c8c3908a4f238643e2193c1ed1b66137417182e909c60aec240855902ce32020e2c1ed03890c760798c4e85df0b8c17486d9123d0a5e20884ad088107c608a818281270054126824901264562036c015061e088c14590f71aa605e498f93d5004e01b49f441cb85ca0b5c15241a7846a2b4a05ec015016e5152059c015017a02ca0d2c0150b3623d20c7c0150996022203fc0311b2a01fa03ac011241d00e601c80751d2e0ecc7444075876e0ee48224039a11a3a841da9054804b29ac6e24021905e203200ec6bf09f220aa00ac01d035e25d400a80250a3606ac03a84a90072212c01090e31306371449340398a8614fc27a8aa112862542010c01d007205d403a871f2202069c0d28015035e) (ReplayFast.packedGroup 6 0x48223a6ce9b0e992526329813a92872ee425089ae927708a404f490b82ce37ca3e8c0e704f1083610689488037006c3e848f58036250a474c01b11e922a600d890a8fe3006c454478f80361fc2097c01b025d1c4600d871080db006c03640938036024a059c01b016502f600d80bc802b006c00a46178036185a2eac01b0ba915ee00d857a8adb006c6594565803615b22aec01b0ac9155e00d855c8aab006c2aa454b8036152a265c01b0995108e00d8422880f006c20343d980360f621e5c01b07950f0e00d83c28707006c1c1433980360ce2199c01b06650cae00d832a80d7006c03542a180360a820f7c01b03dd073600d81cc804f006c01341e78482079a0e0c5570e7d06fe69484e122a506f60ad81651c05006e49d88e90382006c88181bf037a1e3a4bac2ff0da921e630683f709e621e2467c091119d25c628184b30aa5233618b88cc92df1044256848492d7074c61c49658a221d0a3b8c1db0b0909767fa87331fed03ee1ac825c80af03ec02b877092bf0a449ba47df8fbe08dc4c244d989b613648d88f4b22a5256e27e839d09992556182947c92a316542c9873a929b004400681509293010c8b1494382ee0ccc98f494182b20612212c30f2766088c13a9155084a283452d47d1861e088c13a82010e3e0c0c3e8833302ee36923e8c3030e3e0c3c111931f23121f42212c2fb084924fe0618c9c926f0c3c172829310ed1d363a68e80819f033c5e089318c6e211497c824a925318aca6846598a464dca247c48f0cb1090600082408c331d9430c41f189f607c2493c1751f9123e61ba88f88acf0dbc2b342b185ba0ac23eec2810fb9248e0008c308d3f140c34f44d38ebe134a48fc68d282d094625682508fef14cc3fb48a5862e229214bc503052d03f602280fc863b0e3418e491d8a2252b248dc5952401137e16f84de812f0f0404b417d8b2e05f21aac2db06a9188e3118c88922b0bf48a64911862e4d32173c2e728b9004e00993c0921f0c0c6e944df85da137a485c531232e205c3f848f58a621fc43ac46b385261aca478c75f1b9923b62798a7e91cf105422148df8e2a212a388c7610e21237618186372615236e0638e0e916722cc78382551ff5235e38f940891ab0c5c17848d38602246a467c0351906471a466c52f0eb5231e18782c2918b0c4496942598d6a0962461c2a70e720a9245dc52f117522f6297937e91771d8c5d848b98a2252c234fc52d095a154a2b7c51f0952097e279853e84b3043487641c384be09647e8402389421a7a00dd4490036022c4ad401b921615bc0989449003603cc03c81bf0382008c0e181bd095622e40a6814b119e283449188bb05760b4c189897f277a1ee43d3816b021a0a9449d48bb8db21bbc96f897e917312ac1ab81bd035e25c44a48147097a0fcc302456f837e15bc15f8948916f145452f456fa89203cc0df81c10386252450682b90ade1bbc18886d912fe233c96f8922916719144c3825904ae3b4a457c6450d311bce37988af1e5e0dc479148af86be0d9479246f39bee37d41ac8df88af305c429485788c33141c5d8862b267515e61ce92188adf15bc0df857903860ae415f83130de518063b6913689a71864269875b099e136c89b82d70c01134e16982df226e134c30048a9899646423c8c6eb0f21229e1f89314914b197c3ae488b8b764882440c1f7230921fe0bb8179004e222c9d9487784f6109c13a40e984f64d14074486980020bb41aa82470d1e11f2212c28b00da1c8c0008355084a0a9a431c20d21f9218638b84f9104d20ae38a87a8902f08ac95f480d8b2a44f23fbc419027e12123f8c6eb0dca07323f3c49717510f3e38c83cf07aa209c44d874681970c1428a811f0195090e87f824315fd069611181a48fa3088c8aa81a584ea44240d282468f6b180c9dd47918a621d523bac7ab21d643cc87d872c8e6b0bfc39f4715a1d23e8a388c52f0a0e1d64097875a8e03529c7d146fd826e4872121c82f0f710906120824305e11bee297866a8dc708e405846e181221e4423646dd8d96451a368ca63078d04be2df91370bea04ba350c06f069d1a7e277853e8cb3101428c845e84a314b412846418a3e510429e461b8df24ab437940978bee025c1d24015802a43ba30bc0152879185600a945a8be3005466245d5802a51822c2c0151b3115ee00a94288aef00546824573802a442a2b6c01527fd159600a8d3e8abb0054a004555802a4bda2a5c015193103a600a80e88a6f00546804517802a338226fc0151a21132e00a8c92896f00546724489802a33b223ec0151221109e00a88f4884b005440b4423802a4d3a203c0150cb10f6600a93b0879700549d143c3802a186a1c1c01527410ce600a9156866700549a0432b802a4cca035c01500d50a8600a8488841700548f441f5802a47820f7c015235504be00a812e839b00542bd4027802a009a0e2c1c51dfa0f5c83b41c587aa0f6c775417d80862502031c4f30a3a152a028c06303de014207ec10110ed01460be8051244a1c8c26e872109c6223407e417d80a205f41ec805102fa00043888bcf1a3633246798585005e05b46c2417d800201442e6821705b60ba40be94db054a12dc52e417d85c60ba415c80fd09ba1c842718ca929e50556221864280a305f403180010e4a0bb439182db02aa073402892bb0d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7628586dc921b0c4c373875c91d7105c68444d38cae134a41fcca1082214d4432883f0909230637788a4916b039c43240cb8196067241ec301175d0fae8b583ea903314cc1ec81a8900b089c1128fcc8f231d3c09741ada98a0f12065c4a9116a032c0ce87910e3213cc0d6479192f6032c0ce8719116a1e4440289628f23032c0ce851d116a24a44bb864707ee1e42402c4f1035b20d40d648038d2e1ccc34d41218822143c36581210891032e065819c8f23201440c40cb907a13bc065896889370c4c94b40cb907a13c4065896284bf196c3c840cb8936104445a883d09da097c4bd83050e3e05cc065891d130214c447884eb07420e7c3c7885f11a225dc1fb880312ba12bc4c2485f8a62104418c83d9194206a4a06883f891612bc782483d916a097c4bd849b116a26040d588d10a3e14fc425913f107a252c4bb875f1ea120f628f853112963e7c32288188937126c4b6425f833a097c0d6483986321bbc7e04835864a0c8c0b8851f1d8d201e2a18807109d2066190832307ee0f8a40acd7f08e236c212fc51f04bd201640a8542899b253c23a847f20f1130607180df004d097e0b88323064a1c5c2798827109a097a24dc8b50356126c09b88d08937067445a81ad06420c9428c845f2256213c41d87bf02e2066c167883509e213cc45a89b712f6258c18288f1165a25da0cec19d12e506b60d588d0833b23040ce896d0a4a06b44c084cd12ba126c4d28839107620243df8aff0612249445e8a3d12ed06b6260819d099a0c94190895d12da22d429181ad11a20c3409b849b136a2bfa264c7bf15fd13060b788050992230419084cd12ba126426047138ba61c4a402c19d12d913260ce84cd12ba25b424c8719064a0c8419185230dbe499a0cec4c9095a25a40ce897b09f21234192831f0d7e10b441887b303622ee445a419d833a13242568969099a2574246831f064a20140d888b509f6045421788310f661d4c4869329115625dc1fd8962900b1544264419d918214a426484ad12d212340b8883f12f613344ae852d033a24944018977117a4ca44c0890d0e3226b4192832309f64a843a948038a520c841918a3d100644fc1f1894b0c8a191c7cf8980899320644c0883d035e23440ce8925117a13244bb419d86120672264c819130224cc4bd880512c606c445a883d099120164d688191302217c4b488bb12ee13344ae893312f6096425588051479217e266895d063e0c9408a84a309f610bc41887b3177224cc4bd483d90322604266895d107a258c45d83f512ed20f626683ed12b92066266895d064a0c8c38c881912c620f41fd8977036206bc45a8a5511a213fc29588290f52222460e890d265225ec17c885e907b20644b18719063e0c9419181b1035e22d4468816f09fe14ac41e8829101e1ea41dd83bd183a180c050890d127a3adc47548198e3213344ae852d064a0c8c40c897717621d944bd8527036206bc45a88d102de1404255882711361edc52b8a59a6e20f6c60a4a57863e411240cc4cd12ba06bc468852b06420c8c1fa881894ab05bc45a4835864a0c8441a4a539b960f8a12cd0eb0f5643cc12c8856949f1d9442a4a3d863e0c842e983f5070125be296896e93ab0a2c6dc49c78d9621124dad1a308bd00861dd8021085926be1f883e289930c7c19184c8833b036c0ce49a9862e1c424c2c31f06424c1c1cf9039068e07ba333c9850d6a33f4a6286030cce46c24c8c3f124f120d64c8883508bd133626688c1835e234245fc6b50e5e180c67e44d9a656498a266c4cd135e26a44998980833b0c84191852922da0672266c9af099a1d944bb93490a5605c438c889b1322191c6da81311182258c28389a925ae252c4b6852d036222d427d8969260e488c36386c10e661bc42a281cc899b26a44d785070aa614b4295830d0362133426c84fb117e2bfc24989d489b326a44d785070aa614b418684d90f5243a44da44d9836223044b188b5135226bc2838553115625a426c82f5121913364d489af0e3205c419283230a5613343df830d0a0e154c29689b595fe25b2460c9a9135e230428385530a5a26d2460c9af0eca06c44e3852b06420c8c46083f110334d243238818940b1e141f149c78a561c640b88325064613fc413889b138d26d64da896c93eb1efc0cd49b58e3226d24d7c9af12f527563dc912b134926d6190849d098226d24e3d34912ed26de9de8980935f26b42808717258625a44d789b582e20c941918525093a209c41a89a4935f140c280871702e20c94191896d0a5220a43d490f3021a4eaa4d6c1b1116926ae3058aa28993182c26444c191f6130241fc4f9107d26a6258848d063e0c944d4882d12da26ac4d689af130226d445a84fb022a10ba4dac525134a20ec3df83050e220c1c57f49af8a4a269447dc83b0f7e23ea4d6c4b312d126ae25884b3135225b4292896902e20c94191886112f526a62588529106a12344d2896c907f0c7c19283230e2e1afc8b0883e934b0c94190813708bd26860c5940b025508fe64e812105fa4ce411f82a4812b152c04a499f84460b5414882492212011c013499d8516295a4cdc62d0ebe4d7a4c8c323064a209a4c7d1f9236a4272260c4c309821b7c22e498985f2352a4c2c50b01d6215c0868893230648da4c1c61f039925fe03790da92fb141c3a14979a902) (q (ReplayFast.packedGroup 6 0x30c625484f10a3614f442590e31b8a2d025c5c8a70cd614e43b684a90a86212c87190ab1b8a192c5bf48a7914e1d7c7a8881d1715308e17f86c90e792e2e3af831909a623a4312894f0dd6252c2548f150c8a13c428d853d10962134427913f0f561e9c5fb80d310ca04c43af8f5113c61d7c7a88c1d157e1d7c7a88b8b184630be08a8b169853253c069886508ea3fdc12a9026914f0c64278871f0a6605d428d88e1109a1eac45389ef183a2c7456682ff167a2b4e0a386ef18ea0a2c548822715a5229e278851b11c2214443d864b14de212c89f88a701a61f5c6148c2f13ad29be3078a6e985f13c428d88e1109a1eaca4d4c2981a61f5c4f1884f0f4e034c3eb886502620c642998cbd0952308c086871f02ea045461484110a1a13ac58886cb290d30a606987d7166d308e0b58b1100f24cfc53349498616252260fcaa104953066199824c928b25146e24c1781a62fda537c2810d111d2e28e8a6f0e95304e57d8c1195562bc428d8940845b0e8c1164c0fa0d642641ae904a9817157445b404783d6012402388b694cb00fc53248d184462342603c4af2445300e0a386ef107d2fee0218bfa97ff2ff48594bfb8082072c8944be997d219a24c3c65703991a0634090a6916722cc4c34bf78a364c525f9c5df03992fb62cc82ac97d3089c690427d8cd6301413e48d1840223440c782f0852b088c9fe8223223607e42a5829501752f9e298874f09151cde39b86211f992f8e0b38df891a30a4c10188d08d771c8435d49cd882227325efc59327c92f6e267923a96034a0c5804bd78a623e7a5e9c15d1ee52f46112809e979f01042214b01960219a25e5c06500d24c625e1c417178528f60e78a3c978f0e1c5e34b05a44a2c125e3c3891d7d2f161268ba90c71257e0a0895e960b2c1456b4bc38dd21aca56bc21b15ae0852049c20b012505560aa84448d630bc43588cf50909242ea1381691215207e2af881e89cb13943584bbf9c4e05847014bbda3e62eec84b867b21412eee33b868121312ede0bb9176975f3e1c1254bab9e6a391c0ab8f72975309342cd82468d63138c35882f086ff0dfc1b98e2c974b27bc5b48bb916f903fe07f80229743237c86e4b9d966e2cd41968b32973314c49be4b978a62188431985370f1e465a5c6c4d118c52e2e54a84d304be0e0a2cfc1dd0bba167a5c3c2fb18e12d1e2ee838e968b046c8a946238e9e188a5a1c6cd25fd2cb6208848100e6488a591c53306321d7c3ac8f152496195c3c74b0f8a221752311c6230f1d0f9628d839d07de0f92585c54b11511ce6983873926c5230629888c0960f13cc27a89f0960713d427789e895af165c2f2447188e22b5a535c17725dd02ee53580bb004d2c06113824c91ab1c8411188d495db48947f34ae78bc61a743a7869695b3147ca164ad799423c144324ad38eba235c2e182230cd12af629b847c957717eca014ab79ada0e923adcc050eb52ad60a48141004d2ace0e790de9553146c40a443d887a2a42552cb1f0d7e2c5a550c3190c3a18a43c788e90d1e328254dc20b04992a4614582c294d729ac01348c98de21ba44644a8f85161bc42f844318d7e10c2544c001233d1d2e3a5865315c90dae9c7856706d640da537c30b15c929ae1058cba94cb010445b4a63803e10647e64a618c661b5252fc29111ad1bd61d285710ad21bd252ecbf912aa18b43b6449f893e289a52bc349072129561d29300947b072c98e82aa90eb132c43a49ff82e6088c4d0810311ad26de2548b98936b101c34c48c78406231a4d6c4b3072126960838274933f13bc2788b8c930b0a440134325882a0c924c0c6330c4207324bdc4a90972409a4bbc241054d25b632588a692d3158c88243bd865a0ef24aec3550ef525062798541225e4d7242cc7ab21c1210e2598cfc90831c8c8c440cb8996253a02bc0cb00ad002e065800a8efb032c3be477b8196210a3bbc0cb10b11d1e065884086ab032c3bd40e981961dda066c31502ea18bc17d8223187a469c66b8355019a101c6a980e88c9f0e3c2e28cb08b63193c3a385b107c524f66a990f702a121e617b88788c37335c30d492589ea27fa45fc8bf0e5923fe0fb890101a634b2468c423133d230e294864b01b63e8c8b588a6906b14741f7839d1f46036c3299308900f0bec0e7828b1185041e0838806902b4b2c8978022900f01c40a846ff8b7e1c7c60294dd05164dba216c3f729c10ffe18483f701b6537a1c0c223061e43dc8698cd706aa080c21143258232454a191c8ff17b10c7e28580bd246d032e4d280ca833b171449240cb863e032c0ce84f502de0c9419188351d8e1c5c4bd43218f1e217a18fc19d0a36201c1ff80cb033a13d40b7832506420c8c763842d063e25dc3af8f15129e35fc2df881512490c7e065819d09ea0c94191816f1d8e14fc4258833063e0c8469b838112ba0c7c6a0819d063e0c9419083871a8e1bfca108d5908e225b2216c42d063e3552216c0cb033a13d418f83250d6a20d429f884d105a10b44b486cb127920d628d819c900f26144c043ff906a23421c0c19d063e0c842e983ff100e0e0241ac19d0a3e032c27a89a5106a14fc16782c9109a50fc3d58940934b12a40ce4985833a147406584f5064a0c8c38c816f09523b1a4b9c4cb02a5258e2ee869c929714340f7873a924b45448cc806f10c9) (ReplayFast.packedGroup 6 0x285a52ed01b1fda095477b499b814230aa328c3f10ca1256e28581ac92931c5c4ad41e78b36079a470c4f111c11b8601586e091030fbc5fb487f8d062eea2cfc6290b3d11c62398470853f0a7c544442d8a3610b211fc2e5047d21a618191489093088c5064847861e22021e7c527079d0b8e17188688ff7125c3fd477785c221fa036c2fb00d905b61be816c8e7b03c460544098ebe134c17f86110706134439e862507961e3c68440d9a262008a005c409001603643bb47fd91be15ba3bbd42f07de2bc451287738612181e06d84a927b503660d5800b081250bc1f78af116c2279c28d92c30952036429f44098ee610243038b63144a009457847738812181c5b18af1061606ac32989e70d7313d4326c4a91fa5184617f83830e7d181e1f7800a8813002c204875f1ea20fbc59a440980160cc61fb83ef16bd02ae60e8ad080170cc4055800b15fa4e445788a13061a13c409d8ad50a8216ac425884d21d21eac875819b026a04cc2048afb12822aac57d892115fa1b6c571843313b6030c64e8af30d7e473c30185cf9d6e2942219c8e3154602a405286070c222572204c33115c60cc400580ab15e210244ed8afd14260c342788ad50db612a49c88541109a202c416884b21d2066c0998135027616ac56c892102422bcc197c4f101aa193419793371092180c0508955116e1ad408684328813284c9c884f10a8221343d584090a72307455585cf15c5102657e84f117de2be2198c0ab00160cc42788a25004a2d8a198c409001602ac9c888df0a810cbe198832f12b9173e31681b314ba030c3b988b68813002c05593910a82212c8718dc514610c8628d94e881d3089411383a4815714c400580ab285e03a45788afb14261c5c0b8851f0a822504425884d155644fc5728f9f0dde19141ce84a910520f8c5718403067a122c0988149028219041908333058a276c64e881515e50f9e28f942f0a822cd442690eb04672cfc9ae8abe81d302aca1785310016146c2a0884b21d208cc7a88f9f1f4650bc28d8539144a28bc4a080e9141628b43478a190366030c75b8a02846702aca17800b0a362522074c717073a150442690eb1016182c62b89ab18564cdc8e782c7137a28640508827193a108451340ab8016266c5788a130a3e13c42a0884b15ca3d443af8af9095214c47cf864510a221ec426882d101644fc490844d073a0f9c1f180d701aa29bc555860f064630ac99b8ba70d0e276c05080ab0466160c1ae85cf116e211c1a2810d0ffa44d4074877724e6102435c8c3494df2b947a8875f0a720c0c0d980c3116e2a84571499b8016266c5378f510ebe2a7c28d84f10a82212c42890e910f63e8c54d4a9f944a2b143ee8b5e953728b43288a0a9337002c4cd8a25153e3e8a4cdc5310a72002c4cd8a6f1f3e0c4c37784f115352a860b983130dde14c47cf872105164ab408e811729ba082c2e1814915212a6e28d8541109643a454d8fa314312a6e42590e906062a3c7d18a02951f073c8c281ff17d1266e4cd81b294df2cd4005851b09e225262a0884b21d23e8c50f494395a227cc3e18b62914f50bc5b08b8113e22b3c28e8b8490b33be47f78255203d1ed62a1884d0f561d2c59a478b983a2ac23a5d49b13c516760d589f8849f253c37286eb1e2a0c640ba8303114e167448789810e7a09f428685fd259a35b414d824e8b3b229c18c875f09a6307c54a859d11d1002e0d5800a8ca3192c5374321a1d62a8c301890506660bec0ed8a9a80171d2ca17851b00162bc44f38b610a824b0c06cc84b16b2438c6e28b6318062cd2005c51b0e9650bc226839d0016248457d89db0e2e0be44a184a902de304447094b91d8e53a45798ae31096213435e86b715f2438c89f87ab21d6238c8798aa30142043c30383210ef22bf42d8874680171d2c226878b09520e7428d942f0a7a212c426913f0f5643ac3da816f28f630749318187030a2b3c48480a9014a043c38b872f1d8e1cb430386110d6e1de43a3800b0ca203645fb47b5a93e27c23c5c51b0e9650bc3c588e11096213487187ab21d6371459089f317022a8c4718603014230ca3c5c4a90e9650bc3c5851b0a7a212c89f88591622229c19087b4914f0c6405f80b501e22062190c2fb1542307c12681db03ba0894113832090b314cc7cf87d70c8a305a3dac74b05f650bc29e884d15421ed45b5885913d11ed6a1789e30a7a21343d58bb9167d1e2e28d85390ede3d4478a88e1103a1914425913f17ee12a4614474b83561d2c57889e70f16146c27a84a90a7a212c4268b1521c61eac3da8dc516c51ed63388b2322822b1442a875316b11e2e3a589e715e22d7c32584a92966213458a87ab0f162b141408753174e1ed45ac478b8e962d7c4f384f515e2262c5b18b150e3e2cd418c853302ea051c7cf86ef051653742e18a908e9713c438f853302ea14e445389db0952146c1ce853d1096213457190e3227e1eac17f8c1d1556252457e93af0e96100c18881470fae31d406980df044e1e2c5fb83a5067a191432384eb0916120c57c850d0dd212fc31686970bba2a3a4a4c51b09e212a429e884d0f5630745558ae305fe1c7c299817506322c8c5698ae4914f2e2c45384f1186225244f94c3198621f5c06980f1095213c428d853d1096213489f87ab17ee30743298b2115a218b4619ceb71501))) (q (ReplayFast.packedGroup 6 0x289459a811d0d122b1408f8b5f0dca2d8425489ff00160cc42a1884b04ca2d8c4698b14823f047459a800b023a27fc4608b6304ca212c2b78b61023e2c52344c9ff023a1a24456c1ab14491a264ff811d0952002c54f8b35023a002c29c86891872251ca1788ad16c52a7e1978b3494df44c486e4a6593ce2d8c5628b590a3a30a24ffc00b023a4af407387d71669268e5b08ac5085a2d7a3dac04f00fd1b962b7912f089504761f7811c83b3183c5be411d823a002c07381ab0fae0764118851b11c221343d5874a885726ac58f41d98f6a047400580e70fae07642158abf0016039c3eb8721157a2c42215c0e710ca14e43b7894f08ea10aa0ecc7b5023a002c29988a50dd61b9432f831501ce09e44d1886527523e5426f83d90bbe0764042821c930b100c41448698c221a3c2ea47b590d20474005831501ce4b140a2813f03561f5c4c287b507fa2cf24ccc08b01ed229e4268a6e90d3002c08e831501ce4b1409f8145114e21a40d587d707de1ed625487b490d30ccc43448a7823a002c0d580e70fae26641f7823113c61f0c4534999862a039c9628145027e1f5c55f80e7062a2616111833325ce440c58849418c8a2f5a469c515060a05cc18b85310e421bbc5eb92ad0cc208a41358a6315220524059c0b318151e8e0fb9381057604c44cc82b08c730c3c8f144e58cba2a821f3c3010186442431c83010446030c5d4412b8446234a08ec11d143e04ac537432f861e05cc1808223018644245d488410846101c6c3412b80164af408e812b1096438c5018a19108e1b64377910f146104ae516884d21d604ac505935d145e286408fc3050a2a0c3c0b9828b12d649ac08f85d50796105c3748a9e823f0a2c18786f10575046608f811904830384072802682570c3c0b98223126a234c120828b1431047628f832f025604745ec8b3c823b002c09584e5157e0cbc95e8b3d10a221ec1fe860f14ce0f9c28a884d101613c45f78c2b266e2d040508317116e2c44090811d022e2e7404587a311d2052c07281f904f123a647480e101ca15ea474c279275207e42bd47a38c8a198433186870baa173462a863c89cb04ac19792bd167a002c18080c32212180c23b800b0446234c06188b700920c0488486210a2a00045d4817309e22fbc5a08531062e23a455e878f09ca27fc39b87332642465c00b844117ba4574257917117cd11de42690eb167e11dc5cb429f83ee1e8c506412ba57a0a7c197812a8d13250455d412b8a3e238429c800b10960c1428a871f061e147c0b984f10662261455d812b051649ac1788229074a11b43b685310dde2f5c322826b177648d4548446d8a2a4d7c2d186108257002c0b9871f0a2a2134428887b0a72212c132898515760e74198880b227e147c278844d164214c43778bd70c8a19845dd888107c6298c25f80d706ae2c74558860f18561a1c34480a1046a169c45b83450256200453280490f2a11b43838e1295770c1438f830f02e6030c87b89ff116d261619885390016212c132913f060a145438f830f0a3e05cc278841102420e7459085310dde2f5c35d86450cc22aec1d28bbb07c60274257833d05e20ac49d64941861e05cc111801b11ae032407080e513090a7e19792bd001614e43b78f511862212c42690eb053e002c6ba851f09e20cc45f78b7d12822b32468c00111a12e6637483cb0ba925ae38f8173060a0c3c14582f1045249ac10182010706157499e48af8c0622ba4a3c30f02e60c0411180c3126a21045d48876865f4af4005832f0a622e6445288c10ebe1b943758c31109a43ac1198423126911de4268b1121d632740618232865f002c28f92bd02e60cbc470884d21d62d04187829f0e3e0c14590828b05e208a423b8c330ab911de28a871f061e05cc45b895f01e203d40598201029209e403b82c31f6611da36dc30f04f24ea410083388b57080413c429f861e05cc5c08b2126ba2b441118bad053e234a197c00b257a30c4425884d21d2438c405882d21d630549de93710e9204d409985ab04ca251c25486db12d62f341978b3697d3030c4344bcd82422c424b5c2330a3e13c400589350c0625ac254853f109621346ba90eb167e2e5ea1b8b3692d7088c469893501860c0464e8bcd17d22c42474c3170a624ddc33088e90eb21b94331871f04460c0c55e898112d63aea55ec303062e088c6a98abd09ae00b498f8603017e437c3a1847d03ba1b0c2a54abd862e088c5cb91a721be02fc0ee8abc98730c3c1118f5117ae1dbc33183030036039447a88d510820a440ef4c37945e216c50540ab815627ca5f4c51f27f22124470864501a62fa2197c3ef065d30ce0a493549863147c47048798c960a0443c426385020884184839d0c96098a614c023183f44c43a94c198a360bdc40a4c178d9a111a5fbc30b17ed3046324864c97ef194c326432185f20c825f4c84b227e22025ddd13f21d205c41ce83e3067a12042438403026220a4167819a971718a465c4b8585f226ea149c2bd057e0b94148829303fe07f42118c1894bb03cc0e1ca5d03863b5412b8ece8bff17fc1d24ab7a63e347455b817e964703dc03b833295ab1b34091935695a7021407b4209a04e08247fb41df86662604126824b044e082c0ef81cc9543175c34d4a9f87063422544d49d01ed17fe2ff82f094df146c4704a178c8e) (q (ReplayFast.packedGroup 6 0xa4c055800b064213c424b85190a7e213441687ab10960a2c17d80ab06261c8436d83f902ea31d42138d6d044a155c1c28a77059227221c2c28b06260e122abc28b0d9610ac15643f981561b6c27884970a3214fc426882d0f56212c17d831300160fe4164873d0d964eec31986210aae3b140e6933d230a4ad410291fe8e7b289c0c98af28db71b6c27884970a3214fc42690eb0f56212c14582fb0e421cf463a8427044a216c5d288a713e2182c91c8728914f20b43d582c910122daa42dc28b08560a92404d0eb0f5633c239ec4f1065e0fe44d58af9032628b236dc6db09a61d7c925897315251b6e27884970a3214fc426882d10960a2c17d92bd084e0a9c152843d0d6a043436d90ff13d1109e0e784268db720b43d582c9120a2daa21ec72105f631d41128313051605d46b6842b055a1b1436685f10996196c650442b8246046c2aa84c110c9109e39082fb18ea0894189828b02ea35b40ee81db09961554650843d10c90fe64ed819313790cbe57d8193145d0c8614582fb062627ac57a832f16e20c845b992bd02ea35b453c838598420e0c37681ff23090cbe14582fb0626146c470884b109a43a47d18a2902ea35b41978b730c5a1d7c61180ca865f0bec1fc429389e20a4c19789870a32125c29f884b21d20e144a3432f852602ac0058b1909e2125c28c853f109a212c874832f070b034c0738c2714310cbe87582230462006c54189dd08561cf2166c7ab114d0a4e005829309e20cbc0d58944852702ac4c384f1128a296c57184f10a32125c29f884d0f56212c41689dd05922c5c428887b227e0a4c286890f0ebe2c741fe8385059a02fc05a855501e221921c2c50d121e1d7c58e86030c661ccc2ab8ca11d8a109c1ce864b07c60cfc589808b1b9e1a1a166c50d06060c4c3a182cd049a1b1c11384ca852713c428c84970a7e2144404884d21d620b43d5884b13ba216c1648b1f162e21c4a5c90f311c6241455186b50e1a058c05083b903a60744301838505262c4c16a8ae70db5261e0058b18928b28640c98ae2865f2bd4197851f11be238249ec4f1126b036ca1542c982de101493181f1022a0b2242dc9dd08562c7236dcca11f72196c4c342938626093411282270aaa132c149450f8a1e112229dc0c3039e440c0e582250aba02040fe933e896b31d42fc90f11a190c8e558885b163d0b2621782c909690b36126824b05ca08940e8813b8aaa0af2055c32303560c8c055813b00164e7c5188b7f16ea13c454b82c529d22e04182871f13fe125c5a083fd0a76212c8748c2701a6251c0b985390eda2c84236822b0c7104ee191800b027606ac2788b390c9a287a09dc3230156002c0d5851d09e21b6c1fe813b092e14ec425884d21c644fc16648698402020410a413b87fa14742788a29061a531c5ec898b15b204ec36c884b15ea034c32290e9277a04c45c48a788db728b43268b70864702ac005832313e62dd45bf87e707fa21348758b2113562e040058b75092e14e43b68855097242521d7c10d0d964cf2191c0ab09e2002c29c851d03660c8c24b853f10962134871913f075e1b6c59e43af89e2147424b853f109644fc871884d075e1b6c4f7483583ee1f421d7c4f10a3a125c29f884d0f56212c89f90e3183a0ebc07386db0e7b2c7456682fb0036444c5be43af89e2147424b853f109a212c89f90e30db614741d78af8864714742788b7113d60ff45ec898b0646213457a8ac921d6039c4d58b7300362ce236dc3fd05991156978893c859b1c641ce8647221e4c9c1f18455059a209a1d7c4f107de2512197c1ab1451099604180f6815702ac0d584f1001602ac1d7939f095214fc42690eb109643a40b98265065e1b6c5188ad1152e309c9ae83071682034c5c08515060a2c84145896b24d609e432e88688db713c4254853f109a43ac42590e302e619345058a1f10a64d743228a2f0e3e0c1436d863912d608a413c80e50e791b6e278864d14310cbe1978be9126a180c23b426589e24e7c29f884b16ea28a41328b38875f02ac0d584f100164e7c254853f1096438c4ff83af145220d457a43af8c9a469450940ab875e13c400580ab273e12a44f989eb0db614fc073884b13c6438c4298645271a2722055c3af09e2002c95e8175062a039c9cf84a90a7e21343d58a3f01562c841118abb22a928fe278939f095214fc42687ab183a212c87180e7062a05d454f8abd0e96214c322938d147d2af68aa864510a52aee61e82fb1543335c2034a9f96322b2461e82fb0446455459c8841080d1b6e4f989eb137a19361868a96875f13c400586db0c9a13c4005816f273e12a429f884b109a438c3d5882d153e02ac5908b750c5a4eec5b68405022a498c0f8842f05920ebc7634a9f983a2a7c8d2932515562b8c162862d2776498c5794a9f9b8a2bd24ffcb7515fa064c518464d89e2002c32686db09e227fc54f8495109a1eac0554a9f973e1f0c56f49ff895213c428e853f1096213487187ab183a2b248d28aaa8c9b13c4005864d0db727cc28e84a90a7e212c87189eb234a276a326c4f10c9a2dd45c08495109a1c2c590464d89e21474254853f109a19341858afb0e162b8a326c51d095214fc42590e30c9a4c948524689893a1b7c998419386122a5a08fc22905ae143c0c986db01ca0ce208ec6471b69002e4ff81ab023a) (ReplayFast.packedGroup 6 0xe161d683a9070a06ac1d743ef8db24d621d7c0ab144a0ebc5af43a9870a0ea41d680ab0a721db45af8b1510aa27dc1f2c4951096438c36f910e877f143436593c4877749b43a943a9875216741d481ab001602ac1d683a916b6125442590e3109a2d8459a90eb02ea2d7c4c9844b13ce2c545788ac5051643dc17d800110110ea605583ad00160ea42799431172a2e4c1d7c13702390ea605583a907090eb60558b63075a06ac1d683bb075e002c05583bf25ae28921dfc99f1692082459543bb81560ebc27984c3075a0eec0d58a328777002c0558b93092e04dc18686df17450ebe0558b63075a02ac0058b5b0c9a22b21d6c0ab075a13d44f3432386461ea21d6c0ab075a0e1458a83bb05fe1c7c24a884b109a438c3d58b6313ce2cd499291a505160b145788927030a0ebc53243bb8a721254425884d21c643ac5b1876b13ce2d8442988af15450eb61c280ab075a13d44fd92d7137d0eb61c280ab16c60ea63268a24870b002c0558b5a8663011476b432390664d62117c7a906461eb206fcf150cae362c4a7831902ea1c8435386af152a0bc41178cad01bd0cbe09b8a1e864720bc0b783a8859b0cb479342c9a5ca132a163c53501ce197c452886504f24e347ca4233860608ca14cc319134a2192149c31902ea1c841974233851635b41c24139884e241206fccb710c902ae06f80ab00160b1c09c8233035613c428c84970a7e214443d884d0f56212c89f82930592307414c89ef13c6307417f831902ea1c841458c7513920b3432889db045249ac42385550dda004a166cbb50ca2276a164c29309e2146424b853f109a20b43d5884b13ae0b24563874b10aa1d7c9dd86cb05fe1c8425a429389e2146424b853f109a43ac3d58293183a4d744f8429389e2146424b853f109a43ac3d5884b106644fc48489d7159e05bc38b8aa321e6238c43883b1021e3b1c2058293059a294c23242cd86860d0421942938262115c43280d307c908ce56481ab13d60b3460e413989e2002c0558233058e4af4191851501be04e41498a1f09e22cf400584a90a3214fc55f860f07fa053c426880b0a7204dc19884b91ee50cc64cd8c9c8527002c27880ab058e08cc95e8515064604e425485190a7e214443d884b1066037c1458209052628b451383fd080a280c54d8a13108e375c5da429389e208240b982ff255a0a2c189851502e22a5c167829324d608a423684f10a321c841d2839d1d8e100c20284eb0ea2211c53b429389e22a5c16785190a7e212c0b8873d080a0e74414420985164bb209cc4a90a7219c4269875f0c2221542b5855f0cb612e43f890c1029e0a4c4888f8102720822191c00b015608cc16392bd095205cc17f80df09e228a41d6851f167214fc189828b109643a453c893d15ea49ac47f846c84670b1c06f92bd001602ac191849709e2146429f884d21d608cc40583310c7e0efc50583bb058a2a5a1dfc5390ede125c9ae8b7d0c1e30ac85e80a1193a12e21ddcacf29d22b32198c4f10a32125c29f884d21d6212c87482fd02e64ab41ce83ef186e05c454b8193184e0b141678c1301a63b1c32f82290806101413c938d04021574198935d047e2daa198cacf158e1cb435a850e864728a45648b730a3e4d74449881111c10b1e16381ab01be0b1c4c383f906460cc450c843d162213c428c84970a7e212c8748c2701a62a5c167813702e2213c3d3885110f62134405893915622c741ce80d701aa183c76383bb077e101420680370142296c3be88b703ee1fe4086827902d619144a98686887b13c44a2432387f2261c06f8519092e0cc419143f9930e0b1c05584f107f21d7c1828515226e1894269894510ea2c421fcc98701be125c28c83ef06450eb628a83050ebe134c5fc91370b3228a428f88e11672212c43a90e91f462bd2163c0df09e2002c58c8519092e14fc42687ab0f16277214cd3d30ebe276c4a78f150c8a0fbc44080d310ca47bc42c4205884e10f206fc205058e037c0d5800b01863274a1c80ab167213c428c853f018605cc3908293062e04ac87a91a70532180c45b847681bf081416380ab257a0c640ba87210016037c197c22301ce115443240df801612a419780ab257a0bec278881d075a2ce428c853f109644fc53381cf0aae0fe40e7853506320bec390800b0a72219406f80f10662440c75b8f731efa0b9439984b9156e0ab22abc13110ca2cf457280d312d90eb695e80ab00160cbc29c876f129e3c541d5d36f18090cbe05592bd001613c41d58519092e14fc426832f07590fe68b28214875b278c3858b3e87570cbc4f5851b11c221343858b72865f1d7c54a84d3129e3c542df838286431c8418b8d5304460bec541933501c223d41998d310aed0b1e1028b1085272b940c98a1e840b02ac390853905260a2c10290f7124e05cc0d94205852613c4005832107f2146424b853f109a20b40b9828b05f602ac18984f1018606ac64e873d040a22dc08690ff0d6a25dc4aa420589e206ac0618c9d0e7a125c1978205080a1464005853909721dbc6d68ea310c20eac1d6420589e206ac19780c3193a1cf420290eb0a3202ac102824b0c061cbc163839d10c1081618982fb051605cc6b680c31716132c64e853b0e420bc411281db256a46146a782050ad61b3c30a43f989e22bd406181ab193a28a4a1c89348643)))) (q (q (ReplayFast.packedGroup 6 0x10ca19bc0870106009a188d0771dfa0f5c847424f849e059c0b48dfe849f3d0c0b18e5684674e7436a8b010d4e328210cc637232506f6a1181bd1e12057c6f940b394f602cc58d81cf079205d418182332496093c3168a95125a3adc5c186c31ada08640e6424f963608cc05983c9049e2cec0e7817506061c7c145831118ea35b4610838303fe231419b9257042d08662ec80f50432200a119c0b307922c6c59d81ab02ea0c4411985150ed91cde2df81cc87930f2459d45158c5a2acc11382df28ea18b475b81cf017e2e1c68691b7070607fc90443c983662c6c059853b14f508f60068124841313ac39b92fa81672b2c59d85150e3208f458d82ff04124b6435a862b2776144438f8b67016606ac16189ed16de05bc17a811509f6148c87f8ae910620e6c3d992d10791145611e8b1b05fe08244788b7a858731d43eb80f101ce4ba2104cacb167608f458d820901be2dec5ae81ab13da0b0c3eb80e7183a017457b42c3847a08240d589ed16362d7406f8b7b16de30743d490e310a646943228af701ce4e3453d40df8ebe04e417f8f1502a6196c06f4209967602ce51581b3163608245b3851502e608f409c8b7b05160bfc38f880b16de1d5c57b830f12d618e4935822901660b0c3788b98816705240a080b290170c3436f86fc8eaf08f458d81390d2b00945bd44d38c561d7c26988f112960b4c32d87570b721a5214fc30d21d2438c60a93bd01a604c49c68ecb053d1fc605e83c6847b08f45bb449980e60e42244c4992195098e20886ba847b2b2c59d8263047a039c58d848916f61f5c5b786470eda1fc436f849d10aa225c8e2423d84c62c6c24481ab13da2dec57b8649047a2d7428886010c3e19ac59d82ff0e3e31d465687d70fe32dbc3b6849d10aa12e4860448996361fc4244880b167520ae7ca8d0d04fd07be17f87410d964eec48e881d01ce07ba40ed3f328fe152a0f7c77510ca0bfc650827910ce07ba405c79114f51fc613181ab13da2c6c57b823d16ba2cec28883190a6a0bfc0ba871f0fe120269dd891d0c3e1d0c0e68ca10b864612244c26316ba06ac244426384c620245078ae11582202c9bd8a4690170094557480996762c6c1318a2b03660a2c17f8b7b02e61454404830f24d64b5c5b7876d0c221bc4101918490131f7457b42639596098c59d448989e227b2131cb1b04c612240d947918a22211c3a1874b2905122651587dd15ee1dd4244426394562c6c5ae826309e22bdc4f688d3091329ec28a828b05fe211c0fb84890f22514c9a181d71f560532115c22b22411fc614592ad19d213ac3c187e9028e04f420d93bb123a187c3a181cd1942170c15d47e999d214444328cad01e2187c1e4460185fe18023a5c2ff062e1b243a5478b8a6a187c31887430c2e253c2a587331d891e0e94f890c8eeb1dd430f863116161e3c36188ea8eeb1444a418c79161e1b2433188a88ea31b1c97f474b8d861d2c2a59185102e080c1c141ef923a0c5c288871f102e09ec13c82e505d607ec28b81ef082611223a5c5110f22205c26547438c3e18c4265426b85e209ac16144098c622c3a14fc30f053d0fe694682c2808f0c1428a9365008d0b7616e825f85ca0a3c43b41538ebe097c204413989a61d7c09c81530dda0fe239ec73325c114de3d9818888fb0c0c111824922120c5c3908d5303ba11f433186610a6e135c2ea473187e24cda389c0db12d906ee3c788ea837306e40dd87e88e23148c36f9359225a4b2a32ac6470ca910c620284308e170e7432389908dff14849c146dba9561b7c24c889d0f061c4a1dec4f7073a0fb41de46af85fe1c42131c3f10a52098a328c52b02e21c644c28be0888b140c222464d8666092a1c0c2fb070118f617c87748c4b1afc39846158f7e25222cec6570995155e2658bb287971b0c1e5445588aa0d32287c82b183913c627f860f015a30748308a86849f0c6478a894f02ea492c29b824f0dfd12de18186330b2a1d0a25ac8f5001a088c17088f511624cb222bc457211d11de823908b06ea392222ac6a108a911b6111830f14bd115e47c904a88ab17049128278887b0e642dd839088670034076440d975e0b945f643fd82e60c0446a43a9826225ba159c2b3096d037e4a780df0df1044e08983a8847f04dc5104113847e06ac089423f875a044c055800b047e082451284a916b651c409b851f02e214fc54b939310960b3c4198b59080a123c1ee8ec682731d7c26986110abe04e211fc0ab144a08fc055800b16b610344d1423f8156289405583ad070a146c005811302e60bf49568b5b08660ff432f823e88672e4454b82c516c220545ac423f993a03c49c6823e87fb0ff4874884b285e1252206c3ad022605cc1c28721015643dc1fe90e91096125449f8b9087fb511457f4113870a02ac0058113257a0eb44f38b5b0fce21343d584f507fa1c8417f8c750516103456282f50ea606145ac810d27761b2c2fc8ddf0c7910360ba8313046629d21fec75f09a63c544a7865b07f31b9c26583cb18450ebe4ef8115165104e632d87f0822702ac4f380ab16c20eb495e89f9001602ac5ad8495109a212c4198385027243ac42b8aa30b0e1eac47190f3021e044c24b85190156258435b8ac501460d0e30483430e060564232434386820d0c4ae43ad81562c521c2c0ab070a2d8a1d4c0ab1669) (q (ReplayFast.packedGroup 6 0x36606f82190c564eec49480d882d7044c0e9853902d6316c0d9416b82d62bec57281d315e64b0c4ed853b14a1074e0b58a1315f22aac3728afa814f284c28f80a682d7044c0e9816a819f031c31b8eb7019d05ae29c816b10ee284c57c8af315fa13bc5f7416b82d608ce54292bc82d714e40b581b281b3284c57982330a3e0362119caab15e61d4c4ed416b82d60fdc57c416b85fe29a406284a90a86212c419810d02e612a417f8a1315e6146c57292ad19d205ac57a81370ff61c0c9ac416b82e60bfc956884f0f4e2134416884b21d204340bd8511074e1aec5eb849b080611e42fe813108d630d4334819902d61c342db87970dc23a7a071c2ff1b99029e5798afb283e2052051c0a3014e2b8c06f81ab13b62be429c80e30ede2bec17c92c315e608cc57e866b234108ce0ba8721063214d478a827d0db9038e25481ab13b613d429c80e315fa22a443b851d15562bcc60f853e81c7038c55581d3818e18dc2e740e395f206ac4ed84f505ea038c57a8495109a1eac3a9818515e60434365899d15c9038e0d589db09ea11c443a8af281bf02ac57840a781c6028c57180df15f6146c27984a9022606ac4ed80ff0a7e029c57940e381462b8c1c280e315ea06ac4ed84f515fa147429c8495109a20b40e98afb05fe18ac4b288770d6a497457941d38356276c27a8af5092a213407f813b92222bca071c13b01c62bea09dc71f05fe18ac2888ae510b60b0a071c533089a06ac4ed84f502de2bf428e8719124205d429c872705f203fc579873900a22bbc8c083f3094e0e6c2a094b900c63b1c425884d0b0e1a8c871913f0f5616c4879876b021e22bc3bc8aab0c121d1a05dc56b27bd028e2138319014614e41d6848f163a139c0d580c713ba13d486e884d14b602ec31b88dd27de092c1728227044a074c58884cb027502ee11981ab13ba14d43908175163e1dbc9618905194e3c544a78b1703a217ec9b7850b09d6038c20a84c1017508ce0d589dd018e16b418188450c6e23749f7824b044e08940e983d904661e3c41f45ad8a6a0c643908175163e1dbc9618f1504fa2c5a273cb1d075a2ac425483f70356277427a94b3114e213430187ab27b2528a247c0a3075a028c213851b09a62c7c0d589dd01fe2c5c2478c031621123e58c80a70fcd109e0518b210616194c0d586b913b90fa60b1815d1e210eae70581591c0106760ce92a519410d0e3af885484c30fdc325851b0046212c42887d9227e21ec1f482610d16174c43940a381462042053c9111099028e05180a70a720bec0898343091e1dbc06386371d6e109c53343438c461dbc45840a790b6044a051c1130a6a0c6429c83ab01461e0c053885f06860bfc404434381c61dbc78a87570fe1029e29a878310720a2c0d583190e4205d42d682ff0a224ab427388c50fd1028e07181130146217c05e88208147037c0d587f728f62c0c41c84a90a3614fc425884d10661eac8759263030e06144b38ac716ca2dac05380a3021e215c55186b70d7a0d0a3fbc8f913e10eae08985390fee21e41d5876f2776180c2548abf167a229e1fb864b05022e9a1d5c53506321c840ba8f15129e09f41d54879895206ac58189e30a3614fc42687ab157e1d4c59b45ad960623aca3d887916fa2dac2d690dc90f3229c28d887901fe2b1a475c8eb13e11fde0d5811301be242425489e30fee213459f89118a161eac87590f311c6215c551810d01421ad43019394921f138447b4909921227c45b5947b0a3616b4011490991f2146c07f8b3691f3275c60c89e886470c8c93148a7914e2da2475c9ef10f2275a469c1d728a121d653787528c3714e425f84a9204d123e18c81751e2a253c60285bf044e186a22ec3dd091d0f3e1e7845c902323ac1c281ab13e614e4408887713d213bc5fb4811870a06ac4f9830b0a7227c4279876b102230444f74811835612a427989f3061622bc4eb881110ea27aa408c2f709e623e44f48dc511362284875881111e6234c35a930713c923e628e881491d723ac089851b09ea14e443b84a90a7e212c42690e30f5637145b6875304322b42469c51b11a5139e27392dc91d713d45fb81130a3613d45c084a905f203fc29f8b6d109a1eac87588e321e61cbc39680a111c3043445cc6030d6a4e92269c75f129e144445c84d30c561a9c36a89510d39234e253853e90ef0bfc43b40e381c64f2a213c4270495231609e91ac8dbb3c544a785bf09ea1b7494187f7110321343d593d9030d2086418894f19421a3c1e347f789ea208236ec48d092e199c586447185fe14d418c872102ea1b2c9dd891d23021b7498387f70c3e0e8409184710f1e2202458c0c705f6253c78a85bf160122be17d862f29c64c3434e82270b6e19ba311c845018e18dc75b88b10d920bfc3a080df0a6a0c6431188af194122c60638930915f031c31b82ff1892076c46e8b01044a1704440427da3020e7c13e485f827a4a6a3fbc5350e4205d48c083a1073e10445a1878f10be2cb43fb88ad82460c7a454c5110c6e1802453c51b01fd220640c83d90916106426048778d96215496c876c90eb1b7c56d4861a1d622fa42dc0c70c5e0f1a418c6ed0dce0f0c1e3480386124c8a3abd2830abe448a28ac37f0a2918b63b78f1486ff18b41bf84768c5b0db41bc837b1c6114567298e46886701cc0a643c9801e) (ReplayFast.packedGroup 6 0x61c08680a101ee0e0c780909501f601a42664383897212f427283c729ce1b141e142a981ce14d41638a830cbe229443282e505ae09e443385c722f60aa213fc2ff0c564b6436486c3080e205c13c86970b7a0e0a058c0e7062a4b143eb8145027e02f422580f710320214021804103964b9a005c11304fe02c40058023079a14cc29ec0e7062a49043e882752232445c2e084de8a6714e43b780e708b913362359150879b008c1e681a581ce0c540ba822305f600ec0638cd703490f3613f80b10016008c26683cd00e6490495287d089cf16949b043cd81ce0c540d4924117b60f343e844cd84fe002c29c84b9097a142c01180e7062a11c40d4849b018202dc2aa8b388937112c8d883c7073e4d8431d94e70b26048c08d83930aaa453a238c4db17b60f1407a85a50726164c31d400b8a721dbc01180e7062a06540ba82530a66002c96287d7028a04fc05e844b103211c4569849b08fe44cc2548f011d46431c7fb809100b216cc24fd21503e5126e29c876f08b911c6011800b017a11d4225853908e62b4c238447584460bec6984471817a11c402884bf2302142c3f88123073e4d848a34471866e0f1c97e83928163044c13f80230a721dbc0738865129e4664058845d895203ee780907907ae4252058c0230a7209fc3b780b11e2a12e407d86cd0d8a152a07dc0230a7209fc3b780b1097212f41ab841d074e0a4c4a78f1501f634a41e383a1121e03d4060811b004e01340f083f716e10786828807f1ca103ee330866301ce219418a8969262e1be415b80dd9a1a09d2058c0e710ca253c8cc8f150cc20c54129800b0f1e051409f83a70afa02f4225881900520784254894f10ca11d40ca84cd1e023a8c82d8fc700b6024406e87a1226a1e648e680fb01621814a69427f8226117417f802301ce14e4288827f0eda21dc300873f136e12e430f8f0108e20e0a13fc45d05fe008c07383150e822194149827f0d964eec48e881d0f1632844a681ef0f1220aa13fc45d004606ac13f848f8a22520c63c86c90d860e0c2a5849a84ff039c43282ff0e8214d418a87330c62187c24f86631942185c2e3894d04fe0b94247449f85fe1d0439986310c3e039c4328511039a0a3c24780c1129a1d0c91986b2893732842e387d0892b01cc0ce448fa36e0aa222ec2ff004614e400587750a221db443b86010e7e187c1c184a901ce14e43b6845d1e0211c684a846b87b60f5c86085c120f1117618a80e700164b1409f8145017a112c40c8539097e021c07b444b845232ea213c41127710ffe30a880284c32bac70340cf938628d43a98a10818724fc0d940238186008c05380a3019d074e17e8a68819f033c08981d303262c1c542946483a7044c517885b022614e4505813b05ee146440a8a26819f044c17f88f125b21b2c067830903262bfc27787bd16da22848d240cf944e28c427786888187008c05380a30186033c0e98b070326125451789bd109a0be43d590eb030a061c397872d021a028430186b51996280a0e9c497022624fc5e09465021a064c24a8a2f144e21344168430819f030c05185390366033c08940c38046029c05180c3257a074c0898a8528ca064a0e9c11303a62a1413041d3892a21348758a2d1416112c51740c3814614e40d980c30046113405380a303a60c2422685390eda215425c84a905fe14641c2813703262bfc5348f8109861ee487481170f4a44ac4258f0108be0f5c2a141d38a721db442a81d312f5030e0518539018606ca161ca0b144e1d4c4de40c38146008c05380c30586044c17f84a9062629a4184844d032604dc2618ba30db24ad4a4891848587008c05384a906122bfc874884b0a860fdc59e40c385fe0b0c254811314d2043406184ef144d030e28c853f145a282c513884d080a20b461a86b501862552161ca85022505ae254816a81570e9c055427d89ea1dca119c6530c9628da0a9c3c30a89008e08981530586008c053851f046627ac27a827d16e60be440a8b650612036c7d193db0f6e1234430427d85fe23c40128b7484670c245428b65287213bc09041538586029c0a983ff04fa028c11943ff861214e443b83ff09de181a1ffc02516d9054e1618023014e054c1ff8a85160e1dca1ffc15304f90b0e01180a701460b0c51443d985fe23c21d6c66f0b6e1a72161c2c3145e14e40d98a85144e146c40a82f710b6282a167c4f509de2702161c62b2776054c5138a31093e13bc4ab81530ca628c2140c4f31249098627984ef146904ee54281b28047028c05380232579030e30188a6804704ec01180c30226033c5b883ff16e5030e13080c3193a09f6184827c84c30bf40058a6901860982011c13b00462b243ee8b708047008c184800b150a09f6a3286068243036c9ed40238242147c254816b11be008a0b5c71510960fdc2a1413b945204ec29c800b150a1dbc516946502d6262c5188f51143d04ee17e800b14d2031409d82618c6e3adc498413b8276074e5168281141504ee0058121027605ae1fb8a2c82770314254854310a221ec5168a270c96098434580d30ba6280c4cc8a228047008c5b440df880a04dc25084ef0a3e05c41fb853d0c82212c42682cf21d220cc413845d184d029e0538ae281b317443bd40a7814605ac50980df01b22bec2b7884d21d6029c4ed92c90275029e542885b014d))) (q (ReplayFast.packedGroup 6 0xa2c29c826504f212fc254805105020c3c93581511ea22ad433286f104d500ae04c802b095214e425c8db30016053c011815103660bf4534855d01ca0314289826500ee07840f78317028a068c0ea407781ca01da015c02302a214e400581b305fa29a42ae80c500561dd401180e5001607bc04080f683df12a4501851f11da14fc42690eb283100ae254802302a214e400581b305fa29a42ae80e5018a05ec04c83a703de02040fc899904f212fc30d9119222e0a847518f011cb63fdc8638091005616cc38e80af8f9e02ba0f7c02302a214e400581b305fa29a42ae80e5018a02640f0c53904ca12fc30d85ed216e280c53684ef14e219ec4d98a808097054419b80f701ca012c013409981322a140d4c539001606ca0a8c22901c20e8405b809e8287039412f40998352002c0118151062e026414581e10f2207dc42392091cca01d49b493430eee050a0f0c5390ede0264011854302a1026601181510352002c29c814f03c21dbc18b82ff028a06cc0b98d61018a23a42a58cd704520264605899900ef115403b41e18046054429c81a900161dbc18b85330a2205140d98d61018a07540d180e101ca09a42b941a3818a35840a781a300ce03da0eac17305fe0c5c2a093c505e21b0c114854b1816039413c41a98a72008c0a887750edd06863068d7082a314e43b641458abe15842044143862e0a2c48092ad03ee211c9048229002a5092071c6bf01c504fe3058a8680ef02040fc80768223218c07b40e389e61e048e740dd81ce0c549628145027e206405e844a819b0fa41d5401382c63d02005c1130046039c0f780e302220a2c00980cd0342362c338800b089a0c5424b80dd204e050c1498f81089a431c548845b248241e20a1c85f01ce050c05e844b115a155206ec02301ce07bc07181110342004c0058519089a14e406e84bc81c7075413640dd8a16078420986c508920434a2686d90ac6217c07180cd0356039c6c58315123203740d484db2362028405e820104f2191447689d281bb3e5406e41118016113425481a1002614e425c802301ce25ec0f7828b019a362c338831502220544136829384a645bc15c80f504063a8c368926500060cd4862415181ce466407d41118016113429c84b90342004c254909512f6008c06680e7062a211c0a8813d028602f422580f71d461b4419b800308aa416ca66811083df004c0d080e3004606ac0738d8b0016113429c86f703de51340f084a9097a0a0622a80fa83df113437b85190a7212e425489fd1e0236b46d89095218e14fc42580fb08d60f448a8882900e611647c04151889a2a44920815083c313941e18963136906860d08112834b3dcc22d906483474b9c1728229122a15ea0d0c02301ce002c22685390026008c13f82a90ed5041ea078f7c80ff51340e640138046039c01181070026002c226831500fe21940d4853d04da1bdc0a888550342044c2678315034a11c20d0c44d0a72123a0a8c44d0a7212e4254845c80ff008c0838013001611340ea81a110aa07bc3908f15129e0a4c33086630df21b14089844d0df21ab4669863b083a068c29c8175074e142c2b6890f020215640a8804d088212f41ab828103c201fc3418b3c80ff398403f906283df044c0d0800b089a008c0098539020e0ab424b81ee855b142c0ea86f7289a0c5425e808b0a7a0e4c14c85a50a890a662ed85e103990a0676c8e290f6a40220d0c00b089a14e408384b90952068424a80fa83ab07dc5068143027a08a40ea80268343041c005844d004612a429c84b903dd004e0d5802301ce0a044328107129e008c78a8661001611340d086630e42249c18a8f9504ea0b5c11482992786004c1e6811285330a6421582c88533334c88686f88503008c073811300460c5414081a909b6002c226853d0532041c0d282ad07060b5c1ca448f895212f422ecf8120f2116c8634383862a06940d484db07060b941cac27b222e448c694438387064b845ed438389ce2f6a156c44d0a7212e422e428182260a640118315034a0a0416b827500e24b9c09e80bd089603dc2aa83c70da2010427382aa8503008c005844d020e0a641e681a5062a05d429e82810516050c09e926b0fe202f42739317093603dca6d82ac8503008c005844d0a7a041c14c83cd034a0c544a68cb7070651e498d8027229e0434038827911da133488b92b928f626c40c2843f0f6653341ca889505010f360d2831502ea14e425c84a9079a36cc1458143027a18e405e822901ee15541e386d10082139c1564299820e002c22680230a72215425c84a9089a07be29e80fa820f041c08941a185ca0a2c14c4107804614e43b688b50342008c29c876f0eda041c0f7800b089a008c29c876f0eda041c3c88315070625340d582ff236e21f424741078046039c08345438a220a2c3a593c4820f008c005844d0a721db4432876f0a220bfc18a85430d964eec48e89c7278a1e2c08385408a8714e43b688650ede0bfc18a81ab034a123c1e6828b0e7907560ea93bf03951506172828f0a9609da299c7210e3e1d9a0fdc1fb0bb6086a266c9d1139e10b44e2442788aa41921e6c94d27860e0e17289a485032a344e58a8b0fde2902058c4af26c6109c08d80268017044c011800b01ce14e40d580cd016209fc14082a90ed6146c4f584a928f614fc42687ab030a) (q (ReplayFast.packedGroup 6 0x4642778b170046011c1c28929015614e43b680af162104660058047070a06ac50c892901c502be062815102f6094c0d18bf926be22dc2d082030d6a10fc08c8339009a416c751825d1e02024401b80af03e5045e111830f1082101c111830f1082447c10188d108460922051c12b000209aa011c0a3004503263238af8814f45e434b4023814e008c50c40a7814e009409a84f30046044c02380c9007605140908b310e72045a0a2c0c9026a008c023816b13c200ec2798144822f045c59341458226011c5ba8111028905ae011813509e60486184804702422cba09ac27d004a04d4011804713c104d60128113008e03244948b80824312840904111818a0c92064c04716fe192c1bf83f705c5011e00580470192028c32f8535114a0c64089803b01ce05443e88b1910ca206418a8f948193011c01d80c9008e2c644608b108193032405340df956a1212064c0c914321ff458f40c98222011e0058b1d008e28640648b1f09e6044c0d589dd0a360fdc21690dd131203fc558884d0c062c5c06387ab21d643cc06f88568193011c50c8b1d02d606ac4ee8113023e2ac41fb94b3109a1eac27a94a301421d4c58b81931621011e58e816b0a3e011c58f84f302260fdc21690dd1562213406387ab21d603244ee80ff1312215c87988e1162d037e35a810d2749032618b87210a2603241354047832a2c740b58539008e06ca06bc13501ae0662023c3f72966212c8748b110a3e0c5c0238b190dde1e8c52d40478226031445b811f008e2c440a880df162e0ce44348a5a82d7029c0518023163a05ac50c40c9862e144c0628301107a0324095822322120464990827504da4d2a135c301107a088c5db826a864b46c41d09363095e0c9419b8a5706710f3641e8119128d0eae0b883fe872b01940a6438381e6000a18ac0c115a5030e17c8717026e05bc202811524c64d9c3d490e910661bfc0618c26853b13c45054233882a4ed20f1c2d5294106a6389916b1005064e3c583c6823f031c31b8303221100ee28c8113092e00ec00581a90222078c279853f109a43ac11980c5143204dc54b819327262c4418382c5014e034c396865f04f6047c55242338076125c28c81e309e614fc42690eb03520444005811304662a5c162872d13ba244455242338222044c4dd8b8512220e0a0f1c1a90222002c58f41a98076002c50c92d7164100ee051800b00760b1c588403b8226028c01d81a9092e1464279853f109a43ac42590e30e4e002c29c86d70ed61cbc30186990c8a214c59041a98226028c01d800b03562c7c4ee8ab10c561f9c27a82f511010446089829d022614e40d481b28077039c18a803b0446031c46d81e310921974088827483c308cc0f08a14870728745548a1a81c7038c58e437f95fa2e845bf43438e9e121218fc5ed213d0c161ef80d701aa20a43be84590d4a103a0f1c62f11b6078c06391a685c7131416142dd8e420c5c1498d5308fa0904301863305ba00b487a42cf8a421222164c4f908610b0e294870084bf003412f42ad807e0f1a154c4fb24b90a863138962853b0f642694295891a0dfa0ddc5630375078e42d81e2852702fc23a428182ee11b213fc847151d09c618b88fe84db09c414a426b934204a2134c2fb147909960bb8a6284bf004418f41c18e460702114c2db05c507be3a6800883c308cc50b41d983b23a0c11c8e7883b33f0c412902083ab184c0ec41a9860a23c20d1c30526be187c2b24197861a0c2457e414595fa045c5ab4143a1d2438c52c41178612036c1f98ad881c72fbc59040cf9ef6424c228906e8187065c05cc3dd08bd026635f89e880571c8418b8d5305f6031c04c931f11a9002e015800b0e42008c18b8d53022606a41fe809985f6088c063815108ea09345d48143004d002e089802b05f6008c111930d0a72002c01580c30056008c08980c7263e0bec1118247000218e41268603013214e4454851f09522cfc0718b368133044c011800b0056088c0639103140500ae08984a9019e02e42b7884d21d620b427980990056008c0d48a8503a6043408b81450d7e10c4a548abf11822b220a2c65f05fa05cc2b7884b21d22cdc46092ad16ca08a4613855d01a616aa08bcad112262db205cc099019e00ac01181a905fa2a140e980b909de51944788b6c8173043428f853f10962134419882d01722cfc5c08b6b11822dcc09b90ff0e0628ea05cc10d05fa05cc38f88f125b205145a08b6d0d6a1b0c14e830f12d643fc28b82bb0de22dd204cc0cf00460c3404c84f30ade50fc9ed8adb109a04c406986d921d606a46b08a8503a602e408b802703aa2afc59b86bf11e5026606792d7019e00ac01181a902e60bf454281a309de519459b8b650e3e4b640a2896b061e0a2c36180990a2d068e0e981171ac20c34011943f27b62b6c09880d30db202e401381a303ab0c3c1008a90834709fc59f413b84062a42067c1a9150a033c0058a0b1832289a067c0cf0056002c0118a2f03a6054413f80e50ab9033e067813b0056002c29c81a3068628ba0d1c8771471033e09d800b1462002c167802b07b22634067413b801604ec3a2853910ee28ba09dc51d059e14fc42687ab058500ae015811281331bc48c24077882a2d12015c539001604ec04c802302a2002c29c802b036605cc17e8d61018a29a42ae820101ca) (ReplayFast.packedGroup 6 0x4540318b55094606bc51780df0ea62b3c42d863516fa06a41fa8485236e3cd206fc0df0f5102de0058b79036227c40c08b6b022a018c5aa84a309f606bc51780a101ea07c43d487ad105e062406080b701be100c082842f1e6a0dc46fd40df80162de42968be117022cfc37780de83132dac4f880a103e21ebc40783bd16c106060058b79036227c40d78a2f0a5a018c5aa850308220a5c221810d0d3e062405080f5018a16547cc818116c213fc0c681828303002c5bc82970d3e018c5aa818901ea03142ca8f990142140c2088443021a06c44f881af145e14b4063947b030206363d48be117022f5c59f418980162de434f85030822110c0d7852d00c62d540c683c5078e0e841cf93b7031206a42428251258e45740628041156906360058b790d3e140c2088443036227c40d78a2f0a5a018c5aa8b61031a1d8c5c084ab17c200e43d48693183a03145678b1f17960104046811b0416440a0c6c00b16fa2d845bc85030822110c14b81b113e206bc517852d00c6230c2788afb159e4c7c915824b2212012497c818d261e4c647c7896e8353002c5bc81af145e1b643c78b810ed200946128afb167e034c18786f10dd206e20c4c00b16f214b459688c9167d05260058b790c8a191c4668b80823314a40d440ab8dd63ac2031c00b16f206c400580ab02622de40d78a2f02322df4031811d1701018e0058b790312018c0d78a2f0a5202ac0988119167e05040a486ef17ae0944322833d068e07fc5b087f1017a4a0c8d8815107360cdc07b80d307d606620ffc00b03122de40318b3f0dde09441a3833d17ae0c4c39081af145e02ac09889f102322df41f8839d09e2230c38d8acf15f6034c25a82b129ba2c7a055c00b16f20624031852d0d3e046460387690dde2cfa031c06303fe002c5bc818909621414296855302321da40058b79031212c42828b3f0a5a154c5eb86ef0156121c9cb8419069202f41e241ff80162de40c484b10a5a018c2828553035e28bc5b589f102322df4098811d17022cfc18981890dde2f5c08a84fb023214a4117819b0f6e1eac58f8a7f0ea6061456782f304fd018e00589f116d604545bc8189096204645be8b6100c60fc42528f348347027c19b406382522dac4f8800b094a2de40c484b1023206bc5178b3f16c213ec5be83f11186018c6c28d8321ee2bea0c4c00b16f2068c5b9817b145e149409b818909662dac0ff81b113e22cfc27d8115176605ac36c82c50645068e0bd8a2f03462dca0ffc00b0aa22de20c4c00b16f204845b9811916fa065409b820316d612740c4810d163e058c53f808b1c0e391c0ff83f116c1097622183910487105421941ffa47e01dc07a849902990626005820316d62dcc0c48b790a0606c44f8852f0aa607fc26184ff16c22cfc189824306122bec58f8a7f051601dc5da87a51201090e5b9849d167e04dc0ca8ba30db22c7c95a918500ee33e20ffc5250e4208bc57f87b7163e2cfc3d5828b14fe0c4c0c19485030a022c0508acf05e64cfc61088d303fe4c7c36285f0845f0b141848185045e2cfa101c00b16f206c44f88b730a4a0624297811909f604541018553167e05ac162830924c608be57d87a921d209c453f420380162dcc24989f1026e2df45bc85050a9e2d8410183f11ee5080e08a84fb092610742928195029e01d45d991b70db23cd463686fd045e0b140c24189970205ec5178137023204745be406396c22df41f88acf28f6018c31f80ad1b1a2a1c84685791026107c29b411980162de4090811903122e020dcc40709be09ea0d1d2d7170106260128afb167e05b658f89d514fd0466005811916f214bc0d88763117a27c42a9897115f612c45b5830916e613ec08a816a8233002c5bc85050a12140c5b089f116d605ec517818916e604645c088bd15f60454184816c8313002c5bc818917021d8c0c9cf51167d06260058b790a1227c40bd8a2f0962140c5b584d709aa133c268802517c22bec3d49263163e51ec87b8b3e82f7002c0d78b7882db002c5bc850316d613b40b5c6fd0e06090a0a2c00b03622de209ac1370cb104ae2c986728233002c5bc8119024306bc5174119880a148c38c8171061a132449741138e461c940e641118b2e2ab207fc597042617a2073c0310b0605b2071c501015a4d7444987872526062206ec5251f460e7419f83ed01b645b2064c0c917fe2ff438490d081931ad43818bfd0e1e42d2062c515052a031423b837120a503161be9476815714c41a140a380162bdc34a8a2a80c72df4567860f16c1011e306860b158900ee24882c88047194c064400b8016044c01180a30156039c07182f9018a147407f803b01ba030407b8041055a021c3018063091a129c12f8b24807700ec02340e3808e008c08980ab01ce00ec06e80c101ee0ab43158b1e807700ec58c4047963a011c01180e311b22c42071c0a3018a13d41f28b18808f286405184f5008e038a062c0471641028e05189dc815f438c8748719061a30549de93710e9206e418240aba57a028e0058047070a028c05780a3001602ac58f804716420e1406280230222011c1c28513079a2c42051c00b01562c7c0238b21070a03140118b170942028c088c6d727c6018a051c047070a144c051830f162102ae0058047070a04642778b17015602be24b84a71632044458940ab8016))))) (q (q (q (ReplayFast.packedGroup 6 0x66e039939a83270dac0c9837106b238fa0c9ce3106ca40ea0c6c0230c962bf208ccb5316962bbc08c8a2283070bac4024181844a02d404f83a3178905ee29782df0446089c3ad927e82eb4b2c35f888f105e0aa20b9c5070e6905b61d8882682a340cca08902c82930524a648e2682931ec41ba83691ff9051e0d78188828b11ec37a84ea827b4a049a441399eea056479b4135826a3c3c0b18e08826b05740ac8dfc81973d240ac8f82814709840b481671be1013e02780551ddd025603c870506ca0dc4821400185d20004152405d812a04d40f88181051605b400580630ed6028c02e81a9027a04e40c181ab0292051444490e32062032c429414590ae1fbc35a8c2102f504f60f88095026a002c3b580a302da01740d481810516018c0988159176a05148d2889b03561eac879814880bb236409e805d028904e60d48527027104f600580630356051c3eb814901e643cc08680cc8273127436f8289225622744298dc50197191441a81448147066c04a8135030205b40f889d5014502560f88181051605b4189800b02721dbc0c18f5103521274065819b026e02548c886e70dda05cc15c815100ea022c25e813c82e707dc15b81450c963e2a0a8d33f02f605443ee814482a34dac10a81d709bd04f614590c11f02192c15b814504f24dac03582d725ca137a04ac00b0ede3d440d4849d0306018c04a84b9037236bc35f90c5027a14ec17e817b255a18342fe9361217904f69618148812b06cc14581730a760bf464e8d25255a234c3628094819707c40b681810272002c3b78063035618b40a492c30372217c06584c110ca07c40c0816d0356052409c800b00c61dbc96181b910be18b406584c1129e1bb47a881a9093a0c4c14582b70aaa04f404584bd1fe603ea09ec1490306002c031933f02f6074c306818d0f3e05440b192831cc1032e29a81750e42021456a8123055e032c7a385fb087504e60c081f10272064c189828b02da067c86181ab04fe05240ce874f0d1e4ad409e92c3037208143f881d3031906760f881810516067c6b481a9093a0b1c0a28535035605b486181750272064c189872119422434376821d0be205ec0e9818d07861a5c0ce85e3031212f419f8dbf20ea41dc12b8237041d074e0bd87c30291067e0b681f106260604145819f028a197c13e419f833607c4189818102da0c240e98f5117ae1bbc322868f256a461429480db026207b40cf87bb0fb6099c10f8221156605ea0e9c19b03e205b40c0813903260c4c0d4849d026e066c0d4852510061edc3dc90eb22560a2436c8703256a461442b81fd029247fc29d81d302f630240c64289859e11940c4833d279109f65da88c126d601d416b82eb04f909fe4a78f150b3a08762ef81d7043a4814079886484fb0a2c32f81f7176a211c46082b304f201ac97242718bc6086a136c2fb05e215dc3b880bf040509ae305879e84bf38cc72583591c8108be43f8bbd0cfa1a14864420385aa47220ffc37103fd04ee38f948327762262059c30f0de204ea010c39d09ee0cb41f680208017002c05941ff80162faa0f8c00b1675071e00584008373002c5b341a980162dba0cdc00b1455064e0058b78831b002c5ae418980162d420c1c00b16ed06060058b1a82f7002c565416d801629ea0a4c00b13d905160058af6826b002c5bd4121861a14ac12c889b0f6e1d240cd86d90751037e2a384ea81bb3c9405bcf3706ba3cba055c223280e4422054c7631ea1018e0058b790242002c5bc80a9016e2dcc2568b6b026a06c44f884fb022a018c5aa80ab16fa174c06e876917022cfc06f87a9030629fc58f80a11d6e4fec1458c2115f63e5c96786492406433a06fc0dd170202ac5be8b3f0a56037a09ac00b16f202a405b8b7301562df406e8b81095a2dac56781af036228bc4f8852b0ea62cfc3d480dfa1c630b40b68afa8157002c5bc812100162de405480b716e612b45b5814513e2037c3a98acf10b602aa007c00f001a0a4c07640df81ba2e042938b3f0f5243a47d18afb053e29fa06ec00b16f202a42a880b703262dca05bc00b16f204840318b55067e002c09b80b716fa14940548b7901be2e043b188bd01ba2bec41d87bf1005037e054848d11f604d206ec00b091a2de423286d90dbe2e045d98b3e816f02a409b844d00c62d5419f83f501ba397c1a685c1016e3de206ec00b00c62d541fa80a901be2de2054c06316aa02a45b9833f02f628bc06e8b7d07ea052409b90651cbe3dca06ec00b02f628bc5bc80dd16c222ec5c0830d01522dcc0318b55067e2bfc0a481370f7244ac32c40dd82f628bc0548b7300c62d5419f83ed01ba2bec213814980c612ac5aa40df8aa241c205bc00b16f2192c57d8551029102ae0058b79015212b40318b5516d62d8419683ed114502a60058b790a5a018c5aa81b113e206045b584a3022a02dc0558b61065a3a2479380ad01524f1c06f91b7020a120c7c7848481bf018c5aa8b6b16c20cb425180491f3a071c3e287e520020a241fd90448157002c05b8b79036227c40c08b6b09f606bc517852d00c614141e2839b09c2037c00681890f5243a43288fa317022bec59f80ab0dde45c4240418996d6018c5aa8753159e2c7c42d829316fa2bec1fa864b0585037e0058b790a0a02dc1e2839f074213842968553078e06c44f8818116d6) (q (ReplayFast.packedGroup 6 0x2c03784ad09661a84157800b00de0c0c0f088f5035e1c7c076809b0aa2151c0e041e1855e036c25b800b00de12cc99485e50ad20864181871f002e0e9407885510a8e4c7c0e0c43b0e7d037e0f08137064d01be00582af06060b2c17480df038203b4037824f055e0704005821906061c7c07885510a8e4c7c89b8621074a13ac8de841b0962025604a802a83830abc005830302f202d4112824711ae154439f829b0381037e174824f00164ca415783030e3e0b7c17080df016a026c5d485510a8e1cfc27591bd08361b542588467220617b406d40df85d2093c1e480ed00de086417080db059e037c18d42cf855e12dc00583030e3e14bc3b091370c4223941d2875509d61e3c9b640df8642036c17080df0d86002c99482af096e0b8410c81b10e3e049c3f685ed0bce12c42b482ce865b2da408a89ee81bf002c15780db096e086438f86d5259a1aa41d280de8597154439f424f803e0064076410b89c20e9408582a32599028e09a890b049e028c33b82ca864b02fc19242c38586028a0e8c1d1064b45fc1e44321855e0c0c39f85510015057e79a8f0b02be37e2062c0c5073200aa18ccf5d1ee619f47bf4317805617b4062431587f600aa184d05321160d64839430596422c6436d8a18860303741d78b1d07f62e3a175ca031502202c53b42cb80164ca4163ca2d026e2dc2161c15902c205746fd429f842617b2138c47301b508e62a9873f087e12ea102c2970e661a7a0fdce4702c238120edc1cf03b617b490d80da83bb138420c8bd1004d065619f802a814f32fc0534193811607ea0c4c589031239d411b8e92831308d411c8fa8830f0b948fe4147811609c208fc1af00b9046603992a481b70e4c0c9802a81af0cb401540d588ca131c231402b81b62d5c0158b4f01aa3d4459940d581aa062406d8b5700562d3c25681471446104414f8b550a5e0c144f2825916261edc06b8b431f462bbc59981f90dde465a06bc29f16aa03540c480db16ae00ac5a784ad0a060c144f28b130ec62d4c2088b4b0602512c3e18d710f3e2b0c050810d044100ae0c4811f0a42036c5ab8189166600ac1d3844d060a279414f8b550a0214bc0ca849d026e030c5a680d715de04647d183090ec61edc1028b13132e1eac0868657183a155c0ee8ac281af036c5ab818900560c144f288bd16a613c456180ab162500ae5a5802b01ae1eda06cc8311765035e18289e5053e2d5417c85010f56061408681870142498c5a690eb154622e442b402b831200ac09b811e81ab0a7c18282c280570c1414f82c316960bac0c480db16ae00ac45e81af15de3e8c511402b96961274290829f16aa062406d8b570a5e256418289e516a6051c51181e515fe309c06b8b1315de0b2c18380d500562b0c3f7860d111222446b8879f10f600cc0878355058e20cc290846508c20f841a083d707ba102c34385f301b10bae0c4829f16aa036c5ab830513ca22ec5a98b13028e288c0f28aef00562b0c3068d710f3e0284086923e853f2c4c0c480db16ae1abc1898b32823f06bc51140db9666062418289e5028e288c06d8b55023e2d3c09082c2823f051c96b8a2281b7051c51182eb0312036c3b28b53023e0c545a5411f8312036c3b28b530a5a051c511830d060a27943239327004a439c6da889b15de034c09887ab061e047c5618753169a12b4208896f26321d4437886e9244a137c13a40db831214b418289e5062e12b45a6829f11562b0c3a987a9028e036c511429f8312051c511852d062e12b45a68507060a279418c8a9315861d4c3d480dba1d2305414f80db15dd0a7e0a38a230a560a7c539431996962d4c18ac14714460c3418289e511861c2c2788aef01a60c5218bc1890a0e154a18ac01b15850c160d8818886032d2c3058b5485e318bc34e42eba5ae2d3a171c4d1297d037617180dc85d306bc00542e385c63cc41ac8f2885c70d8c17141a983523dd47b1835d1ed50b8e1b78f2285bb0ee41db8f24859f0e9420d80de858f1b642a88758858727945a692c316a90ae634290cc83bb18a40ee86cd25b507e63a7944d0a9506063b2858e827f01bc95240ab864200ac16e831705261c846a9824122aa19841f3822304ea0bec0c0826d03f227241498721062e354c120822304ea0b7401582fb06420604136829503f2455405580a10572140416188e30f5e203c09f8a70858700ac1118721062e0b7417d83210526354c120818104da09d40fc8a7485730b74031426d91ea09b204ec09d05e106a60d4836f06c63d8211fc23f16910ade2b195008567225c13b422b84ea08ac13c42b1a05219d481542af8a0e002a156c2ad055e292c54c42af8c1a182c52142ad96be29243098aa6852b0c3c9974289861e0fe213fc3b523d648c40e3427d8b5e49d2133cc2f13b9025604a87051c720d6472242618bb22fca05bc139016e3c940ac8f62816f0d741b780b702b23daa0e0c73f226e070453042578c62260a110c2fb0496103412340af8a5602ba10fc4ff0c160be432a421d8bce10f42f6420f9f0639740ab8f48840b2d3c4f28525026e4d9a0f8c635240d07b672883d71bdd075e3c79302831b036c4ed4023831a008c5bf41d3940629440128a808373132c15f41b380ea486a0c9c19306d6159c19d41ab826e27aa0d4cf751eda0d647b2419f939229dc0ced2c300c5) (ReplayFast.packedGroup 6 0x2e6c3298c0e80374c7c1c685ed053e02140408247041603a4132843b0975005e00a800f06060abc00585510e7e22ac89b86330c42151c07a931f035e1c7c011812f003612b425986c1087610fc8d7802b03ea0e9400b801f029a0afc037401b804600540078303055e002c2a8873f226e18cc07a932900360cac4d4817b253e091c36a81cf14cd006e0118303055e002c00a85510e7e44dc00780f301ea4ca48b4866b273a088c00d910314cd008e18182af001600542a8873f115644dc3198547001e03d498f81b10e3e008c123820301d2060c21d91bd0daa025c04381050549025e18182af001600542a8873f226e18cc2a3800f01ea4c7c38f88ab0046091c074843b237a1b544c0818301e612ec23384690b96019c5fd81dc804700540078303055e002c2a8873f226e1884455854703624ca438f80430046025c34f82650f92026c0349171011a073c9ce409b80560c040ed85d30195025e04b800b004600ac00a8303055e154439f86b5035e12ec42a8304812f008c0158303055e002c00a8551115644dc31986210a8e06bc19587550f1e075c11c814f00df02dc0d483fb047d008e005800f0116008c1958a668047002c007808b00dd005610c800b0046152400780f301ea06bc99482af0e3e005404b8085010207740c19103163a2c4400d810a812f002c499800f00df03cc0d7806e802b002c0d7800f01e624cc00a806f80de299a00ac0150016008c2a4800f01e603d40d89329055e08c438f8085011600ac8d7809b0956025c5af8b69065a0b3204bc4ab0ba60fd480a908b0422084c04b409b825204140c1910280df006c0e94015801e026c020801501ea008c005854900de4ca405180bf044a440c53e40bf804e020453e40a3801e026c02080150d9603d4011800b0a9201bc0799329298a2f4419b8027005646bc04084ab0ba617b4184409b802a1b2c2234015801e03d4011800b0a9201bc49981af03624ca418193e1002a111c3638733049609340f48081041501be98f82af06061c7c00f84150411008e005800f055e154c2968023011600ac8d794cc8047002c15785530a5a24cc0d7806f0045024e5ba9349145101be42a8a5a80470bac53c4015817e0214043804300ea091c01591af0bda0c9411180dd035219ac0ad80df0621003e0059329055e0c0c0078933035e031425b80930136005422389cd0886239c1718733004603c40e880a28047024c00582af001e0054221844705c61ccc36588e7139a008c0d7932901ee0ccc09a825d00e600ac0a486f300de1a0c58e41358432024c005800f002a111c36589cd265206bc49981348147002c99487a5048219ac05141038d82322a04dc21d01890056081809b0126002c157800f035e24cc10c9329026a4eec36584410826260421e8014826b296c5888b1d0216088c9c081f7061e0aca085cae31432230c58a41038136008c04982af001e031425b800b265214b414b8411040a4c644b786cb0d824abc88e8299069223d49da80ed163a1a0c33e8f8502c242e2076cbbf02d205747ae40238046026c00780e183f605a45e9409b8136024c10c82af00160c0c38f852d052e104410286cb030603f4126409b8126002c00781af03624ca418191ff00ea053c03986d307221b2c14581db054d008e04982af001e031425b800b035e24cc99489cd0886239c17180e504ba1e940a7802b258e3e6400d802308ad024e157800f018a12dc00581b12652026c2dd85e70bca024c9cd924100e64f1c99f80e101cb2eac0af815b02ca3812070c093001e026c15780c5096e002c99485bb0bca4e6c039888b03624f1c0de80f72482179c58e8683042a091409a4093801e0abc06284b700164ca404d85bb0bca179c0d7893304320c0c38f852d0692154c04980e101ca0994310897d04d24b32072c8f50666052c07b81d10482082c18d91030d610386007800b055e14b42a980c5096e4ca404d85bb0bca0d242f381af043206c4181812901c20ccc09381d101ed0386005852d055e1c7c1328103044e3b0a049c00f00160abc2968553018a12dc994809b0b7617941a485e7043206c438f809304ca257c14882271d8604a2049c00f00160abc29685532652031425b85e7035e0c0c19981df01ee07445e187330125026e00783910056002c0d8809b0252099c379409b855e003c1c8800b018a12dc99480150bc9025e0048ef120ca3f9ca779044802b0c5c00a933e80df0e44015825f02ca4154846835920e9003e005800f055e0c0c2a8913701ee091405f873f0c0600b42a3871f012e10ec0d884eb020a18cc8de86d50c4207347db8015054a0a341738467164500562e485bd01b5003e00780ed013601bc07288f501c2088c10c82af00160c0c05f8293175244242a8862114aa1cfa007c06f01ca03840138281162201bc07280e1004e0a0400780ed11ea002c1818223023e0864157871f0aee1614139801504ca053c2a880cc802b01bc140809b01c2088c08f821900164ca418185610ad218844be824918d6042c0e7814f0bce09c2007c0ed013601bc07288f501c2088c08f8219001606c415783030e3e04a40078585004e005408284eb074a17dc4be810b049103b62a3800a813701bc07280e10016086499482af095a12cc22a80db096e17942b483a50a8e23d4157800b06061c7c21d82ca80df))) (q (ReplayFast.packedGroup 6 0x9ea10dc22307020a5447a4049842a086c0249378854f10642c641138bba1a4c348822d0225096e12d815684bb452c12e429f840a07a406f8e2a852317b4051911c84b7081406f8e36847714141c6855301ea136c89d420384221aaa04ec29f01463e6204dc09d0135035e52180d71489014e02990bb157100be01789d8835f0ee40d4c23b1589055e0ab904c8147028c2f081a9244a08440f081af0393154402e41a9835e165c05180090b2616542ef85e10abe072482490a31fd600f496087c10cda0a4441b8fbb1c963bd492f81a90406096a148c0a30b2607242ca90a30b2e0024824803d25821f043368feb0bbe41a40308c0d052211bc15841c98392177c2f0855f054e20dc56b41a98352393492f823d2152300484742a78b2e028c00485930b2a0ae43e6917d054e3ffa15cc0a305233f447de900a839315f40518597001208dc0e487c50fca1f04336855f0bc2085441b85df05222974142867720d630347f642919a32094c14141af8b2e028c00485930b2a177c2f0855f0522085441b90a720a23fbc80f9071054e08dc03087c1119619b40d790aa8563094c68c90a08523028c2f08211244a0a4482842a7807a1e4c960901d046e428a101c74f222d07860f090451c5a080c81b41e1854e08f40f09064854f38ec0ee8e46835f30341298d1882af393c11e90908147164c2ca85df0bc20c840518b5f035e017406f83b303b6055c06b832500ba0a1c14b8b68835f0ac419085df0bc2028c5af81af06220a9c07a82b8854f03d415343118b26086401c42a780ba0c9c18841af8bc2017415881af0422154416641af85620c842ef85e101462d7c02e85970b26085407a8551054e06ba158c3210bbe17840518b5f00ba164c2ca8317050e0a5c2f7832b01ea1544158432b81ea00e218bc5e10bbe2c12188c32b00b906be81e906303d2154482a4157a0ea154484240a38bbe0c842c985970b2a17842af815700ba0f1c1d380f101ea0c4406f81af03b60c5c71482cd1c2a37bc91280a31c3d0c5e07a80f1062e15446f68e111c7a028c196d2251c390c4602e83c701ea0c4471c832b8aa20864717431180ba0f1c07a8311064f07ec10282cd0aa240e2188c05d069a45c414b818b05562c720abc59300ba0f1c2ca85e10abe03d4188834d22e24b1c14b818b064a3d9c79581571c650c9606f820b1cc2154472a43218bc2089a18bc55101ea09a2188c31103b607ec7194311a07a082c72043098d3604fc06d430581164f32181d0e3012506360c689bc8603018c4f382f7a5862d6209ec13d0ea50ba68288e510472427a06cc76301b10b86871910e85bb1ad40af42db844e19c48558327032a41c40e094af213d0b3616682cf83b607ec71c42cd9c8a082c821409d813a13aa165c56b0abe168c05b42c98b161644824417596fa2da40ba8b7083ab2b1c0ba8ac8808f018c0238acd0c1a07545af42b98572416c84a820b1cb50ae615c9051040a38e215cc0df047a3942159d09520b6082c10481db1cb642dc78990788563418c153c3b71d150a7e34885ec84d309a480090150416389a14dc5df18a90a4672881e120e10a3634182b8834b1a0c0d740cf819e0694229844f1ed50a0634980c484ff3bcc1178edc84fb0f2c0af42738aae195c4cb42719f7e036a134c269040a037c71042699c4a08f47ff4265801e207a12fd1b300f9062e0c593c6848f4b0c51341e785160bec98f82230526469c18781e7048d00ee08a803a828f07dc0a3425d9786095a127c2f905ee275a03fc4cb00fd09363538736849307d40ef904c83b307bc0ec81e90311091617d824c8483090449d41c786ae071a11fc357239901f61ab8344805701f4015423d86ea00aa11cc377005508be1b9802a844f0fd4015421d87da00aa10cc4ab0055082e1b8802a84130dbc015407b80f600aa102c37b0055080e1b4802a83ff0d9c01541fb86ca00aa0fac363005507a61b0802a83c30d7c01541df86ba00aa0eec35b0055076e1ac802a83af0df401541d186f200aa0e0c5d300550076248801c83070bb40c141bd8a520eaa0ddc36f04fd06be01881fe8207143408141a980b209f2095c68d025504462de811082f715c40dd4173855e18420b2c2af0ba9002e527800a80030b6c000415f82e6002a0adc2af2905052629183ce826b140431e4113822615b2097c7631329049679c82dd1cd9042e8d794af0189006600c823c81d3059c01c40df86da00aa06ec3c9049e049a05fd225042d02de89b89750e75028e11b858b04aa0a143f187e110de19b42ad409b8bfe13aa00ec01d05921afc27c82c5105e223c396409782824a6a037cbc30dd246f49cb83a11569008e1178bbd05622ef433c867f205d00862db85070aa225442a384b30bca1a3439d894b086a4ed200dc0850102009a00bc01f02490046008801901190056259843f005646bc06e400f801e002c99482af06061c7c07a80150aa2151c89b88ab0e7e188400d80170042215458e4021801600542a888ab26521c7c18182af001e03d42a3873f226e188400d8017036200841238023005612ec1328faf14fa02040e78301273a45c2010c71f06060abc0059329001e03d400a85470aa222ac39f91370c42006c00b86b50c064c7c0bd80210047022c53e40218306100c111866b01d22d7c246802b0976119c01083ed1612) (q (ReplayFast.packedGroup 6 0x3b6a015c027018a00ac02080df03a203cc77040418056031401380f304fd00ae06280271206031401380f31df6082476f40278082009c0ff8069005608641ed8cbf2162082482b402780823c4c0158219004e0f5c81c4027853e010401380a701fe00ac10c81db054e00fc47e40a78056086406985bb0b6e0712015c219017600ac2dd85b707ce4192015c0bb043240548228027008200ac07f800901ae029c83240d781763c4c02040bb808207fc41b85c52139029e30294ee8083034c0208027018a07842dd80f7014e0ff40c59178814f0314a5781e080830b0c06292c703c100e601380c503c203dc01c80e10b760d4c1fe924c807303140f092c701c900ae013802b0072029c05d80df03a207a47ee8fd70b760a1c1fe81b10082059c78b4041808246dc0b08f548177009c0538fd9045e07747f48fdf0b760a1c1fe81b102ce3c6402091b702c23d5a053c0a71fb208f470d40a781be081470b4039807248940ff4039804e16f418b402b80562bb401580390412029c9128ff0814f00ac01c820b1e260cb201fc591046a0fe201cc02b244a3f6a015c02703fe07840538fdb1f3616f4108802b0bd20d4401f8bdf078e00e40ec8ac4814f02ec0f081ff004e076c7f08f9b0b7a084401585e906a200fc020859517be0f1c0c480a6817707840ff8027208a3f9c7cd85bd042200ac15385e906a200fc020874d0b2a2f7c1e380a7888e035a04ecedf1dd6076c7784027804e03d40538219013a0aca03dc07b0266127a03dc1b706aa1f4c0f9402b80ce39da013c02b004e078412d94ae80570864013834503f602ec07a836f03c20dd42dd86930d222e342a28325244a4b1c242802b04c21a9c03d81568057086401381fb01e202ec1b783750d2203d40f08693244a3b44192826910b619c466d802b07fd02ee07a81e1295e009a053c02703f6029c07b825b050d029e01380f303c2096c4bf405984aa016433880a7001208d43ef87cb20921a3482540a784aa2fd410980430462486c1428f6320461f82013c0c503fe01a401380a7197e02ec34d402783fe031403480f506fa0f0c41b810b1ff2138426d83a1090a0f941a29153179e0404013425b9e26100410c86910176096c2dd8157244a0c9403dc2690812101c7ed8e2f20ae01ec1ed83d31dbe03c4744440981c21c0c23f9092880f082c72b83db1f7637b2015c02b0fbd0c9682a83252119100610c82b284b7060412d880d0b2a0dbc36786a9258e1212015c02b007a38ba1ffc0091d820f6c7e2425b8b7606c4a5782970b2a17ac9128f1322f2096c10a43fda59e0a5a1fdd081210e19ec809425b84b60a5c151801887ef01d416143ad9ed2076c7be42db862e16f42db8279075a22cc16d8af887e701e49fb81d7041d008e011827911662be21a7c385069d092612483f30412076c83f43f3a08207d482e43df9ffe400c0fa8ffc87bb402c0ef8ffe8493426c124906c842f19e4342900681933cbc0ef8f24817702ec1ef83f281770fdc1ee81c9018a032439983dd06ae0d6c0e49225106e3fe47cb80bb0822096c911944b042e536a1fbc3dd03920fda1fcc3b5119d03261ee81c9018a3fe406443f7a35e03121eec357039216ec2c98693259e0f7478994af052e45e4963800d058612140d8810487e707240ff409d839207840e481ff07e603cc0e4809d03890fce07981c920ca3bc40ff809d07cf0f8484743df8d26099418b43dd8d264472074c0e9024907fe0ff83dc853f0f9c1ef41fb868a0f1c1e2869309b60d720d9c11f036507860f0829f03c207ec71781db1c7907ee0f081fb041640e20ffc3f303a207fa1f9c3f303d2037c81d43f387e6411a1fac0571ec50fce0ee906683ff0f740ff822f206d0fb69da822c87d70d140bc910684b710441e4415782ae096c72c820b20b10fa61b7941c87cf0f9c0f480df1ff90f9e80581dd1ffd0f962e28f9701910f7e806901503b640021eec3dd208a40e40fa905287bb0f7483281df21150f760ed820920e50a9e00481db1f490176153805c847708ec02e43d9908601721e8d13900b90f3e954805c81b3036402e40a981520172192c32500b90f36a61805c84e709cc02e43cb8b1a01721e4cfcb00b90086010805c878744ec02e43bd9d5601721d9c44500b90ec62ab805c825f04bc02e4015802a0172171c2e300b906060c0805c83e307c402e4121824201721d7c8a300b90eb64ca805c84b3096402e43ab92fa01721d4c96f00b90e964b8805c873749fc02e4399917a01721c9c8bb00b90e1634f805c84a3094402e437f8df601721bec61900b90a5e14b805c86f724cc02e4379a98201721bbd4bb00b90dd65d8805c86e72ecc02e4371a65201721b7c52d00b90db6256805c86d712cc02e4369896201721b3c50300b90d963b2805c86c71d8c02e43618a5e01721afc76100b90d762a9805c86b7153c02e43598a9a01721abc54900b90d36284805c868b141402e4227844e08745af426584ca168a1a1c05d132e17d42ab428da6de1d520a8c151051a1a0484f43418a8e017219fcc1b23b600ba19dc05d0a0a16dc47285450cd10ce6436805c836306c402e4333a2de05a4a6a432b944a182c51643279ec63dac0ef8f7484ef09dc09f8274864326b402e43178bda028c2f243118c0617e401692ac85730aac953897885630eb434c427b9a1a) (ReplayFast.packedGroup 6 0x49c4157800502b6059417f83d10d96462c2fd808b008a07240d8835705ce0a941988391027e03da022c3d10392056c15183d1055e047c161839106ae04ec0bb8432800b16dc18b800f24e2041408f800502fa165c0888ea703d601241fb4005801e49c42db8005062d005e022801701a100161578105023e0dec38f8a5b163a2c44045821503ee493c0fe837f110a17ec0d881a3034e078c16180ed01c20eac3418439000a13aa0d3c075029a15d411941a3855e04a496682c30756053416c81092769061e0208338830b26e45048a070f8628020bfd0e921c62bfc9b88b748273018c4de8d7102670cac0314125873a14a41f189f51035048e07a80f30345037607a808704820cda054c0dd0152046e2f18a5a815302a41b480dd02360d8c092808b060a2174091412581ba296a054c3630d36196c06e8cb101522c4206ec11f01ba049404581330116178c1cc8bc701b504ce1b18361053609ca092c0dd06d2046c1cc8363036204942af85dd054216642cd86290266081c09c82b919a504e6a40839a82671a6c06d8123025f5274952412586c60d841398a6682470c2407b40dd86c60d8408d80dd0c5209cc30e81250f1e048c327412586c60d8408d80dd0c5209cc097868d018a022c53340dd86c60d841ae834d07260dec08d8603074a0e6408f812502660e641b18361074a046c1c9835d023e0dec916834d09da180c06e947b030a1ecc44a862500c503762528063031a02647a280dd1dfd04ce51389e902721e7c56e4125872604340998a27245a0e640928ac702732d642878af2826704341c9922d022a04961b183610556278c2cd827282370d8c1b0811b0bba09cc091c5e314cd046e1b1869c81b316f45ef85ea819309f41e840ada0e242041049042814b082c1048e5c811b38e40eb905e80f73df41048f8280cf0eb47b8405997c6391a02bc3670236239a026c36b06f1008e1b7836906b900560e480150392015c0ed8209210100561d78123213d00361b5808d014a0724011800d0786138403d804d00ce023c47b836d002a08341c183a7083a16a402bc3af208607d482f404d86d602340528a6700f603cc1b681b3001a008c1e1839f039202b402680d903720c4c68c818704e901361b5836d0392023403d80f3014a02b453381b3001a008c1e1839f009a19bc2df82be809b0db403d800d00460724052836b036603cc0468a67015a049417886d1070619c402b82530cba0a2493294e70492023c02680c900ae016419a8ea4819303240f941258cd6225c14440ad84f21a6c4598af903820fec84f81db20bd029603d80f306d60db40068023078e072408f83410bda164c34685eb0b0216f43aa8279140622cc57e92d715e901ee03d808d804607241b6836b0d42076407b402386da0dac0468bf101e20724a5780a5015a3efc01140ad811a0dac0e4836d06820034a57834f00e6014407a8603078200b40bf93f7041e0fcc053c2091c7102967df869a811b03d403dc1c90051015e02b80a680b308240fa904280af0f7c0ed8209201d00361b5800d043a29d201ac0350266010e1db81a8806b39f40ed8e7e801b07240ee800d06d60db410294af03920034014c36b012900361b5836d03ba07240d380f501e606cc00881b1006a0234047802900860e0c0da800d0c9a07bc1648ac513ae04948e387c11d3a02b402b8ee900be3aca02bc0a507ea0ee405280571eed0036006836b06da06cc01a808f027201642c986aa80b30dac01a808d06da07740e481a701ea03cc0d9800d14b6215402c8ef320ce016c0f9901680b30dac2c985eb17f64f4201ac1dd03920db41b5806700f6069c07a80f30d3a1a642db85eb0b2e2f7c1c181ef158a50cc0db8e871dba3f6401a8058836f06dc0d78e8d1cce53bc73d41b7a0d23bd4a778fea80f7019c026836b06da07740e481a701ea03cc0d9800d036e405c7ad8ed51d023ffc7e8900b0d1a024401b85b5038601ea0dbc00d06d60db40d980f301ea07740e481a7009a019c0f985930d1a17ac0e185a11fde0ebc7be8ef91d3a02440db41f39eea3bcc74c904720ce3fa42da809104aa06de01b807a834f01a40db400d94b617340ee81c90d360dac1b68219036607cc006808d00d20ebc091c1df20e1032674e8859034d00360068123036e05640644219839207742e6836d06d60816138869a83e70dac661832683bb0dac53e81c106d607740e4831e83d3003c03141dd86d629f418a8a7483b301a41a741d1855e0d944a841b7850e477434d4157820a07242dd83170d323c1407b8f91233a0332099d01103b64012085c4bb020b0414099810b163a07240ab8e290d0639420abc36b036204a40e481570d06004a0abc36b036204a40e481631e4104ce1b58133036204a2099c1c9020a39840b18f4c821707249518a5a820b022c52d40ff8d0a06ea072ccdb078d02b60da810f015a02941aa87c7238d037e13a82b081af1a6418b40bb82ce3cfa053c3dd202d0276955830f0455011e03180470f3d01062088104807301cc161402b823e2862013c0390056009c02080f31e260272020c039004e010476f8ef1041637b2020c02b24ee078201cc02b0082029c2dd80bb1f7600e205dc02b1e26029e020802703c203cc77481dd1db90106015802701be081402081e124ee37a2020c1e901be00ac01380f31e26)))) (q (q (ReplayFast.packedGroup 6 0x427c81690cf0cfa2cf2010c051004e000c16082bf00421c1c85740218412085c59e401b800600d402880691986006c04781070196082410b8a7c8037000c01a80be8023520413d400d869e0082001c0510022006c03680f3042603d40018015001a0a4416d4015a08641c48098eef007e3a52008c05100620e140d88015015a404c8389043004e03d40798e951dde0ed40ac8f33063a2f547f280110f3a084c7d84015804e014400a80f501e60104015868d078e01140298211041a03640218e9d20a206bc004402b80560ca477c40538d3216dc0298597042617aa029c045078e092c0218ef91fde002480f88ef20a1010e0ed80431f41010602880f5004e00541ac836f036217b414880850916138402083c5044e041a028c05100a608e40eb905080a7029c728405180a6394472e805500a6397472882cf1c8a52bc0298e51059e39147dd80531cba0c5c028868d1cc639441ed8dee80a3014c72e80671ca2009c1678e4517ca014403d80d706b24bca06bc05301ae397203dce51062e0b3c72291fb0d31019e0298e51059a014c72e83171ca245e4a578fbb070a37bc1ed8e630d1a0f1c0c580cc80ab16dc2dd8e6307aa3912029c15d00633df47b4807b01de0e9c033823b1c1600c402985e306660e1c7b8805507aa0cfc4ec8f8b1ea61e34088866d1eb23034129833a80a7019c7af807b01de08ec70581a51f12055c03d80ef00ce08ec70580311ebe051c1ea805302963dc2033c07b0416019c7898e0a80f704ac073807a82573e0c73980ff1ebd039e0a98f8280f703d403d8f831c16039c01883a7238248c40e340ef81ce3d7c077802701ea39cc095838b01fe3e0a095c0e701e63ad41eb8f7081df039c077807b1e26019a077cf5f07120e347b88f8307ae1a1475a81bb01de39ca073ce0b04163d7c0d28f8906660da409580e682af4adc7c540e79c163e0c06d80e7029504ae1c38f7107aa3e2c002812a82a71a147af414ba4823d620a4c3bb2779051e1b7836906e904ee26c82a8809317d4024411786ce02f41e092288137286409b8b18807706ac4de401b802a07fa006c00d067a006c04a400d81e6003200dc1c9004d0036013833d002a008401380f5001a084401d868d078e006a01dc19504f200ac0e18af48057076c1ea83d71dc90076013801d036206041b88365015228c45058a29137a0bd436f849d212a00ac513800b143100ae0b7840524c613ec9c48148803b018c04d8a25036226f400e87c31415007600e8a29036226f401380a9146200ec50f830b1426018c1238223052a23d41c2802b052643dc04b8228803b018c04d8a25004e02a4518803b143e0c2c50982c5003a289c50c81b1137a051c3e18a0b05f6167c08b409b8136018a00ec71102b2007204dc1b1013626f201dc063036226f401d809ba586199c513403b80c600ec51481b1137a052c4498787048e28941b781b1137a018c01380a906ce0e14208802b28ae43cc47182fb021a02841d9931f0d8a04ec349868f08460d1c1cb83cb0672020c079888d0de209e4000915f0636026a09dc41106de0d9c09d414b807628a40d889bd00c64b2442b8a270d6a0a5a01dc0630e2e009c0548a310a464c9444d87ab105a43ac0d889bd02de140401d82f91546238c5138367026a22fc201816d1449045e0f38223016a0a5447a81168277060c122412d825a03da093c3612885046e145938728ce0bf4093410b85f22df2076c545076101b603680268103175c2ee808081bf0cbc59c40d1a5ae2db2064c9eb13e6202c4de40b7849e018a04fc593297902061a281cd02a6179a036c00d097501ae1c881e08093166412640358b760c5a014cc1703f1008625d8026803700841b594af00360084006836b0d220014095802902fa084407a80f30006092c0228035008641440db901e80370124010800d01460d041b58691000a04ac94d806b050e020410980f501e6000c00d864d04e62afc0f78189006a076c1eb8ee2806b07bc11b803480d70084006836b0d2206c40148bf11e0a436c99f8a88803700341a086910102084410980f501e6006c044806b03960aac04f86c50bf60982035c367086e10fc1f694811a1a037a024c00502561a44010836b233a02547e780f501e6000c125804500863a740d790508087010c74581db1d290116853908503b6418a010c04900424a6c348836706ba136c01385e3015216dc533828b0666048c02682df24ca0af2010c0490d220d9c1ae84dd004e178c05481b1023e01d40a7802100d64a9c8ff80f7293a01b408f81d280430b8c1e440058b6e0abc0079271000a1a44064913705b201140108048808b01140079271000a1a442db80c90216012608d8026808b003c93882af000a1a4489b82d305aa0f3c2db80c903a2008c0c083850bd602dc35380451986055a022c09504220aec588401795a227cc5bf84f116c500162db8317001e49c4002808b2316056c52d40058b6e0c5c002836906f60dbc0d882af0e3e4ae400b83910cca0d242fd818f14d64ed420884791af20b0a00bc0450b6e0c5c0028369023e0dec0078215002e1fac07b401786d206c400b82c324a6527490892870295011615785b7062e00141b4811f06f60dbc0d8800f24e21c7c0ad816505fe1b2c8c585fb042a29ac3f580f7293a0cc475c814b058500162db8317001e) (q (ReplayFast.packedGroup 6 0x4c1b583690012464c1e380a10035004e0018009023e00440e4810507a20dac1b48345036227bc009819f019205444f180a301d9004e0d889e88023000c1e380f500d6004c00c8010803706c405b806303aa06840ba401986ee0d142a28003078e03d421e801902ca002400d8769018a0a6400980c1077a13a45ed81b100de0fa40bd91b70d6a06c4013806301d6278a013c90b167a058c0b38e550d06016200dc3450a8a000c1e380f5087a00640b280130362067a00cc01300060f1c07a806b036204a400c8a67003600e49cd401b80060d244af80bc8033000c1e380f5018a464c0609379077a13a45ed83450a8a0a6400c806f1621006603592410429004e00183c701ea031421e8b8d068a151400481b107b2454c8c58013053100260d8800300120dac1e394bd07b206fc06285e30102004e36286a701fa00641d4939a8013000c1e391930ce20e9c00481c90d321a7415092a30b6e03949178001038e208c3ca800101e2000c01f804f005e0b4476640098012000c1e380f500d600469cd819b03160b0a004c003078e030407a83bd09d22f6c1a28369018a178c040806f14cd0006020802700560384004801b01e603d4000816100be000c7f38ef11d2e00442da8091110d000602080270056002400980370002006c0018eb31eae016c1f085b50e3a3de43e987ff00fa1134067874f013a49ba013c009002600dc00080410036009c01e80030106010c80a8fe71e6a16d4030811f01e603d47788e970e3a095404880330fa60d2c3ff80f927ea01f2021c00302ce3c7478c85b500c2047c0798ead07c21c7479d87d30ffe01f4226844f029e02ec3a782b5045649ba01ec11f0202000c0438083011647c48ff81b10da646dc0c3828b0dde1da400783be804f002400980410036391c4418e1a801301040018917008a01c402185bd0082004c013801b12564a2c7ca811f00a201d4a48892300b200241298053202a411401e886b0fc6181414140538176113c53c405180824a440a0806b00930374001404580860004020800301c2022c041808705de24ac08f80530092014494a83cd00ba06c408d804480a70384079842480a3000c02080e1011600040248a79252a164c04f82b706f606c41568185026e3dda024c487019e29e2022c1290afe3cd40b08f0a8087000c020838e80573d6c0b09014802316d412f4001808201ac0008003000e022c0418087023e06c407a80f300220e5408492a706ca01040158693079207ec07483008023000c0548013004e299c52d8043008a00443cd81d2808b296c14591fd03a5004615b87f30b8e2a74932801080870104348898e8003000c04580010086299a000c003000e0d6c1ab811f0082004c013804504a210440008337009247c2000c41106ca02a400f810102824d8c0aa800102890116001808b008a05045334045823e000c0208013004e0cdc8f880450672012637486f100920e8c5a381cc8093000c003835b06ae13ac1768122808b000c0d88087236e022c003836509c2105c09182e505ae351452d40438006001c1ad83570082004c013805d0796121c19b84e10de2044c1c740418026072401bc0071ca1009e001817902ee0cdc5e4401382ba01e4035801300430724018401380060dac1b4811f0362072403a91b70025006e010801b1c7605a48324021839241c200dc007039200ac001808b000e009c0c88021003641aa013d0650e1e41b2010c5950006001c045819120ca009c01085b9255e246c353869300ae07341168336804300848324027901a0086384906e8037000c045800720160d9439990690cee29f2001c0270036009c0e48003006e52bc010403785d202940464003804e07240108473000500d600d80f68043009c0e480070129006e0e48006802b02d4136400d8132018a003c007004e00340038015212a533c00a8007212a06c408f8027010e014200ac007004e021c0d8811f0042010407a801502ce006a015c38f004d00560228f20801b0e2c01a4007802a010c006838d002a427c8288d9f1b3a00dc1b480870106022c08f80f506b20d040a68e9d003e042400383b909d60e9c9c590a6802b03d400a800d071a03cc015403781e600da022cf2d1e9203fc7384037802a00c402f800d071a021c041808b01ea0224015909f20a23be474e85a7000e0e9c1dc90a7006e200403e83e108b642ac85780490e1a42b201bd09f203e1f543bf921725ea3fbc004859b153a170c34d8264800f024401b8583203e08fc3fa87f922861dfc00386e325ea08c48538789001100ae1eb8f031db239a407f8ee6802b00341c4838d20e2404c821908101fe00aa006c003001a011402981db015a3f3c7d880f301ea0052029c003001a01140798907208501168288003001a41c480f805303be427c7e7800901ea3a74021907103be427c11a83b929de01147f785930405003603284730019014e001907103be427c7e780090b22536480f8235119e010e0798ef8806b009c07980870362047c07d80350082010a028c16700823d02021c1671e82269c7994041a54e0e148db403f81ea03c40f68e44806b0584018402180420e3c001402b81ea3a52010c00300620e2c07a81610037425482d90b7204e03fc751400380a2000c661801b1e261a6a00dc0510006009c66182c1006a006c10682bf0042) (ReplayFast.packedGroup 6 0x84003c003000e00a40118b7106d20dec031802b25862da2015c0290046001c0018b7106d20dec085806300220d9c208813501c61edc5668b1d1f4602ac57c4029800e0d8400880090362000c5ad836906f6018c1808b15002609643db8fa315e22cd40558bd7008e04340144023800e0044001852909e20e7400d8ac906d20dec03192c300322b1a00dc39d0022230c294800f00c60064007806303624b0c1358af30156099a00cc2f90e2e13fc008817100060d9c1b58c5704d62224086915b1051001e00481b1000e0d5c0e4801b00321da40078017004600ac016c0110a56191c9a490e7073a0fc444f8039140900ae008800916b204f45624023802200240d8800f002e14ac323811d2692439c0128131113e034c01c92230f0a00745788b35061e08ac0fb8a74803b0e744d7401b800e07241ab801100122d7c5b88b7f09fe0e7432887a9183a2b34007806302422ee45b440078006001c5b88023070a0abc0ce8b68800f004400480030032008c1c284ed055e018c17c800724c61ea4871801b26922d8a00dc2f924c61ecc44a87af101e00440b8860b25c61cc4294842112910066008800916b62dd4278821f03d22b22003c01100122db410f8b58800b0d84004811f00060abc007837b06be0dac1658005029e001c1e881730bea0a32003c007036204a4066400586be001c1bd800f06c200240d88997000a036c09f812f0069004e1d280028023004400c811f0026289c0018a2d003a0da40e492c31452018c0078a191416057c17a86b50275004608f8013144e002400c8115144a09ac0088062803306c408f89bc8027047c001836b003a00240d889bd144a004c031813302721e7c3e180a1021a282c50c8221039e280a009c11f00060dac00e8a2d001228940d889bd0023003c14e4009823e0064004801b144d0026008801300c610a400440198032004c0318011003600ac9618b648057006c008801300c6002430181b100062a8c6b88889014243a461380d31332067a00dc01300c60044001836b0ccd006600c801300c60044004860300062a8c4498787111243a46b8879f00660da433381b104ce043405082f90a0205bc5dc810f1f462bcc0578b3716da2f5c4af80a901564b5402540198026018c00880090c06000c55188930f0e0da4333811f1772289a009c11f0026287c00980090c560064001836906f6051c137861f023e2f0c0158a028027000c00c8147001218ac009800f002200b400d8b3d159a2da412e8753068e1ea40a18000805b0024315801900060da41bd814704de187c5a08bc3150200ae04582990189006e0018019028e002431580130c62003c00d87a9023a0094873813101a600ac59b8af304ba24dc37888c6805700640018147001218ac009800f00221d4c55f8aab156202cc12e401b861a438c9934019801218ac009800f002200641bd801b16e22b245b287530f52438c08f8092803700641bd80130022006c06880218a4a04dc08a84fb02d60b1409d87030645006e004862b06f6004c0078011023e28b45138a0b14621d4c36f82e10f51006600c811f0392004c007801100360084175802b144e282c51882f50a461b7c191402b80260344004861f0022000c08a84fb101605ac5908197032605ca010c013001e004408f8a2915922d940a48b74803700640e480090c56004c0078011023e0b1c00d8ac916ca1d4c18187a88037004c0078011023e04dc5138a0b05ea026c16e813a80330724004861f0c62047c1d8814f01be0082008c0090362047c4de80110c6218ac30f801313de27a400c89eb0076006c0e4880b13e60ec44f1401b8362047c4de837b023a27ca00cc1b10012004431589ef0026003c08f89bd00060da40a3837b13e6278c12e811d068e1bc4a3640118362047c4de80090c06000c0318019002202a431789f3016e4b5c39589eb11120dbc1b4801b21d22f8460a84e1083201240c6401183620064004800313de00ac0178369028e00b44f484a5006e00f42cc8a4d0d9e0044045819e807b000c1b48009036240940bd90910d0a19f485989c9217e17d414c40378362099c09486431e8900b6001802f06d200ac1b0872103620024301802d068a0a5c20882630b320fac2fb878f165a02c44ee402f805606c403180190012180c0168003005e072401b89e9007a222439589e305e602dc4ee92ad0622031c0f8807700fe089419b843c807b06c401b89e9005e07244f5849d023e26f4292803b005600241a290e910662bfc0f28199060e278c4ed80d30b4a00e422f80d508061b6497f93b7024e4d840fc884914b500e619e83d7000100de0d889eb093a047c4de852500760064031871702e2002430184f924861014444882921d220cc05c8198805f06c408f803b00560d8400480070062053c4e489dd0686164c62a402b8362047c4de8345000627cc3b492d7004627aa00cc6b500c606c40048603005a0d1408f800301320dac00c804d25fe06b414b89ef06ae138c07a80c7022e27ac01d8321018a01cc24e891f06310066001836b068a013400c81ac804f06c44f7401b8006051c1b48281001100660e4800901ea0a02009c00900060dac0818257087a001c07a873312b500460e483570012180c016811f0e46105c4b4828f07d612143b480c705f62354096400980220724001810507a2))) (q (ReplayFast.packedGroup 4 0x275c1c090d3040223d2002c007001206c44f38013000a00b44f94005800e06c44ee8007001206c44f380130022047c001801713d600ec002852500c613f4305801906d607244f4800d00621ca40a7888906e620cc1f74019802e06c400389eb093a001c00481b1023e00ec4f3801307e200a200bc1b1000e00244f380130022000c1b4837b00c614a446183f113b60004055833d13ae4d74444913f003a25044f14013804e001e00880070026005c96b8b7e802f004c0048011000e04dc00b811d16c5005e00380130012004409b844d0362230c1ce83f100020cf4920871b01a6006400b8afd044609e413b8645060e049200cc3f100020cf4008830d0c8e0492009c007089a008c00280630a0200442928013003213c400d8ac70926030a00cc06300120bda009c011000e1494011844d000a018c00c8009166a001c2268009002204dc001836b093a008c002806306c2004c2928019162a0c4c015874f256a0d84001836b06ce001c22687210012047c017808301ea0e540d38089003e10547e6402f800e113408c806a805700a41b0875d063246640e280f300d500a608f80011ee6053c8cc8119024d00661ce8018804700240088007026e000c5af802316d20d9c1b5837b00c61f0c58e8acd01562be47d181bd0f6e100c09a40238022) (q (ReplayFast.packedGroup 3 0x2a82007c00d000e000c00280a90022002418692d716b6004c031800f06ca2b2460e87a902fe191434d85e314f1004e006800900224b5c5ad8b39000e00143e18ac91632004c10d8af480270094008400d800a000c054800d1682001400183690302018c00380a900124b0c0068b6d04b21edc208838506ce2c840d8894306de201c04b8003000a02a4008800903063e8c57e830f0526079c11482950029003600480070022001400183690302018c961812116b22c5c59b80250f862bcc10d8ac6800f000c00280a9002200240d889e713e64b5c4f189eb06de0da40c0806309fa00941ce89db0ca20c3c444935d13ba) (ReplayFast.packedGroup 2 0x7000600140548011001206c4006800f16c62dd409b849d00422db4590800b00c6250c2cf80010f6e004c5a0400180060dac1b3811f10e204d400082431ee5004e17d8003000a02a40088aff184e0c1c0cb80d304460a5414991550eee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41731 : (runProg 6 (evenMask 217) (s41731,get4 s41731 0) p41731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R (R Z7645 u88 88) u98 98),(R u1 Z3 1)⟩,⟨Z979,(R Z5193 u20 20),Z979,Z979⟩,⟨(R Z2056 u8 8),Z6066,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2731,(R Z6763 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z173 72),Z3860,(R Z7786 u64 64),(R u72 Z173 72)⟩,⟨Z1205,(R (R (R Z5372 u20 20) u32 32) u96 96),Z1205,Z1205⟩,⟨Z2236,(R Z6232 u64 64),Z2236,Z2236⟩,⟨Z2853,(R (R Z6974 u88 88) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),(R Z4300 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1534 93),Z5544,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6438,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u60 Z3055 60),(R Z7157 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4551 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1839,(R (R Z5752 u32 32) u96 96),Z1839,Z1839⟩,⟨(R u49 Z2524 49),(R Z6600 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3331,(R Z7382 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7668 u88 88),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R Z5249 u27 27),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2144,Z6106,Z2144,Z2144⟩,⟨Z2769,(R (R Z6819 u88 88) u98 98),Z2769,Z2769⟩⟩,⟨⟨Z247,Z3885,(R Z7808 u104 104),Z247⟩,⟨Z1352,(R Z5403 u20 20),Z1352,Z1352⟩,⟨(R u12 Z2255 12),Z6278,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u49 Z2895 49),Z7017,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,(R (R Z4377 u32 32) u96 96),Z504,Z504⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5607 u26 26) u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6474 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7237 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4660,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 Z1906 109),Z5899,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,Z6632,Z2575,Z2575⟩,⟨Z3384,(R (R Z7530 u64 64) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R Z7738 u98 98),(R u65 Z63 65)⟩,⟨Z1128,(R Z5317 u20 20),Z1128,Z1128⟩,⟨(R Z2183 u98 98),Z6150,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2785,Z6851,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z286 72),Z4175,(R Z7829 u64 64),(R u72 Z286 72)⟩,⟨(R Z1411 u92 92),(R Z5449 u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2297 45),(R Z6370 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,Z7088,Z2978,Z2978⟩⟩,⟨⟨Z554,(R Z4436 u26 26),Z554,Z554⟩,⟨(R u39 Z1782 39),(R (R (R Z5662 u27 27) u32 32) u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6543 u98 98),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3208,(R (R Z7271 u64 64) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5066,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1960,(R Z5990 u98 98),Z1960,Z1960⟩,⟨(R u113 Z2613 113),Z6668,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,Z7546,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7761 u98 98),(R u1 Z104 1)⟩,⟨Z1171,(R (R Z5345 u20 20) u26 26),Z1171,Z1171⟩,⟨Z2212,(R Z6196 u98 98),Z2212,Z2212⟩,⟨Z2828,(R Z6877 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z329 72),Z4248,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1491 93),Z5502,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z6402 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3007 60),(R Z7131 u98 98),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z4517 u32 32) u96 96),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1823,(R (R Z5723 u32 32) u96 96),Z1823,Z1823⟩,⟨(R u113 Z2507 113),(R Z6570 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3293,(R Z7353 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z929,(R Z5126 u26 26),Z929,Z929⟩,⟨(R u39 Z1996 39),Z6022,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2670,(R Z6708 u64 64),Z2670,Z2670⟩,⟨Z3545,Z7598,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u1 Z12 1)⟩,⟨Z986,(R Z5206 u20 20),Z986,Z986⟩,⟨(R u45 Z2090 45),Z6074,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2743,Z6774,Z2743,Z2743⟩⟩,⟨⟨Z183,Z3873,(R Z7796 u64 64),Z183⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z5377 u20 20),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2240,(R Z6246 u88 88),Z2240,Z2240⟩,⟨(R Z2864 u64 64),(R Z6994 u98 98),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4325 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1567 29),Z5568,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R Z6446 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7176 u88 88),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨Z696,Z4568,Z696,Z696⟩,⟨Z1853,Z5779,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z6608 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,(R Z7391 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3706,(R Z7673 u88 88),Z35⟩,⟨(R u93 Z1082 93),(R (R Z5262 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2154,Z6120,Z2154,Z2154⟩,⟨Z2773,(R (R Z6828 u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z265,Z4124,(R Z7813 u104 104),Z265⟩,⟨(R Z1356 u92 92),(R Z5414 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6288,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u113 Z2927 113),(R Z7030 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4382,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5618 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6482 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3179 u64 64),(R Z7251 u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z776,Z4680,Z776,Z776⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨(R u49 Z2579 49),Z6644,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,Z7534,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7743 u98 98) u104 104),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R Z5323 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2187 u98 98),Z6162,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2796,(R Z6857 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z290,(R Z4192 u20 20),Z7833,Z290⟩,⟨(R u29 Z1472 29),(R (R Z5458 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6376,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,Z7092,Z2990,Z2990⟩⟩,⟨⟨Z558,(R (R (R Z4470 u27 27) u32 32) u96 96),Z558,Z558⟩,⟨Z1800,(R Z5674 u27 27),Z1800,Z1800⟩,⟨(R u80 Z2471 80),(R Z6548 u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3234 u64 64),(R Z7282 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R (R Z5077 u20 20) u32 32) u96 96),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z1974 u104 104),(R Z5998 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z7553,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3801,(R Z7771 u104 104),(R u65 Z118 65)⟩,⟨Z1186,(R (R Z5353 u20 20) u27 27),Z1186,Z1186⟩,⟨Z2218,(R Z6204 u104 104),Z2218,Z2218⟩,⟨(R Z2836 u103 103),(R Z6900 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z340,(R (R (R Z4270 u20 20) u32 32) u96 96),Z340,Z340⟩,⟨(R u93 Z1495 93),(R Z5526 u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3041,(R Z7137 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z4527 u32 32) u96 96),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1827,(R (R Z5734 u32 32) u96 96),Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6578,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7361 u64 64) u98 98),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z933,(R (R Z5141 u32 32) u96 96),Z933,Z933⟩,⟨(R u39 Z2002 39),Z6030,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2677,(R Z6738 u98 98),Z2677,Z2677⟩,⟨Z3589,(R Z7606 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7655 u88 88),(R u65 Z21 65)⟩,⟨Z1025,Z5220,Z1025,Z1025⟩,⟨(R u109 Z2110 109),Z6082,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2751,Z6799,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R Z7800 u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R Z5383 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2245 60),Z6260,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2871,Z7003,Z2871,Z2871⟩⟩,⟨⟨Z466,Z4332,Z466,Z466⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5587 u26 26) u27 27) u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),(R Z6458 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z7187 u64 64),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨Z715,Z4588,Z715,Z715⟩,⟨(R (R Z1866 u98 98) u104 104),Z5800,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2532 49),(R Z6614 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3353,Z7497,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7680 u88 88),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z5267 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2159,Z6134,Z2159,Z2159⟩,⟨Z2777,(R Z6842 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),Z4134,Z7819,(R Z270 u8 8)⟩,⟨Z1400,(R (R (R Z5432 u26 26) u32 32) u96 96),Z1400,Z1400⟩,⟨Z2273,(R Z6354 u88 88),Z2273,Z2273⟩,⟨(R u113 Z2939 113),Z7054,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4400,Z512,Z512⟩,⟨Z1730,(R Z5642 u26 26),Z1730,Z1730⟩,⟨(R u109 Z2420 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3183,Z7259,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4696,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1934,Z5962,Z1934,Z1934⟩,⟨(R u49 Z2589 49),(R Z6651 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3456,(R Z7538 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R (R Z7747 u64 64) u98 98) u104 104),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5329 u20 20) u32 32) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2198,Z6170,Z2198,Z2198⟩,⟨(R u39 Z2806 39),(R (R Z6862 u64 64) u104 104),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z298,(R (R Z4211 u32 32) u96 96),Z7840,Z298⟩,⟨(R u29 Z1483 29),(R (R Z5463 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6384,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2994 u124 124),Z7100,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4476 u27 27),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1814 u103 103),(R (R Z5712 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2480 80),(R Z6556 u98 98),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3243,(R Z7312 u104 104),Z3243,Z3243⟩⟩,⟨⟨Z921,(R Z5086 u20 20),Z921,Z921⟩,⟨(R u39 Z1981 39),Z6006,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u60 Z2639 60),(R Z6688 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3503,(R (R Z7570 u88 88) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R (R Z7775 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z1193,(R (R Z5359 u20 20) u27 27),Z1193,Z1193⟩,⟨Z2223,Z6210,Z2223,Z2223⟩,⟨Z2840,(R Z6916 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4276 u20 20),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5533 u32 32) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6422,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,(R Z7145 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4534 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1831,(R (R Z5739 u32 32) u96 96),Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R Z7369 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5146 u32 32) u96 96),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u39 Z2033 39),Z6046,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u49 Z2682 49),Z6748,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,Z7612,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R (R Z7662 u88 88) u104 104),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5236 u26 26) u32 32) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2122 109),Z6092,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2762,Z6809,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7804 u104 104),(R u65 Z232 65)⟩,⟨Z1341,(R Z5388 u20 20),Z1341,Z1341⟩,⟨(R u60 Z2250 60),Z6270,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7010 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z492,Z4352,Z492,Z492⟩,⟨(R u93 Z1595 93),(R (R (R Z5602 u26 26) u32 32) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),(R Z6466 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7219 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4604,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5838,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2553 113),(R Z6622 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,(R Z7522 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R Z7734 u98 98),(R u1 Z43 1)⟩,⟨Z1111,Z5312,Z1111,Z1111⟩,⟨Z2172,Z6142,Z2172,Z2172⟩,⟨Z2781,(R (R Z6847 u64 64) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z282,Z4152,Z7823,Z282⟩,⟨(R Z1407 u92 92),(R Z5439 u26 26),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6366,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z2949 60),(R Z7083 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u12 Z521 12),(R (R (R Z4425 u26 26) u32 32) u96 96),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1736,(R (R (R Z5657 u27 27) u32 32) u96 96),Z1736,Z1736⟩,⟨Z2435,(R Z6536 u98 98),Z2435,Z2435⟩,⟨Z3202,(R Z7267 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5057 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6658,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R Z7542 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R Z7751 u98 98),(R u1 Z100 1)⟩,⟨Z1158,(R (R (R Z5340 u20 20) u26 26) u27 27),Z1158,Z1158⟩,⟨Z2205,Z6184,Z2205,Z2205⟩,⟨Z2817,Z6866,Z2817,Z2817⟩⟩,⟨⟨(R u39 Z319 39),Z4220,(R Z7851 u64 64),(R u39 Z319 39)⟩,⟨(R u93 Z1487 93),Z5479,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6392,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R (R Z7117 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z4513 u32 32) u96 96),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1819,(R (R Z5718 u32 32) u96 96),Z1819,Z1819⟩,⟨(R u49 Z2494 49),(R Z6563 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3260,(R Z7331 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z925,Z5093,Z925,Z925⟩,⟨(R u39 Z1986 39),Z6014,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2661,Z6696,Z2661,Z2661⟩,⟨Z3536,(R (R Z7589 u98 98) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7781 u64 64),Z141⟩,⟨(R Z1197 u88 88),(R (R (R Z5367 u20 20) u32 32) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2230,Z6218,Z2230,Z2230⟩,⟨Z2846,Z6952,Z2846,Z2846⟩⟩,⟨⟨Z406,(R Z4288 u20 20),Z406,Z406⟩,⟨(R u29 Z1510 29),(R (R Z5538 u32 32) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z6430,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3049 u124 124),(R (R Z7151 u64 64) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4540 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1835,(R (R Z5745 u32 32) u96 96),Z1835,Z1835⟩,⟨(R u113 Z2519 113),Z6594,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3323,(R Z7373 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z968,Z5163,Z968,Z968⟩,⟨Z2041,(R Z6054 u88 88),Z2041,Z2041⟩,⟨(R u113 Z2714 113),(R Z6756 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,Z7625,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R (R Z7646 u88 88) u98 98),(R u1 Z5 1)⟩,⟨Z980,(R (R (R Z5197 u20 20) u32 32) u96 96),Z980,Z980⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z2734,(R Z6767 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z174 72),Z3861,Z7789,(R u72 Z174 72)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5373 u20 20),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2237,Z6238,Z2237,Z2237⟩,⟨Z2856,(R Z6975 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z440 65),(R Z4308 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),Z5547,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6440,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7162 u64 64),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4552 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1840,Z5754,Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R Z6602 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3333,(R Z7387 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7669 u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z5258 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2145,Z6108,Z2145,Z2145⟩,⟨Z2770,(R Z6820 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z255,(R Z3910 u20 20),(R Z7809 u104 104),Z255⟩,⟨Z1353,(R Z5404 u20 20),Z1353,Z1353⟩,⟨(R u12 Z2257 12),Z6280,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u49 Z2901 49),(R Z7021 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z505,(R (R Z4378 u32 32) u96 96),Z505,Z505⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5608 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),(R Z6476 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7248 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z757 80),Z4668,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u109 Z1917 109),Z5935,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2576 49),Z6636,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3385,(R Z7531 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R (R Z7740 u64 64) u98 98),(R u65 Z64 65)⟩,⟨Z1139,(R Z5318 u20 20),Z1139,Z1139⟩,⟨(R Z2184 u98 98),Z6154,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2786,Z6852,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z287 72),Z4176,Z7830,(R u72 Z287 72)⟩,⟨Z1412,(R (R Z5454 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6371 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,Z7089,Z2979,Z2979⟩⟩,⟨⟨Z555,(R Z4452 u26 26),Z555,Z555⟩,⟨(R u39 Z1783 39),(R Z5666 u27 27),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6544 u98 98),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3209,Z7274,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5071,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5992 u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2614 113),(R Z6672 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,Z7547,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7762 u64 64) u98 98),(R u65 Z115 65)⟩,⟨Z1172,(R (R Z5347 u20 20) u26 26),Z1172,Z1172⟩,⟨Z2213,Z6198,Z2213,Z2213⟩,⟨Z2831,(R Z6880 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z331 72),(R Z4254 u20 20),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1492 93),(R (R (R Z5510 u26 26) u32 32) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6404 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3011,(R Z7132 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z4519 u32 32) u96 96),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1824,(R (R Z5724 u32 32) u96 96),Z1824,Z1824⟩,⟨(R u113 Z2508 113),(R Z6572 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3298,(R (R Z7354 u98 98) u104 104),Z3298,Z3298⟩⟩,⟨⟨Z930,(R (R (R Z5127 u27 27) u32 32) u96 96),Z930,Z930⟩,⟨(R u39 Z1998 39),Z6024,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2673,(R Z6712 u64 64),Z2673,Z2673⟩,⟨Z3546,Z7599,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R (R Z7652 u88 88) u104 104),(R u1 Z18 1)⟩,⟨Z988,(R (R Z5211 u32 32) u96 96),Z988,Z988⟩,⟨(R u45 Z2095 45),Z6076,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2748,(R Z6778 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z186 72),Z3874,(R Z7797 u104 104),(R u72 Z186 72)⟩,⟨(R u93 Z1281 93),(R Z5378 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R Z6254 u98 98),Z2241,Z2241⟩,⟨(R Z2865 u64 64),(R (R Z7000 u64 64) u98 98),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z455,(R (R Z4326 u32 32) u96 96),Z455,Z455⟩,⟨(R u29 Z1568 29),Z5573,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),(R Z6448 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u60 Z3066 60),(R Z7180 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4576,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1854,Z5785,Z1854,Z1854⟩,⟨(R u49 Z2529 49),(R Z6610 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3341,(R Z7394 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R Z7674 u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z5263 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,(R Z6122 u88 88),Z2156,Z2156⟩,⟨Z2774,(R Z6839 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z266,(R Z4126 u20 20),(R (R Z7814 u64 64) u104 104),Z266⟩,⟨(R Z1357 u92 92),(R (R Z5420 u32 32) u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6292 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u113 Z2928 113),Z7039,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4384,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5619 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2398 45),(R Z6484 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3180 u64 64),(R Z7252 u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4688,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1928,Z5956,Z1928,Z1928⟩,⟨(R u49 Z2586 49),Z6648,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3452,Z7535,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3758,(R (R Z7744 u98 98) u104 104),(R Z87 u98 98)⟩,⟨(R Z1144 u88 88),(R Z5325 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2188 u98 98),Z6164,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u39 Z2797 39),(R Z6858 u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z291,Z4196,Z7835,Z291⟩,⟨(R u29 Z1474 29),(R (R Z5459 u32 32) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z6378,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,Z7093,Z2991,Z2991⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4471 u27 27) u32 32) u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1811,(R (R Z5708 u32 32) u96 96),Z1811,Z1811⟩,⟨Z2473,(R Z6550 u98 98),Z2473,Z2473⟩,⟨(R Z3235 u64 64),Z7285,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z5078 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1975 u98 98),(R Z6000 u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2626,Z6682,Z2626,Z2626⟩,⟨Z3498,Z7555,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3803,(R Z7772 u104 104),(R u65 Z125 65)⟩,⟨Z1187,(R (R Z5354 u20 20) u27 27),Z1187,Z1187⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨(R Z2837 u103 103),(R Z6907 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z343,(R (R (R Z4271 u20 20) u32 32) u96 96),Z343,Z343⟩,⟨(R u93 Z1496 93),(R Z5528 u27 27),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6416,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3042,Z7138,Z3042,Z3042⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4528 u32 32) u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1828,(R (R Z5736 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6580,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7362 u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z934,(R (R Z5142 u32 32) u96 96),Z934,Z934⟩,⟨(R u39 Z2003 39),Z6034,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2678 u124 124),Z6739,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3595,(R Z7607 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R (R Z7659 u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z5224 u32 32) u96 96),Z1031,Z1031⟩,⟨(R u109 Z2115 109),Z6084,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2754,Z6804,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R Z7801 u104 104),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R Z5384 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2246 12),(R Z6262 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2877,Z7004,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z470 12),Z4334,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1592 93),(R (R (R Z5598 u26 26) u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),(R Z6460 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7206,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z722,Z4596,Z722,Z722⟩,⟨(R (R Z1867 u98 98) u104 104),Z5805,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2549 113),(R Z6616 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7503 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R Z7681 u64 64) u88 88),(R u1 Z40 1)⟩,⟨Z1098,Z5283,Z1098,Z1098⟩,⟨Z2162,Z6136,Z2162,Z2162⟩,⟨Z2778,(R Z6843 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z275 72),Z4136,Z7820,(R u72 Z275 72)⟩,⟨Z1402,(R Z5433 u26 26),Z1402,Z1402⟩,⟨Z2279,(R Z6362 u98 98),Z2279,Z2279⟩,⟨Z2942,(R Z7060 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z513 12),Z4408,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1733,(R (R (R Z5653 u27 27) u32 32) u96 96),Z1733,Z1733⟩,⟨(R u109 Z2421 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3195,(R Z7264 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4708,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1936,Z5966,Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R Z6652 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3458,(R Z7539 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R Z7748 u98 98),(R u1 Z91 1)⟩,⟨Z1148,(R Z5330 u20 20),Z1148,Z1148⟩,⟨Z2199,Z6172,Z2199,Z2199⟩,⟨(R u39 Z2807 39),Z6863,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z300,(R (R Z4212 u32 32) u96 96),Z7844,Z300⟩,⟨(R u93 Z1484 93),Z5464,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2995 u124 124),(R Z7106 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4492 u27 27),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1815,(R (R Z5713 u32 32) u96 96),Z1815,Z1815⟩,⟨(R Z2482 u104 104),(R Z6558 u98 98),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3245,(R Z7319 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z922,(R Z5087 u20 20),Z922,Z922⟩,⟨(R u39 Z1982 39),Z6008,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u60 Z2645 60),Z6690,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3505,(R Z7571 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,Z7776,(R u65 Z129 65)⟩,⟨Z1194,(R (R (R Z5363 u20 20) u32 32) u96 96),Z1194,Z1194⟩,⟨Z2224,Z6212,Z2224,Z2224⟩,⟨Z2841,(R Z6931 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4277 u20 20),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1500,(R (R Z5535 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6424,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3046 u124 124),(R Z7146 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4535 u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1832,(R (R Z5741 u32 32) u96 96),Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z7370 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5147 u32 32) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z2035 39),Z6048,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2705,(R Z6752 u88 88),Z2705,Z2705⟩,⟨Z3633,Z7614,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R (R Z7663 u88 88) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5240 u26 26),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2133,Z6094,Z2133,Z2133⟩,⟨Z2763,(R Z6810 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R Z7805 u104 104),(R u65 Z233 65)⟩,⟨Z1342,(R Z5389 u20 20),Z1342,Z1342⟩,⟨(R u12 Z2251 12),Z6272,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7011 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z495,Z4356,Z495,Z495⟩,⟨(R Z1604 u96 96),(R (R (R Z5603 u26 26) u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6468 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7228 u88 88) u98 98),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4608,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1871,Z5849,Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R Z6624 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R (R Z7523 u98 98) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R Z7735 u98 98),(R u1 Z44 1)⟩,⟨Z1114,(R Z5313 u20 20),Z1114,Z1114⟩,⟨Z2174,Z6144,Z2174,Z2174⟩,⟨Z2782,(R Z6848 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z283,Z4156,Z7825,Z283⟩,⟨(R Z1408 u92 92),(R Z5441 u26 26),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6367,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2952,(R Z7085 u98 98),Z2952,Z2952⟩⟩,⟨⟨(R Z538 u27 27),(R (R (R Z4426 u26 26) u32 32) u96 96),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨Z1737,(R (R (R Z5658 u27 27) u32 32) u96 96),Z1737,Z1737⟩,⟨(R Z2456 u64 64),(R (R Z6538 u98 98) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3205,(R Z7268 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5060 u26 26),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1945,Z5980,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R Z7543 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R (R Z7753 u64 64) u98 98),(R u1 Z101 1)⟩,⟨Z1160,(R (R (R (R Z5341 u20 20) u26 26) u32 32) u96 96),Z1160,Z1160⟩,⟨Z2209,(R Z6186 u88 88),Z2209,Z2209⟩,⟨Z2818,(R Z6868 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u39 Z320 39),Z4228,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1488 93),Z5480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6394,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3000 60),(R Z7128 u98 98),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4514 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1820,(R (R Z5719 u32 32) u96 96),Z1820,Z1820⟩,⟨(R u49 Z2495 49),(R Z6564 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3261,(R (R Z7335 u88 88) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z926,(R (R Z5104 u32 32) u96 96),Z926,Z926⟩,⟨(R u39 Z1987 39),Z6016,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2664,(R Z6700 u64 64),Z2664,Z2664⟩,⟨Z3540,(R Z7590 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3829,Z7782,(R u12 Z150 12)⟩,⟨(R Z1198 u88 88),(R (R (R Z5368 u20 20) u32 32) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2231,Z6220,Z2231,Z2231⟩,⟨Z2847,(R Z6963 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z408 1),(R Z4292 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R (R Z5540 u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6432,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3050 u124 124),Z7152,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4547 u32 32) u96 96),Z671,Z671⟩,⟨Z1836,(R (R Z5746 u32 32) u96 96),Z1836,Z1836⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R Z7375 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z969,Z5164,Z969,Z969⟩,⟨Z2042,(R Z6056 u88 88),Z2042,Z2042⟩,⟨(R u113 Z2719 113),Z6757,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3642,(R Z7629 u64 64),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,(R (R Z7647 u88 88) u98 98),(R u1 Z8 1)⟩,⟨Z982,(R Z5198 u20 20),Z982,Z982⟩,⟨(R u45 Z2084 45),(R Z6070 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2736,(R Z6771 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u72 Z179 72),Z3866,(R Z7790 u64 64),(R u72 Z179 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5375 u20 20),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2238,Z6242,Z2238,Z2238⟩,⟨Z2859,(R Z6992 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1536 93),Z5550,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6442,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u60 Z3060 60),Z7165,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4553,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1844,Z5757,Z1844,Z1844⟩,⟨(R u49 Z2526 49),(R Z6604 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,Z7388,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R Z7670 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R (R Z5259 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,Z6114,Z2150,Z2150⟩,⟨Z2771,(R (R Z6821 u88 88) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z256,(R (R Z3930 u32 32) u96 96),(R Z7810 u104 104),Z256⟩,⟨(R Z1354 u92 92),(R Z5411 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6284,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u49 Z2907 49),(R Z7026 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4379 u32 32) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5610 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),(R Z6478 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7249 u98 98) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z759 80),Z4672,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1920 u103 103),Z5939,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2577 49),Z6638,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3427,Z7532,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R (R Z7741 u98 98) u104 104),(R u65 Z66 65)⟩,⟨Z1140,(R Z5320 u20 20),Z1140,Z1140⟩,⟨Z2185,Z6156,Z2185,Z2185⟩,⟨Z2787,(R Z6855 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z288 72),Z4184,(R Z7831 u64 64),(R u72 Z288 72)⟩,⟨(R u29 Z1468 29),(R (R Z5455 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R Z6372 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2982,Z7090,Z2982,Z2982⟩⟩,⟨⟨Z556,(R Z4456 u26 26),Z556,Z556⟩,⟨Z1789,(R Z5668 u27 27),Z1789,Z1789⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6546 u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3211,Z7275,Z3211,Z3211⟩⟩,⟨⟨Z883,(R Z5073 u20 20),Z883,Z883⟩,⟨(R (R Z1972 u98 98) u104 104),Z5994,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3491,Z7548,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7769 u104 104),(R u65 Z116 65)⟩,⟨Z1173,(R (R Z5350 u20 20) u26 26),Z1173,Z1173⟩,⟨Z2214,Z6200,Z2214,Z2214⟩,⟨(R Z2834 u103 103),Z6887,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4256 u20 20),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1493 93),(R (R (R Z5521 u27 27) u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6410 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3037,(R Z7133 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4520 u32 32) u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1825,(R (R Z5732 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2509 113),Z6574,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3304,(R Z7356 u98 98),Z3304,Z3304⟩⟩,⟨⟨Z931,(R (R Z5138 u32 32) u96 96),Z931,Z931⟩,⟨(R u39 Z1999 39),(R Z6026 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2675 u124 124),Z6722,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3547,(R Z7604 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R Z7653 u88 88),(R u65 Z19 65)⟩,⟨Z1018,Z5213,Z1018,Z1018⟩,⟨(R u45 Z2096 45),Z6078,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2749,Z6797,Z2749,Z2749⟩⟩,⟨⟨(R Z191 u76 76),Z3875,(R Z7798 u104 104),(R Z191 u76 76)⟩,⟨(R u93 Z1286 93),(R Z5380 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R Z6256 u98 98),Z2242,Z2242⟩,⟨Z2867,(R Z7001 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z459,(R (R Z4327 u32 32) u96 96),Z459,Z459⟩,⟨(R u29 Z1569 29),Z5575,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),(R (R Z6454 u88 88) u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7181,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u80 Z709 80),Z4584,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1864,Z5796,Z1864,Z1864⟩,⟨(R u49 Z2530 49),(R Z6611 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z7492,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R (R Z7677 u64 64) u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R (R Z5264 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2157,(R Z6130 u98 98),Z2157,Z2157⟩,⟨Z2775,(R (R Z6840 u98 98) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z267,(R Z4128 u20 20),(R (R Z7816 u64 64) u104 104),Z267⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨Z2269,Z6350,Z2269,Z2269⟩,⟨(R u113 Z2933 113),(R Z7045 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z510,Z4386,Z510,Z510⟩,⟨Z1723,(R Z5624 u26 26),Z1723,Z1723⟩,⟨(R u109 Z2409 109),(R Z6486 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3181 u64 64),(R (R Z7256 u64 64) u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4692,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1930,Z5958,Z1930,Z1930⟩,⟨(R u49 Z2587 49),(R Z6649 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z7745 u98 98) u104 104),Z88⟩,⟨(R Z1145 u88 88),(R (R Z5327 u20 20) u26 26),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,(R Z6166 u64 64),Z2189,Z2189⟩,⟨(R u39 Z2801 39),(R Z6859 u104 104),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z292,(R Z4204 u26 26),(R Z7836 u64 64),Z292⟩,⟨(R u29 Z1475 29),(R (R Z5460 u32 32) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z6380,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2992,(R Z7094 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4472 u27 27) u32 32) u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1812 u103 103),(R (R Z5710 u32 32) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u80 Z2474 80),(R Z6552 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3237,(R Z7286 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5079 u20 20),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6002,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2628,Z6684,Z2628,Z2628⟩,⟨Z3500,Z7559,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7773 u104 104),(R u65 Z126 65)⟩,⟨Z1190,(R (R Z5356 u20 20) u27 27),Z1190,Z1190⟩,⟨Z2220,Z6207,Z2220,Z2220⟩,⟨(R Z2838 u103 103),(R Z6909 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4272 u20 20) u32 32) u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1497 93),(R Z5531 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R Z6418 u104 104),Z2329,Z2329⟩,⟨Z3043,Z7139,Z3043,Z3043⟩⟩,⟨⟨Z618,(R (R Z4531 u32 32) u96 96),Z618,Z618⟩,⟨Z1829,(R (R Z5737 u32 32) u96 96),Z1829,Z1829⟩,⟨(R u113 Z2513 113),Z6582,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7364,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z936,(R (R Z5143 u32 32) u96 96),Z936,Z936⟩,⟨(R u39 Z2031 39),Z6036,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2679 u124 124),Z6741,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3613,(R Z7608 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R (R Z7660 u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5231,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z2116 109),Z6086,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2755,(R Z6805 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R (R Z7802 u64 64) u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),(R Z5385 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2248 60),(R Z6264 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2887 u104 104),(R Z7008 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z472 12),Z4336,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1593 93),(R (R (R Z5599 u26 26) u32 32) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3105,(R Z7207 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R Z1868 u98 98),Z5812,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2550 113),(R Z6618 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R (R Z7504 u88 88) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R (R Z7684 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1107,Z5296,Z1107,Z1107⟩,⟨Z2165,(R Z6138 u104 104),Z2165,Z2165⟩,⟨Z2779,(R Z6844 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4147 u32 32) u96 96),Z7821,(R u72 Z276 72)⟩,⟨Z1405,(R Z5434 u26 26),Z1405,Z1405⟩,⟨(R Z2289 u124 124),(R Z6364 u98 98),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z2946,(R Z7067 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z517 12),Z4416,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1734,(R (R (R Z5654 u27 27) u32 32) u96 96),Z1734,Z1734⟩,⟨(R u109 Z2424 109),(R Z6534 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3196,(R Z7265 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6654,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,(R Z7540 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R Z7749 u98 98),(R u1 Z92 1)⟩,⟨Z1154,(R Z5331 u20 20),Z1154,Z1154⟩,⟨Z2203,Z6178,Z2203,Z2203⟩,⟨Z2809,Z6864,Z2809,Z2809⟩⟩,⟨⟨(R u39 Z315 39),Z4214,Z7846,(R u39 Z315 39)⟩,⟨(R u93 Z1485 93),Z5476,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6388,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2996 u124 124),(R (R Z7110 u88 88) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z564,(R Z4496 u27 27),Z564,Z564⟩,⟨(R Z1817 u103 103),(R (R Z5715 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2490 49),(R Z6559 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,(R Z7322 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z923,(R Z5089 u26 26),Z923,Z923⟩,⟨(R u39 Z1983 39),Z6010,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2651 u20 20),Z6692,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3506,(R (R Z7577 u64 64) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7777,(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5364 u20 20) u32 32) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2225,Z6214,Z2225,Z2225⟩,⟨Z2843,Z6950,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4278 u20 20),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5536 u32 32) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6426,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3047 u124 124),(R Z7147 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4536 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,(R (R Z5742 u32 32) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6590,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z7371 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z5148,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u39 Z2036 39),Z6050,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u113 Z2708 113),(R Z6754 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,Z7615,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R (R Z7664 u88 88) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5245 u26 26),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2136,(R Z6098 u64 64),Z2136,Z2136⟩,⟨Z2764,Z6811,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R Z7806 u104 104),(R u65 Z239 65)⟩,⟨Z1343,(R Z5399 u20 20),Z1343,Z1343⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6274,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7015 u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z502,Z4364,Z502,Z502⟩,⟨Z1659,(R (R (R Z5604 u26 26) u32 32) u96 96),Z1659,Z1659⟩,⟨(R u45 Z2385 45),(R Z6470 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7230 u88 88) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4616,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5859,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2557 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3378,(R Z7524 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7736 u98 98),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5314 u20 20) u26 26),Z1119,Z1119⟩,⟨Z2175,Z6146,Z2175,Z2175⟩,⟨Z2783,Z6849,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z284 72),Z4164,(R Z7826 u64 64),(R u72 Z284 72)⟩,⟨(R Z1409 u92 92),(R Z5442 u26 26),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6368,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z2957 60),Z7086,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z550,(R (R (R Z4427 u26 26) u32 32) u96 96),Z550,Z550⟩,⟨Z1765,(R (R (R Z5659 u27 27) u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2457 u16 16),(R (R Z6540 u98 98) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3206,(R Z7269 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5062 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1946,(R Z5982 u88 88),Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,(R Z7544 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R Z7756 u98 98),(R u1 Z102 1)⟩,⟨Z1165,(R (R Z5342 u20 20) u26 26),Z1165,Z1165⟩,⟨Z2210,(R Z6188 u88 88),Z2210,Z2210⟩,⟨Z2820,(R Z6873 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R Z321 u8 8),Z4232,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1489 93),Z5492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z6398 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3004 60),(R (R Z7129 u98 98) u104 104),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z4515 u32 32) u96 96),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1821,(R (R Z5720 u32 32) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2505 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R Z7336 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z927,(R (R (R Z5116 u26 26) u32 32) u96 96),Z927,Z927⟩,⟨(R u39 Z1990 39),Z6018,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2666,Z6704,Z2666,Z2666⟩,⟨Z3542,(R Z7591 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3830,Z7783,(R u12 Z156 12)⟩,⟨(R Z1199 u88 88),(R (R (R Z5369 u20 20) u32 32) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2232,Z6228,Z2232,Z2232⟩,⟨Z2850,(R (R Z6972 u88 88) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z414 1),(R Z4296 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1532 93),(R (R Z5541 u32 32) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6434,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z7154,Z3051,Z3051⟩⟩,⟨⟨Z688,(R (R Z4548 u32 32) u96 96),Z688,Z688⟩,⟨Z1837,(R (R Z5748 u32 32) u96 96),Z1837,Z1837⟩,⟨Z2522,(R Z6598 u64 64),Z2522,Z2522⟩,⟨Z3327,(R (R Z7376 u64 64) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z970,Z5176,Z970,Z970⟩,⟨Z2044,(R Z6062 u98 98),Z2044,Z2044⟩,⟨(R u113 Z2720 113),Z6759,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3644,(R (R Z7643 u88 88) u98 98),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3654,(R (R Z7648 u88 88) u98 98),(R u1 Z11 1)⟩,⟨Z985,(R Z5199 u20 20),Z985,Z985⟩,⟨(R u45 Z2089 45),(R Z6072 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2742,Z6772,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z180 72),Z3868,(R Z7793 u64 64),(R u72 Z180 72)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5376 u20 20),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2239,Z6244,Z2239,Z2239⟩,⟨(R Z2861 u64 64),(R (R Z6993 u98 98) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6444,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z7169 u64 64),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4556,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1852,Z5770,Z1852,Z1852⟩,⟨(R u49 Z2527 49),(R Z6606 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R (R Z7672 u64 64) u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R (R Z5261 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨Z2772,(R Z6822 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z264,Z3938,(R (R Z7811 u64 64) u104 104),Z264⟩,⟨(R Z1355 u92 92),(R Z5413 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u12 Z2260 12),Z6286,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2921 113),Z7029,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4380 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5616 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6480 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3158,(R Z7250 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z760 80),Z4676,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z6640,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3434,Z7533,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R (R Z7742 u98 98) u104 104),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),(R Z5322 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2186 u98 98),Z6160,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u39 Z2795 39),(R Z6856 u104 104),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u72 Z289 72),Z4188,(R Z7832 u64 64),(R u72 Z289 72)⟩,⟨(R u29 Z1471 29),(R (R Z5457 u32 32) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z6374,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2989,Z7091,Z2989,Z2989⟩⟩,⟨⟨Z557,(R (R (R Z4469 u27 27) u32 32) u96 96),Z557,Z557⟩,⟨Z1799,(R Z5671 u27 27),Z1799,Z1799⟩,⟨(R u80 Z2468 80),(R Z6547 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3232 u64 64),(R Z7277 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z5075 u20 20) u26 26),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5996,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7551 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z7770 u104 104),(R u65 Z117 65)⟩,⟨Z1174,(R (R (R (R Z5352 u20 20) u27 27) u32 32) u96 96),Z1174,Z1174⟩,⟨Z2217,(R Z6202 u104 104),Z2217,Z2217⟩,⟨Z2835,(R Z6893 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z334 72),(R Z4258 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1494 93),(R Z5522 u27 27),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z6412 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,(R (R Z7136 u64 64) u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z4525 u32 32) u96 96),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1826,(R (R Z5733 u32 32) u96 96),Z1826,Z1826⟩,⟨(R u113 Z2510 113),Z6576,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3311 u124 124),(R Z7357 u98 98),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z932,(R (R Z5139 u32 32) u96 96),Z932,Z932⟩,⟨(R u39 Z2001 39),(R Z6028 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2676 u124 124),(R Z6723 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3550,(R Z7605 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7654 u88 88),(R u65 Z20 65)⟩,⟨Z1019,Z5217,Z1019,Z1019⟩,⟨Z2107,Z6080,Z2107,Z2107⟩,⟨Z2750,(R Z6798 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z194,Z3876,(R Z7799 u104 104),Z194⟩,⟨(R u93 Z1287 93),(R Z5381 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨Z2868,Z7002,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4328 u32 32) u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1590 93),Z5576,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),(R (R Z6456 u88 88) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z7183,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4586,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5798,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u49 Z2531 49),(R Z6612 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R Z7493 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7678 u88 88),(R u1 Z38 1)⟩,⟨Z1091,(R (R Z5266 u32 32) u96 96),Z1091,Z1091⟩,⟨Z2158,(R Z6132 u98 98),Z2158,Z2158⟩,⟨Z2776,(R Z6841 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z269 u8 8),Z4132,(R (R Z7817 u64 64) u104 104),(R Z269 u8 8)⟩,⟨(R Z1359 u92 92),Z5426,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2270,Z6352,Z2270,Z2270⟩,⟨(R u113 Z2934 113),(R Z7052 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4388,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1729,(R Z5637 u26 26),Z1729,Z1729⟩,⟨(R u109 Z2411 109),(R Z6488 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3182 u64 64),(R Z7257 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4694,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨(R u49 Z2588 49),(R Z6650 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,Z7537,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R (R Z7746 u98 98) u104 104),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z5328 u20 20) u27 27),Z1146,Z1146⟩,⟨Z2197,(R Z6168 u64 64),Z2197,Z2197⟩,⟨(R u39 Z2804 39),(R Z6860 u104 104),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z293,(R (R Z4210 u32 32) u96 96),(R Z7839 u64 64),Z293⟩,⟨(R u29 Z1476 29),(R (R Z5462 u32 32) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2993 u124 124),(R Z7099 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4474 u27 27),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1813 u103 103),(R (R Z5711 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2477 80),(R Z6554 u98 98),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3242,Z7311,Z3242,Z3242⟩⟩,⟨⟨Z920,(R Z5084 u20 20),Z920,Z920⟩,⟨(R u39 Z1978 39),Z6004,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u60 Z2633 60),(R Z6686 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3501,Z7562,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R Z7774 u104 104),(R u65 Z127 65)⟩,⟨Z1192,(R (R Z5357 u20 20) u27 27),Z1192,Z1192⟩,⟨Z2222,Z6208,Z2222,Z2222⟩,⟨(R Z2839 u103 103),Z6910,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4273 u20 20),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1498 93),(R (R Z5532 u32 32) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),(R Z6420 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,(R Z7144 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4532 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1830,(R (R Z5738 u32 32) u96 96),Z1830,Z1830⟩,⟨(R u113 Z2514 113),Z6584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7365,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5144 u32 32) u96 96),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u39 Z2032 39),Z6038,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2680 u124 124),(R Z6747 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3620,(R (R Z7611 u64 64) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R (R Z7661 u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5234,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2121 109),Z6088,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2757,(R Z6808 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7803 u104 104),(R u65 Z227 65)⟩,⟨Z1304,(R Z5386 u20 20),Z1304,Z1304⟩,⟨(R u12 Z2249 12),Z6268,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7009 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z491,Z4350,Z491,Z491⟩,⟨(R u93 Z1594 93),(R (R (R Z5601 u26 26) u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,(R (R Z6464 u88 88) u104 104),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7217 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z741,Z4602,Z741,Z741⟩,⟨(R Z1869 u104 104),Z5813,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2552 113),(R Z6620 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3372,(R Z7505 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7733 u98 98) u104 104),(R u1 Z42 1)⟩,⟨Z1108,Z5309,Z1108,Z1108⟩,⟨Z2166,(R Z6140 u104 104),Z2166,Z2166⟩,⟨Z2780,(R Z6845 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4148 u32 32) u96 96),(R Z7822 u64 64),(R u72 Z277 72)⟩,⟨Z1406,(R Z5438 u26 26),Z1406,Z1406⟩,⟨(R Z2290 u76 76),Z6365,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z2947 60),Z7082,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4420,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1735,(R (R (R Z5656 u27 27) u32 32) u96 96),Z1735,Z1735⟩,⟨(R Z2433 u103 103),(R Z6535 u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3198,(R Z7266 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4732,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1940,Z5976,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,(R Z7541 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R Z7750 u98 98),(R u1 Z99 1)⟩,⟨Z1155,(R Z5338 u20 20),Z1155,Z1155⟩,⟨Z2204,Z6182,Z2204,Z2204⟩,⟨Z2815,Z6865,Z2815,Z2815⟩⟩,⟨⟨(R u39 Z318 39),Z4216,(R Z7847 u64 64),(R u39 Z318 39)⟩,⟨(R u93 Z1486 93),Z5477,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6390,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2998 u124 124),(R Z7111 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4512 u27 27),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1818,(R (R Z5716 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2493 49),(R Z6560 u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3259,(R Z7324 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z924,(R (R Z5091 u32 32) u96 96),Z924,Z924⟩,⟨(R u39 Z1984 39),Z6012,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2660,Z6694,Z2660,Z2660⟩,⟨Z3531,(R Z7588 u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3825,Z7778,Z139⟩,⟨(R Z1196 u88 88),(R (R (R Z5366 u20 20) u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2229,Z6216,Z2229,Z2229⟩,⟨Z2844,(R Z6951 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4280 u20 20),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),(R (R Z5537 u32 32) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z6428,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3048 u124 124),(R Z7148 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4539 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1834,(R (R Z5743 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2518 113),Z6592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,(R Z7372 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z967,Z5158,Z967,Z967⟩,⟨(R u39 Z2038 39),Z6052,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u113 Z2713 113),Z6755,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,(R Z7617 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z1042,(R (R (R Z5247 u27 27) u32 32) u96 96),Z1042,Z1042⟩,⟨Z2140,Z6102,Z2140,Z2140⟩,⟨Z2768,(R Z6817 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z244,Z3884,(R (R Z7807 u64 64) u104 104),Z244⟩,⟨Z1350,(R Z5401 u20 20),Z1350,Z1350⟩,⟨(R u60 Z2254 60),Z6276,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2893,Z7016,Z2893,Z2893⟩⟩,⟨⟨Z503,(R Z4376 u27 27),Z503,Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5606 u26 26) u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6472 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7231 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z750,Z4656,Z750,Z750⟩,⟨(R u109 Z1905 109),Z5862,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2574 u98 98),(R (R Z6628 u64 64) u104 104),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3382,(R Z7525 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7737 u98 98),(R u65 Z62 65)⟩,⟨Z1127,(R (R (R Z5316 u20 20) u32 32) u96 96),Z1127,Z1127⟩,⟨Z2178,Z6148,Z2178,Z2178⟩,⟨Z2784,Z6850,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z285 72),Z4167,Z7827,(R u72 Z285 72)⟩,⟨(R Z1410 u92 92),(R (R (R Z5443 u27 27) u32 32) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6369 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z2958 60),(R Z7087 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z551,(R (R (R Z4428 u26 26) u32 32) u96 96),Z551,Z551⟩,⟨(R u39 Z1770 39),(R (R (R Z5661 u27 27) u32 32) u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6542 u98 98),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3207,(R Z7270 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5064,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1948,(R Z5984 u88 88),Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z6666,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R (R Z7545 u64 64) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R (R Z7758 u64 64) u98 98),(R u1 Z103 1)⟩,⟨Z1167,(R (R Z5343 u20 20) u26 26),Z1167,Z1167⟩,⟨Z2211,(R Z6194 u98 98),Z2211,Z2211⟩,⟨Z2822,Z6876,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z328 72),Z4240,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1490 93),Z5498,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R Z6400 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3005 60),(R Z7130 u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4516 u32 32) u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1822,(R (R Z5721 u32 32) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2506 113),(R (R Z6568 u64 64) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3292,(R (R Z7342 u64 64) u88 88),Z3292,Z3292⟩⟩,⟨⟨Z928,(R Z5118 u26 26),Z928,Z928⟩,⟨(R u39 Z1993 39),Z6020,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2667,(R Z6706 u64 64),Z2667,Z2667⟩,⟨Z3543,(R Z7597 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3854,Z7784,(R (R Z164 u8 8) u20 20)⟩,⟨Z1200,(R (R (R Z5371 u20 20) u32 32) u96 96),Z1200,Z1200⟩,⟨Z2235,(R Z6230 u64 64),Z2235,Z2235⟩,⟨Z2852,(R Z6973 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z415 1),(R Z4297 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1533 93),Z5542,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6436,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3054 60),Z7155,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z689,(R (R Z4550 u32 32) u96 96),Z689,Z689⟩,⟨Z1838,(R (R Z5749 u32 32) u96 96),Z1838,Z1838⟩,⟨(R u49 Z2523 49),(R Z6599 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7379,Z3328,Z3328⟩⟩,⟨⟨Z971,Z5181,Z971,Z971⟩,⟨Z2047,(R Z6064 u98 98),Z2047,Z2047⟩,⟨(R u113 Z2726 113),Z6760,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3649,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41731 ok41731)
