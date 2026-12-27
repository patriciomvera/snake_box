import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s40083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 1153049058962374692) (lf 57349)) (node (lf 105014031999119) (lf 15033720928) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 85221681618958) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 8707601870102859120652) (lf 6241755165) (lf 6241755165))) (node (node (lf 1122313) (lf 3195235) (lf 9076861030542101807152) (lf 1122313)) (node (lf 11879637129) (lf 9664315408) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943860034904130) (lf 1071941933398343700) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 7231952417295469838350) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370723245044590043142) (lf 1135014318145765392) (lf 1153049061244076102) (lf 81605370723245044590043142)) (node (lf 61026184060943) (lf 8265006123018195828766) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132458639373) (lf 1071965573368102982) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 891794095449096212) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 13087637548) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 900818886755680308) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1153011673687425032) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001695) (lf 1153030366324899862) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 1597579) (lf 3375425) (lf 8707745999584586399782) (lf 1597579)) (node (lf 6510092319) (lf 8264843985735028801552) (lf 6510092319) (lf 6510092319)) (node (lf 8389107741) (lf 85221278613512) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 7305793435686459179020) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476770955) (lf 3424627) (lf 1044936275599687736) (lf 11476770955)) (node (lf 1044936280432230564) (lf 7895981168451274506268) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 90165322481691) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1062927584633421838) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973581) (lf 107212853329948) (lf 140753461166160) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 7527055302971760164908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 140753058881640) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 9076861015148939018260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327059) (lf 1008905283517022260) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 112162400469046) (lf 34638307581975) (lf 34638307581975)) (node (lf 12617996332616565440534) (lf 8560117987306438590472) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3219847) (lf 1153056754604359702) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 1153049059096592422) (lf 10000343173)) (node (lf 1466531) (lf 774698305979777040) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 85221547048972) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 9076842996352382992396) (lf 827459) (lf 827459))) (node (node (lf 81000834017453136398098442) (lf 3539325) (lf 891820483728162884) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 900805692616146972) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 1098969578946330662) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 6125057704176870785044) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957257) (lf 864780749256523806) (lf 5435957257) (lf 5435957257)) (node (lf 11879702673) (lf 918828887218683948) (lf 11879702673) (lf 11879702673)) (node (lf 44535523123217) (lf 6493893499862860808200) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880279) (lf 747680006884605974) (lf 16577880279) (lf 16577880279))) (node (node (lf 188437) (lf 12886237248) (lf 188437) (lf 188437)) (node (lf 135801968320663) (lf 12885540928) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255881) (lf 9002902895471056437256) (lf 15101255881) (lf 15101255881)) (node (lf 3195149) (lf 1153018272636338212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 8560181059691454447664) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 7527091316375616405520) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 85221681266702) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925283) (lf 1153003977508569102) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 918813493921341456) (lf 9076843027138708570180) (lf 112711552835717)) (node (lf 130304812916909) (lf 94568603549726) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 891813891691561016) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 7305703368091958116372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570207763) (lf 783720904101576748) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 7822320302841473335342) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 6124994647185017716744) (lf 16309215443) (lf 16309215443)) (node (lf 1007723) (lf 8781478923887937257494) (lf 1007723) (lf 1007723))) (node (node (lf 1302683) (lf 13691543628) (lf 1302683) (lf 1302683)) (node (lf 466997) (lf 123158724870216) (lf 466997) (lf 466997)) (node (lf 1827027) (lf 1153052355618258952) (lf 1827027) (lf 1827027)) (node (lf 3326245) (lf 891802891542118436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 7231916401692590342182) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 1135030264486920288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 129752774959212) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 7231916387398939181068) (lf 16980386013) (lf 16980386013))) (node (node (lf 9731907719) (lf 3211625) (lf 882806687403638840) (lf 9731907719)) (node (lf 15637733513) (lf 123154966773776) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 882790749182656534) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 7305793436785970806798) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 774708756574732316) (lf 9076897071433748742214) (lf 96216999387271)) (node (lf 61026049777679) (lf 7896107270340352737310) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 127550328799259) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395719213236274) (lf 9076689878363098628116) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117110136283269) (lf 918841538044854318) (lf 117110136283269) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 9298059832039456702516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 8707610875103090622472) (lf 16443416773) (lf 16443416773)) (node (lf 140753999085758) (lf 1098960780235767830) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8560181054193896308774) (lf 1089541)) (node (lf 4362313745) (lf 6420178585559972954128) (lf 4362313745) (lf 4362313745)) (node (lf 16980123837) (lf 1098963530357309448) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 9002893890470824935436) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3408249) (lf 1107986671322398776) (lf 13624500363)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 1062939682415673380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 9076842997451894620174) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 9003074085033454960744) (lf 26939175854089)) (node (lf 35737416622125) (lf 7527082324569524437036) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806735) (lf 1108015261108060268) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 6125057705276382412822) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532435) (lf 864791194952532022) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 117659958689846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134471) (lf 7305793433487435923464) (lf 14430134471) (lf 14430134471)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 828759093828583472) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 7527055287578597376016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 1098963530625744908) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787531) (lf 878287698908119056) (lf 9002902928456405270596) (lf 112709673787531)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 828759098861748272) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 7305649324896429572116) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015053) (lf 918841536971112478) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 11543363628) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 5534689829625983565832) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577650871) (lf 6789194535126662774806) (lf 16577650871) (lf 16577650871))) (node (node (lf 466967) (lf 1135012667535679552) (lf 466967) (lf 466967)) (node (lf 9076626847213796245654) (lf 117660629778496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14363033800) (lf 1062924286098538504) (lf 14363033800) (lf 14363033800)) (node (lf 3326223) (lf 8560118002699601379364) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 9076689893756261417008) (lf 4765048839)) (node (lf 12282355879) (lf 864770298527350800) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620096901296) (lf 1098963530759962638) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 7231862345302922264590) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 89619861979152) (lf 1153051260133146692) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 7527082316872943042590) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1071957876786708536) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598572) (lf 1153018271562596372) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 1008901980485697582) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675216444) (lf 7305793441184017317910) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1946329101) (lf 116553870327875) (lf 1946329101) (lf 1946329101)) (node (lf 12953526455) (lf 117661435084876) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 639588118269378572) (lf 1728667) (lf 1728667)) (node (lf 3260711) (lf 9002902910864219226148) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 9002803832771928522790) (lf 1335429)) (node (lf 2080612369) (lf 6346382602065745772560) (lf 2080612369) (lf 2080612369)) (node (lf 1548349) (lf 698139315229851656) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 9002803818478277361676) (lf 14832803997) (lf 14832803997))) (node (node (lf 110510650499205) (lf 3195245) (lf 1153029269094957112) (lf 110510650499205)) (node (lf 12416491657) (lf 7526983236581629083676) (lf 12416491657) (lf 12416491657)) (node (lf 117111478853765) (lf 1062934734277804054) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8781532962685419290638) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 878297595318222876) (lf 1099005860212703312) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 9298077834343338311710) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 130852286480464) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 1098959680724140052) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 13087653934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 7231916385199915925512) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249050849) (lf 9003056025554968707094) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1044926379995037734) (lf 4630585349)) (node (lf 794641) (lf 711647911196475408) (lf 794641) (lf 794641)) (node (lf 12684992669) (lf 698139315498287116) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 9002902897670079692812) (lf 1826975) (lf 1826975))) (node (node (lf 42333143932939) (lf 3187075) (lf 9076843020541638803512) (lf 42333143932939)) (node (lf 15772000427) (lf 7379562406379015110684) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 792724804284579878) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 6493929535256949604372) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 13087506460) (lf 1153056760107286632) (lf 44533509398543)) (node (lf 11215908654132681342992) (lf 100067101294636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 61028197523471) (lf 1108016360619688046) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513980596) (lf 7305649325995941199894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782210711) (lf 12215148598) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 8265042170506912530496) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038103) (lf 8781532959386884407304) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 7231916400593078714404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 7305793455477668479024) (lf 13221798021)) (node (lf 11611185285) (lf 7084360451406527102992) (lf 11611185285) (lf 11611185285)) (node (lf 1564831) (lf 738668406630473742) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 7305577264003856629774) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720901) (lf 774708755769425936) (lf 1062957271447371844) (lf 86321394720901)) (node (lf 97318390292621) (lf 9298113862040845713436) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 96767425773616) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 9002749779680795328532) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724123619464) (lf 963857187447791646) (lf 79724123619464) (lf 79724123619464)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 7305577260705321746440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986815033) (lf 8707655918795945803798) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825377289) (lf 109964249645128) (lf 3825377289) (lf 3825377289)) (node (lf 35737953558581) (lf 918844280381472840) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 140746615816200) (lf 761939) (lf 761939)) (node (lf 3490077) (lf 1153022670682914852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 1071953475720052784) (lf 13355786375)) (node (lf 15503515783) (lf 9298023783451228373008) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 747682760227078164) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 8781388847497343172622) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 963849490866397200) (lf 1062958370958999622) (lf 1171471)) (node (lf 8707655931444491223180) (lf 9297969747952281223198) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053954476615417994) (lf 1044942876092203076) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413527748780) (lf 9002839851673342902292) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1946329107) (lf 918828892922937388) (lf 1946329107) (lf 1946329107)) (node (lf 101716973740197) (lf 9298167915131978907694) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 8781325793804024987656) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719069) (lf 9002893895968383074326) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 846763051944411276) (lf 1597518) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499739) (lf 15033172046) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 1153002877862707212) (lf 6510321749) (lf 6510321749)) (node (lf 3391789) (lf 1062939679261327396) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 9002839861568947552294) (lf 1335431)) (node (lf 532511) (lf 7084252365015470014480) (lf 532511) (lf 532511)) (node (lf 4094074925) (lf 792718755695558664) (lf 4094074925) (lf 4094074925)) (node (lf 9298167940976408625308) (lf 8560117989505461846028) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1138699) (lf 3244399) (lf 8781541992974418231352) (lf 1138699)) (node (lf 15637881009) (lf 9297870667660967264284) (lf 15637881009) (lf 15637881009)) (node (lf 7822338331541218279556) (lf 792723704772952100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 8560181040999756775438) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206245908614) (lf 864776894858919964) (lf 1099008059235991632) (lf 783713206245908614)) (node (lf 131403384971407) (lf 9298113863140357341214) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464516) (lf 1062977065811017832) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 64329148440629) (lf 9003056024455457079316) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 2080563219) (lf 918841538447507508) (lf 2080563219) (lf 2080563219)) (node (lf 31339772698647) (lf 8265006136212335362102) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003847) (lf 1153018270757289992) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304157438144) (lf 9076861016248450646038) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 1107976775717748774) (lf 2483200005)) (node (lf 319523) (lf 6715389541134645952528) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 792718755963994124) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 1071933684510752780) (lf 17248821469) (lf 17248821469))) (node (node (lf 42334217805837) (lf 3416479) (lf 1153051259327840312) (lf 42334217805837)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 91269867634726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 8559964871516177481748) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 774708756708950046) (lf 1153056760375722092) (lf 3288473613)) (node (lf 11879702701) (lf 105564659515436) (lf 11879702701) (lf 11879702701)) (node (lf 44535523156041) (lf 6789032397843495747592) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 9076536757075279380502) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 954868679756505152) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802102669463) (lf 7896125303430559924288) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 891787498379329544) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 8707655926492527198244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 8781532981377116962864) (lf 1543577607)) (node (lf 99517413499013) (lf 98965710602256) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 792718756098211854) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 6493929531958414721038) (lf 1892547) (lf 1892547))) (node (node (lf 112710479126669) (lf 878297594512916496) (lf 140750642348100) (lf 112710479126669)) (node (lf 130303739125901) (lf 138548935098396) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512009) (lf 1098975076504469552) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 747678907372978196) (lf 1941613) (lf 1941613))) (node (node (lf 96766755176584) (lf 10603749406) (lf 96766755176584) (lf 96766755176584)) (node (lf 12282388627) (lf 7379517380278345973806) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8781316786604770230280) (lf 5839167571) (lf 5839167571)) (node (lf 206716105719864) (lf 7231952421693516349462) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 237595) (lf 954875276826345539) (lf 237595) (lf 237595)) (node (lf 4362543159) (lf 13422411848) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 8781713103371979554824) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 8707745998485074772004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 8707908134668730171440) (lf 11208417415)) (node (lf 12416508069) (lf 918813494055895056) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 891797948303196180) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 747675608838094862) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863667727) (lf 10939924496) (lf 140750776565830) (lf 43433863667727)) (node (lf 1433647) (lf 819741998834958366) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1107993270875504708) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 8560172037099036901396) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573477) (lf 7822284277342989189172) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509764628) (lf 7231862342004387381256) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153060609204125884) (lf 8560181045397803286550) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414155484147122316) (lf 1135023665269669972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 138552693194836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 6789140486433576091660) (lf 6241820749) (lf 6241820749)) (node (lf 3408175) (lf 140748494864420) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 9076861023945032040484) (lf 90117)) (node (lf 122606218043535) (lf 15033172035) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564851) (lf 90170356359204) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 9002749775282748817420) (lf 8389369885) (lf 8389369885))) (node (node (lf 4899020807) (lf 3228003) (lf 1153051258790969392) (lf 4899020807)) (node (lf 15637815463) (lf 116557896908816) (lf 15637815463) (lf 15637815463)) (node (lf 97926090784102505085681668) (lf 738675561106538518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 7305739393590442262542) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 734173611149213724) (lf 9003074066341757288518) (lf 87420906365067)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1098987171132375110) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 8560181044298291658772) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 1135001675037114412) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 7822320306140008218676) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 7231871349203642138632) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248936159) (lf 1044917583902015510) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1335443) (lf 3408193) (lf 9002893904764476096550) (lf 1335443)) (node (lf 237585) (lf 85771570872336) (lf 237585) (lf 237585)) (node (lf 12953559221) (lf 1044920334828765192) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 882782498147827724) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3252619) (lf 1062950674377605176) (lf 13624254603)) (node (lf 1044931881714614408) (lf 94568469331996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 47834058006599) (lf 90170356006948) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 1071934784022380558) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854093) (lf 954848888547205148) (lf 1108019656671526992) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 783720898397323308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097415308) (lf 1071986464089030764) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664576213) (lf 1153051256911921172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984211) (lf 12080930868) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 963870381587415094) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 8707691939896383438856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 9076861025044543668262) (lf 11074084997)) (node (lf 1351717) (lf 7822194185559232315408) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 1044920335097200652) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 1153049057351761932) (lf 827427) (lf 827427))) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 8560181070686570725444) (lf 81000834017453136398098436)) (node (lf 59926672416805) (lf 8265042150715703230492) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 1107976778201088038) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 6493992585651732906004) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 864777994370547742) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751783057) (lf 7822338316140471222316) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750412305) (lf 7231763262812585050120) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 8707610882799672016918) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675913) (lf 12885450816) (lf 1543675913) (lf 1543675913)) (node (lf 7010591510958326464662) (lf 1135012667535769664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239497) (lf 9076689871766028861448) (lf 15101239497) (lf 15101239497)) (node (lf 3244301) (lf 7231952429390097743908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 8707755012281399296048) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 100065222246416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 1044920335231418382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 6125057700878335901710) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 918823943845543952) (lf 1153049061109858372) (lf 112711552966797)) (node (lf 130304007577741) (lf 783713201815928862) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012041) (lf 101165472284728) (lf 15638012041) (lf 15638012041)) (node (lf 130307497500845) (lf 792714903646765076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 109962840309806) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 6493929528659879837704) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 9002839852772854530070) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 13690830915) (lf 1269907) (lf 1269907)) (node (lf 532537) (lf 138551887888456) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 1153055654153191432) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 8560181053094384680996) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 7305703377987562766374) (lf 1106053)) (node (lf 999903581552459918) (lf 16912769148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 130852286586990) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 7305703363693911605260) (lf 15101304989) (lf 15101304989))) (node (node (lf 110510650499207) (lf 3228009) (lf 8560172056890246201400) (lf 110510650499207)) (node (lf 12416589989) (lf 138548129792016) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 891797948437413910) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 882783597659455502) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 774704902311346204) (lf 1153055658313941062) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 109961766567966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 127553751547984) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 1153030366190682132) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 95668451000366) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 9002758780282980319240) (lf 14295802005) (lf 14295802005)) (node (lf 140753998954686) (lf 1107967979624726550) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8707755006783841157158) (lf 872488965)) (node (lf 6509797393) (lf 7084261372214724771856) (lf 6509797393) (lf 6509797393)) (node (lf 12685058221) (lf 1107970729612066824) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 891789697402585100) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 140749837041720) (lf 7453250302387237781643)) (node (lf 3154468875) (lf 9297969746852769595420) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 1071946881670430756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 9003074035555431710734) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898505) (lf 1008913529384468508) (lf 9076861061328427384936) (lf 44531361898505)) (node (lf 26941189365777) (lf 7822230229749414133804) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028197556295) (lf 1108015258960576620) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664330421) (lf 6493992586751244533782) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145171) (lf 900819991971561526) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650899) (lf 882780299124572168) (lf 16577650899) (lf 16577650899)) (node (lf 3514795) (lf 747687703466000420) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 8707691961886615994416) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 783705505234534416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564855) (lf 1107970729880502284) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 5534689832924518449166) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 734173610343907344) (lf 9076689904751377694788) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 963856087936253980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 828759096714264624) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 738671708118220820) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 89620801503262) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460881) (lf 116559775957036) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502292552) (lf 6051198663690790535176) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1112522164304265398) (lf 7231916392896497319958) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825393673) (lf 918844280247222307) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651826838) (lf 9298122889031309770816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034138824) (lf 1071931485487497224) (lf 15034138824) (lf 15034138824)) (node (lf 3277077) (lf 8707691955289546227748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 1153030368069730352) (lf 9597689991)) (node (lf 11745419399) (lf 7822284257551779889168) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 1107970730014720014) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 7305649321597894688782) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582794) (lf 79170072240144) (lf 1153055658179723332) (lf 7527046286980976582794)) (node (lf 130304812884109) (lf 810734799580200990) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214667) (lf 1107986673805738040) (lf 5302214667) (lf 5302214667)) (node (lf 1067481769849749676) (lf 828743700665794580) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 675614716265152520) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050138345532) (lf 882787995705966614) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663780156267462668) (lf 117653516173379) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 123158993305676) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 5534689831825006821388) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 9076689887159191650340) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 9076590809066900946982) (lf 1597573)) (node (lf 4362330141) (lf 6420169578360718196752) (lf 4362330141) (lf 4362330141)) (node (lf 4362575925) (lf 698140414741495816) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 9076590794773249785868) (lf 16980353229) (lf 16980353229))) (node (node (lf 13490004101) (lf 3244397) (lf 891813886658396216) (lf 13490004101)) (node (lf 15637880997) (lf 7895918118056491204636) (lf 15637880997) (lf 15637880997)) (node (lf 125908377247941) (lf 1071941933532561430) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 9002893891570336563214) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 810737553593761820) (lf 1108013059601662032) (lf 711647915559436422)) (node (lf 131403519221927) (lf 963857187447881758) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 134150821412944) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 1107966880113098772) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 864790095440904244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 7305703361494888349704) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249050817) (lf 9076843001849941131286) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1062940778772955174) (lf 1409392645)) (node (lf 794689) (lf 86871082516496) (lf 794689) (lf 794689)) (node (lf 16980091053) (lf 698140415009931276) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 9076689873965052117004) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3219847) (lf 1153049060304551992) (lf 24740957921293)) (node (lf 11745452171) (lf 7527136358968959959068) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 828753601303609382) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 7231799298206673846292) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 1134996726765027356) (lf 9076870070726705397868) (lf 1140957193)) (node (lf 1369121227842879504) (lf 7527136367765052981292) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 100948774286038799349235726) (lf 1108019659154571380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135041812513849524) (lf 738672807629848598) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782145159) (lf 918839888039215168) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505339063) (lf 109964048269376) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650887) (lf 9002893888271801679880) (lf 16577650887) (lf 16577650887)) (node (lf 3211529) (lf 7305703376888051138596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3293521) (lf 882802289357127728) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 7379508356586416799760) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 666610815545278478) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 774698305241579536) (lf 1071964470836330564) (lf 95117487743109)) (node (lf 130304007577771) (lf 117658213859356) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 1044931880975925296) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1153011674492731412) (lf 16040943787) (lf 16040943787))) (node (node (lf 792713258540826760) (lf 1008895937332641822) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 138550008840236) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502259728) (lf 666607517010395144) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7852597305) (lf 8781442895090918227990) (lf 7852597305) (lf 7852597305))) (node (node (lf 466953) (lf 13423370312) (lf 466953) (lf 466953)) (node (lf 3825655861) (lf 954873077803106376) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 8707908112678497615880) (lf 761883) (lf 761883)) (node (lf 3359007) (lf 7305793448880598712356) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1098975073886928944) (lf 10134610055)) (node (lf 127005875364007) (lf 7527172381168909221904) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 792718756500865044) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9002749776382260445198) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603766799) (lf 1008895936393117712) (lf 1071965570347958342) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 7084369466302363254814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1062957274601717828) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1153022669609173012) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 918841537910636588) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740181) (lf 138550143057966) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 9002686722688942260232) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141304224653533) (lf 9076680872263355498518) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990878240020267148) (lf 963886874261880899) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 16912449614) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 8707538819708075819020) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 1071946878650286116) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 7305793449980110340134) (lf 1597575)) (node (lf 794655) (lf 7379400270195359711248) (lf 794655) (lf 794655)) (node (lf 8389107765) (lf 828747552714588168) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 8707691942095406694412) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3285391) (lf 9002902921859335503928) (lf 1006739467)) (node (lf 15637815433) (lf 6641602571436743295004) (lf 15637815433) (lf 15637815433)) (node (lf 8412634141899923931268) (lf 828752501791981604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 8707754993589701623822) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 878307490923020316) (lf 1108015258624950352) (lf 783713206178758790)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 1071984265065775208) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566549) (lf 9076843000750429503508) (lf 8389566549) (lf 8389566549))) (node (node (lf 3691241495) (lf 98966985883700) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 105565330604086) (lf 65424767508519) (lf 65424767508519)) (node (lf 47834326425623) (lf 7231952413996934955016) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 1153051257046138902) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 140748629082150) (lf 4630683653)) (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 828747552983023628) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1107962482066587660) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 9003083065844430651448) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1044926383417786406) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8707538824106122330132) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 774706001822973982) (lf 1153056760912593012) (lf 5435957261)) (node (lf 106114751783085) (lf 7527172396562072010796) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 7305541231908302716936) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 1153011674626949142) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 963875879145463872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418983) (lf 112163071557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 8560181037701221892104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3358987) (lf 8781442902787499622436) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 9002893910262034235440) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 828747553117241358) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 675618014800035854) (lf 1892515) (lf 1892515))) (node (node (lf 112711552868493) (lf 864780748316999696) (lf 8707908145663846449220) (lf 112711552868493)) (node (lf 97318390243469) (lf 6641602572536254922782) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 1107982275759226928) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 9002758786880050085908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 100067235512366) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 9002677715489687502856) (lf 14430150867) (lf 14430150867)) (node (lf 206715971502136) (lf 7305739397988488773654) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 253979) (lf 963882476215304259) (lf 253979) (lf 253979)) (node (lf 466999) (lf 116561655005256) (lf 466999) (lf 466999)) (node (lf 1810643) (lf 9003074032256896827400) (lf 1810643) (lf 1810643)) (node (lf 3227941) (lf 8781532974780047196196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 9076843016143592292400) (lf 13355901063)) (node (lf 11208532105) (lf 7822338300747308433424) (lf 11208532105) (lf 11208532105)) (node (lf 1613893) (lf 85222083919892) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7231916388498450808846) (lf 6778560549) (lf 6778560549))) (node (node (lf 81604190059559036492267526) (lf 9664225296) (lf 8707908146763358076998) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 100066161770526) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 108862053679174) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627121710) (lf 8707745989688981749780) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 105565196386356) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916741) (lf 7305649318299359805448) (lf 14295916741) (lf 14295916741)) (node (lf 1153060608667254972) (lf 8707754997987748134934) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1302559) (lf 1135023662652096579) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 123159664394326) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 7231862344203410636812) (lf 8389369941) (lf 8389369941)) (node (lf 3440943) (lf 8707908128071660404772) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 1153055656032239652) (lf 90119)) (node (lf 855771350710796430) (lf 15033983072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 96767426125872) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 747674509326467084) (lf 15101305045) (lf 15101305045))) (node (node (lf 4899086345) (lf 3342691) (lf 1153055656837546032) (lf 4899086345)) (node (lf 12416508041) (lf 9298113855443775946768) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 747682760361295894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 828740402130911246) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387275) (lf 711654507528044572) (lf 9076861042636729712710) (lf 96216999387275)) (node (lf 61026049810471) (lf 9298023791147809767454) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 1107994370387132486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990771) (lf 8707754996888236507156) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 900815593925050414) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460757) (lf 8265042163909842763828) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482325) (lf 7305658325498614562824) (lf 16443482325) (lf 16443482325)) (node (lf 17248936127) (lf 1062931982679932950) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1153029267886997542) (lf 1597587)) (node (lf 532509) (lf 9297861653864642740240) (lf 532509) (lf 532509)) (node (lf 12953559213) (lf 1062934733338279944) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 8560172032700990390284) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476787339) (lf 3277175) (lf 1071957873766563896) (lf 11476787339)) (node (lf 1044936280432230536) (lf 95667980976156) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630687948871) (lf 90168208523300) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1107963581578215438) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898509) (lf 954870333855924252) (lf 140753863868496) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 8264925065921484406828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 1099008061853302892) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576181) (lf 9076897043945958047764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84023517546408279781031942) (lf 12080144436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 12214452278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 8781478916191355863048) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3416479) (lf 6789149506826970382372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 7231952435987167510576) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 94567664025616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581247) (lf 1062934733606715404) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 9003074034455920082956) (lf 876647) (lf 876647))) (node (node (lf 86321394720907) (lf 734172510832263184) (lf 8707755023276515573828) (lf 86321394720907)) (node (lf 59926672416781) (lf 109961632350236) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 140748629696550) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 6789140490831622602772) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 878307491057238046) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 112161729380396) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 639585919246123016) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 8781397859094644441110) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825393685) (lf 13087801408) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651925158) (lf 116561118134336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159665344712) (lf 1153030365385375752) (lf 123159665344712) (lf 123159665344712)) (node (lf 3162383) (lf 7305739405685070168100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 8781541988576371720240) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 7379562399781945344016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 1062934733740933134) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 6493992582353198022670) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 918813493921603600) (lf 9003074065242245660740) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 95668115193886) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 1044936279022436408) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 8707655917696434176020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 9298059828740921819182) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 6789077433839769534472) (lf 16309182611) (lf 16309182611)) (node (lf 14020088513050675347548) (lf 9076626829067826954262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 13691805772) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 13690847308) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1153056753664835592) (lf 1826971) (lf 1826971)) (node (lf 3211559) (lf 8707755005684329529380) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 792724799251415078) (lf 1138821)) (node (lf 8191210140077751713934) (lf 16912449603) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 698134917183275016) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 792710505600253964) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490004103) (lf 3309929) (lf 8707746009480191049784) (lf 13490004103)) (node (lf 11879620745) (lf 6346391615862070296604) (lf 11879620745) (lf 11879620745)) (node (lf 125907840344261) (lf 85222218137622) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 8560172033800502018062) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 878296495806578716) (lf 1153056757825585222) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 7822338308443889827870) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 127551604064336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 1044916484390387732) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 107214061289518) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759956) (lf 12080234548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 1153012773199069192) (lf 16443416725) (lf 16443416725)) (node (lf 140753462083774) (lf 140747555340310) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 9076689888258703278118) (lf 1409359877)) (node (lf 6510092317) (lf 7379409277394614468624) (lf 6510092317) (lf 6510092317)) (node (lf 12685058205) (lf 140747891343368) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 8560181039900245147660) (lf 1827031) (lf 1827031))) (node (node (lf 1155085) (lf 3449251) (lf 8707908139066776682552) (lf 1155085)) (node (lf 11745468587) (lf 7084369465202851627036) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 1098968479434702884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 9076861011850404134926) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473615) (lf 10940022812) (lf 9076897090125446414440) (lf 3288473615)) (node (lf 35737416622097) (lf 98967589650476) (lf 35737416622097) (lf 35737416622097)) (node (lf 61029271330887) (lf 140753327317100) (lf 61029271330887) (lf 61029271330887)) (node (lf 134705544077493) (lf 6789140491931134230550) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488007) (lf 954863182198366262) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134423) (lf 8560172030501967134728) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 9002839867066505691184) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 7895990169053459496976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 698139315632504846) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 6051198666989325418510) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 711647910458277904) (lf 1153030369411907652) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 10469621788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 882802294390292528) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 8560027921910960783380) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 86866653634590) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 9298113870836938735660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 6493920521460625080328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986913385) (lf 7305703369191469744150) (lf 7986913385) (lf 7986913385))) (node (node (lf 172041) (lf 918844288233209928) (lf 172041) (lf 172041)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034122440) (lf 1098953083654373384) (lf 15034122440) (lf 15034122440)) (node (lf 3277079) (lf 8781478931584518651940) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 1044931877553176624) (lf 10134560903)) (node (lf 12282290311) (lf 8265006115321614434320) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 698140415546802196) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 738668409583337486) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 107212048023568) (lf 1153056757691367492) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 7822230222052832739358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 891820488761327684) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930401964) (lf 8560117993903508357140) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 864785690951942188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 117659421818926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 8559964864919107715080) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852565098911132447113276) (lf 8560172038198548529174) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386137229) (lf 1335374) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565532897460) (lf 138552156323916) (lf 105565532897460) (lf 105565532897460)) (node (lf 999920077649821850) (lf 6789068428839538032652) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3326247) (lf 1153030367264423972) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 7231952430489609371686) (lf 1138823)) (node (lf 6509813789) (lf 6641530507245635469328) (lf 6509813789) (lf 6509813789)) (node (lf 4362575917) (lf 738675560167014408) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 7231952416195958210572) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490069641) (lf 3309933) (lf 8560181064089500958776) (lf 13490069641)) (node (lf 15637717129) (lf 8264852999531353325596) (lf 15637717129) (lf 15637717129)) (node (lf 117111747289221) (lf 1107970730551590934) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 1153029266276384782) (lf 7986815079) (lf 7986815079))) (node (node (lf 783705509597364358) (lf 819744752848519196) (lf 140753058463824) (lf 783705509597364358)) (node (lf 131403519221903) (lf 10603839518) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 135250333057104) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019665060905138) (lf 140747421122580) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 954862087519248516) (lf 864790088998453300) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 792708306576998408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 1153049058022850582) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 1071947978161913894) (lf 2483134469)) (node (lf 6510092305) (lf 6420241635954756255760) (lf 6510092305) (lf 6510092305)) (node (lf 16980091037) (lf 738675560435449868) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 1044912086343876620) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3375485) (lf 9003074058645175894072) (lf 42333143965709)) (node (lf 15772016811) (lf 864776895597117468) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 882796796832153638) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 7305586274501646270484) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175837705) (lf 1134992876326379548) (lf 9076897092324469669996) (lf 26939175837705)) (node (lf 1369129474381430800) (lf 864785691690139692) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 100949364644900102929465358) (lf 5239505895649074839560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1103514964915290292) (lf 8560027923010472411158) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 819742003734659206) (lf 918839882200670272) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 918839882334961728) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 9076680864566774104072) (lf 14430036119) (lf 14430036119)) (node (lf 3227913) (lf 792723699739787300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3342673) (lf 8560172052492199690288) (lf 1105927)) (node (lf 12148056197) (lf 7527082309176361648144) (lf 12148056197) (lf 12148056197)) (node (lf 4362543153) (lf 738668412469018638) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 6051207674188580175886) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 878296495001272336) (lf 1098986069003206724) (lf 112709673787525)) (node (lf 95119232770189) (lf 9298122869240100470812) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 1062946279485440048) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 7231871355800711905300) (lf 15772246187) (lf 15772246187))) (node (node (lf 96766755192972) (lf 1008913529518686238) (lf 96766755192972) (lf 96766755192972)) (node (lf 12148170899) (lf 7379508373079091216430) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 8559955857719852957704) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716105818168) (lf 9076590800270807924758) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1261038683465875464) (lf 112161125417036) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 3825655861) (lf 963880277192065096) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 9076842994153359736840) (lf 778323) (lf 778323)) (node (lf 3490079) (lf 882795692287361060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1107982273275887664) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 900799095546380304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 828747553519894548) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9076536752677232869390) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 1008913528579162128) (lf 1098987168514834502) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 7379517371482252951582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 1071964473856475204) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076637231) (lf 7305793440084505690132) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3557007381) (lf 94568939372588) (lf 3557007381) (lf 3557007381)) (node (lf 134702591025331) (lf 7084369478396991160372) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200348022960848916) (lf 1153003977105915912) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141304224653501) (lf 1153029266813255702) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282651873428) (lf 14227767363) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516139) (lf 117661971955796) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1153003977374351372) (lf 8389402717) (lf 8389402717)) (node (lf 3506477) (lf 1098968476817162276) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 882796791798988838) (lf 1204363)) (node (lf 4362330129) (lf 7526974222785304559632) (lf 4362330129) (lf 4362330129)) (node (lf 4094009373) (lf 882790748243132424) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 9002839847275296391180) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3342703) (lf 9076689898154307928120) (lf 80396297311661228071944203)) (node (lf 15637880969) (lf 7379472334386467536924) (lf 15637880969) (lf 15637880969)) (node (lf 8412670170696942895236) (lf 882795697320525860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 9076689875064563744782) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 918841536836894748) (lf 140753326932048) (lf 1187857)) (node (lf 7010555477762724118670) (lf 123155906297886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062962225558880396) (lf 1099005862830047336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566517) (lf 1153049057888632852) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838725143) (lf 954862087988478004) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508503) (lf 900819986267308086) (lf 65424767508503) (lf 65424767508503)) (node (lf 65427317907527) (lf 7305739390291907379208) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 1153052356557783062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 8707908129171172032550) (lf 4630814725)) (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 882790748511567884) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 140746884251660) (lf 843877) (lf 843877))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 1153055657374416952) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9298023790048298139676) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 1062940781927301158) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 9002686729286012026900) (lf 7047258185) (lf 7047258185))) (node (node (lf 44533509398541) (lf 878296495940796446) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526737) (lf 7822320301741961707564) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523155985) (lf 630578719991365640) (lf 44535523155985) (lf 44535523155985)) (node (lf 65428660084791) (lf 6494001593950499291158) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 963870386419851398) (lf 1008911880586788928) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135801968418967) (lf 9298077853035035983936) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255893) (lf 8707754990291166740488) (lf 15101255893) (lf 15101255893)) (node (lf 3440907) (lf 9002803831672416895012) (lf 3440907) (lf 3440907)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 1153029268558086192) (lf 4764803079)) (node (lf 1368103) (lf 7084369458605781860368) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 882790748645785614) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 8707538820807587446798) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 864770297789153296) (lf 8781695121958818873412) (lf 95118293049477)) (node (lf 130304007577765) (lf 7084324430306089467934) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 140749300785200) (lf 15638012101) (lf 15638012101)) (node (lf 13429720636300764741676) (lf 6789194534027151147028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 105564793733166) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 1153002877594271752) (lf 16309199059) (lf 16309199059)) (node (lf 1024123) (lf 828744800177422358) (lf 1024123) (lf 1024123))) (node (node (lf 221195) (lf 1008918477656555596) (lf 221195) (lf 221195)) (node (lf 4362543157) (lf 9298113886230101524552) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 9076861008551869251592) (lf 1810635) (lf 1810635)) (node (lf 3260709) (lf 9076680879959936892964) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8781713125362212110384) (lf 13356032135)) (node (lf 15637733541) (lf 112159850332176) (lf 15637733541) (lf 15637733541)) (node (lf 46734412161093) (lf 1044920335634071572) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 7305703364793423233038) (lf 15906709733) (lf 15906709733))) (node (node (lf 81605370651179753903570950) (lf 13087408144) (lf 9003056051943247773766) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 7379562407478526738462) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1044943975603830854) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 9002893894868871446548) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 83418980840616371454885892) (lf 11544059948) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447573) (lf 9298023803242437673012) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416787) (lf 738665111048454152) (lf 16443416787) (lf 16443416787)) (node (lf 1139544861982818492) (lf 9002902903167637831702) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2080563215) (lf 14362001475) (lf 2080563215) (lf 2080563215)) (node (lf 1548467) (lf 138552827412566) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 7305649320498383061004) (lf 6241820701) (lf 6241820701)) (node (lf 3457327) (lf 9003056033251550101540) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548871) (lf 3309873) (lf 6789194543922755797030) (lf 548871)) (node (lf 999886538786652302) (lf 1135030262339436640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 10402881616) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 6789194529629104635916) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 7305793459875714990136) (lf 9740205138888510980100)) (node (lf 15637880999) (lf 117657408552976) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 792718756635082774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 8781478919489890746382) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 1153052359779008582) (lf 87420906365063)) (node (lf 34637770711055) (lf 900806792127774750) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 140750777180230) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 9002902902068126203924) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 918829992434565166) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803989) (lf 747672310303211528) (lf 14832803989) (lf 14832803989)) (node (lf 140753999085790) (lf 1071939182068891670) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 891803991053746214) (lf 7158066364012550996100)) (node (lf 794653) (lf 6346391609265000529936) (lf 794653) (lf 794653)) (node (lf 12953559197) (lf 1071941932593037320) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 8707745985290935238668) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3375481) (lf 1098979471933440056) (lf 13624270987)) (node (lf 1044936280432214152) (lf 7822230220953321111580) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98530627489893313900199942) (lf 1044925283906158628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927463) (lf 140747018469390) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973577) (lf 963856087936163868) (lf 140753998102608) (lf 1140973577)) (node (lf 1450033) (lf 95669054717996) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 1108015258624950299) (lf 44535523106831) (lf 44535523106831)) (node (lf 134706483601589) (lf 1153055654958497812) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488019) (lf 1135006073083625524) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 116560447045686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248573974) (lf 9002839845076273135624) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3449251) (lf 7231871364596804927524) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 7305739412282139934768) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 7379481334988652527632) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 1071941932861472780) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 9076861010750892507148) (lf 843843) (lf 843843))) (node (node (lf 95117487743115) (lf 702640711203520528) (lf 8781541999571487998020) (lf 95117487743115)) (node (lf 33538124849165) (lf 918820091125661724) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259986953) (lf 828759092217905179) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 7231862348601457147924) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 918821190502998046) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 9298077842039919706156) (lf 11879686289) (lf 11879686289)) (node (lf 44535388905489) (lf 8707502788712033533960) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781943) (lf 1153012774138593302) (lf 16577781943) (lf 16577781943))) (node (node (lf 188425) (lf 1135012670153392192) (lf 188425) (lf 188425)) (node (lf 9076653869361651925142) (lf 9298113881832055013440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034138836) (lf 1044909887320621064) (lf 15034138836) (lf 15034138836)) (node (lf 3244303) (lf 828752496758816804) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 9002902917461288992816) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 7527136352371890192400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231119024) (lf 1071941932995690510) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 6789140487533087719438) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 918841536031588368) (lf 9076861041537218084932) (lf 7526974222789667537028)) (node (lf 130304812884133) (lf 7084360459103108497438) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1062950677531951160) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 9002803822876323872788) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 810742495423397932) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 7231799291609604079624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020088513050675347516) (lf 1153022669743390742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 1135019264605519939) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 116561923440716) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 6493893502061884063756) (lf 1728715) (lf 1728715)) (node (lf 3227943) (lf 8781541981979301953572) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 8707655927592038826022) (lf 1204357)) (node (lf 253981) (lf 16913031292) (lf 253981) (lf 253981)) (node (lf 855787295240175770) (lf 698136016694919176) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353237) (lf 8560081960708442816524) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731907717) (lf 3342697) (lf 9002893914660080746552) (lf 9731907717)) (node (lf 15637815461) (lf 7084261378811794538524) (lf 15637815461) (lf 15637815461)) (node (lf 112713432342661) (lf 1044920335768289302) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 8707745986390446866446) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 783715955829489692) (lf 1062977062656868432) (lf 96217938911367)) (node (lf 97318524510351) (lf 112160789856286) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 129752774836304) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 1062930883168305172) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087519248530) (lf 11678277678) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 6789194527430081380360) (lf 121510330671253) (lf 121510330671253)) (node (lf 135255903944894) (lf 8707908120375079010326) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1153030367398641702) (lf 2483101701)) (node (lf 532497) (lf 7526983229984559317008) (lf 532497) (lf 532497)) (node (lf 16980091061) (lf 698136016963354636) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 8707754992490189996044) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888523) (lf 3506553) (lf 9003056044246666379320) (lf 24740957888523)) (node (lf 11611234443) (lf 100066027552796) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 1107975678689460260) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 6051207677487115059220) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957263) (lf 10469531676) (lf 1153055660595642472) (lf 5435957263)) (node (lf 35737416605713) (lf 7527091331768779194412) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232104501263) (lf 1099009161364930670) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135041812513980628) (lf 7231862349700968775702) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118208171532423) (lf 1008906383028650038) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 900825483825446976) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038151) (lf 8707745983091911983112) (lf 14967038151) (lf 14967038151)) (node (lf 3383707) (lf 6789194542823244169252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 9076626843361478115376) (lf 13221666949)) (node (lf 12148121765) (lf 95667175669776) (lf 12148121765) (lf 12148121765)) (node (lf 1564847) (lf 698140415144149006) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 7231790287708884205582) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 878288798419763216) (lf 1044942872669454404) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 116558702215196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 891809493645049904) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059))) (node (node (lf 792713258540826760) (lf 954849988058832926) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 7231790284410349322248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986913337) (lf 792716003158392854) (lf 7986913337) (lf 7986913337))) (node (node (lf 466965) (lf 109962102161480) (lf 466965) (lf 466965)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1107960283043332104) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 9076626836764408348708) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 1062946276331094064) (lf 11208302727)) (node (lf 15503646887) (lf 105562780467216) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 738675560972320788) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8560027918612425900046) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980976582788) (lf 954842291477438480) (lf 1044943972181082182) (lf 7527046286980976582788)) (node (lf 8707709976289488486564) (lf 98966650126366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 107762542051396) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 8707691946493453205524) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 900827139401121836) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 8707538817509052563464) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224719085) (lf 8707745990788493377558) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572181645) (lf 639043) (lf 121506572181645) (lf 121506572181645)) (node (lf 499763) (lf 14227767374) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 8707529812508821061644) (lf 1810525) (lf 1810525)) (node (lf 3375405) (lf 1044925280483409956) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 828753596270444582) (lf 1204359)) (node (lf 253969) (lf 6715317483540607893520) (lf 253969) (lf 253969)) (node (lf 8389140541) (lf 747682759421771784) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 828739302619283468) (lf 16980353181) (lf 16980353181))) (node (node (lf 900799099506311300) (lf 3162479) (lf 8707755016679445807160) (lf 900799099506311300)) (node (lf 12416589961) (lf 86871887822876) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 747687708499165220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 891790796914212878) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206245908618) (lf 864780749122306076) (lf 1071986461069115472) (lf 783713206245908618)) (node (lf 96218744414351) (lf 116558836432926) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629901) (lf 17181139024) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 918833290969448500) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 7527136373262611120182) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 8707655911099364409352) (lf 1761367) (lf 1761367)) (node (lf 141304224555201) (lf 8781713111068560949270) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 1098969576328790054) (lf 4630618117)) (node (lf 303139) (lf 6641602564839673528336) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 747682759690207244) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 1062926485121794060) (lf 17248821471) (lf 17248821471))) (node (node (lf 42334217707533) (lf 3391869) (lf 9076861034940148318264) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 7822284264148849655836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 891803996086911014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 675621313334919188) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 1135014318951071772) (lf 1153055660864077932) (lf 44531361882121)) (node (lf 1369129474381414416) (lf 7896071249239915102252) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100949364644899552838074382) (lf 6493884492663606050824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135041811574325428) (lf 8781388851895389683734) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 963857191810515078) (lf 954868685058244672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669479) (lf 7822338327135587500096) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 1153029265873731592) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 8560081973902582349860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 8707746005082144538672) (lf 1006706695)) (node (lf 15369412773) (lf 7822230214356251344912) (lf 15369412773) (lf 15369412773)) (node (lf 11806208975238779568176) (lf 747682759824424974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 6124994650483552600078) (lf 1990887) (lf 1990887))) (node (node (lf 95118293082253) (lf 783715955024183312) (lf 1107993268392165444) (lf 95118293082253)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 1071953478740197424) (lf 15638012103) (lf 15638012103)) (node (lf 1071986469458493610) (lf 7305658332095684329492) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96766755192968) (lf 10940039198) (lf 96766755192968) (lf 96766755192968)) (node (lf 16308936883) (lf 98967723868206) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 8707529810309797806088) (lf 1728595) (lf 1728595)) (node (lf 1693418338862825528) (lf 1153018271696814102) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269787) (lf 112163272900684) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 1008916274136858696) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1153049057083326472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178789) (lf 8560172045895129923620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 140749300170800) (lf 13355835527)) (node (lf 11879637157) (lf 109960827043856) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 882790749048438804) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1153011674090078222) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863536651) (lf 9663963152) (lf 1107994367903793222) (lf 43433863536651)) (node (lf 8707709976289488437388) (lf 7527091324072197799966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 1098986071620747332) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648378493627318318) (lf 882786896194338836) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5704491029) (lf 107213927071788) (lf 5704491029) (lf 5704491029)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 6493992579054663139336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153060609204256988) (lf 891795194960723990) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990895282651873420) (lf 14228676692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 123159530176596) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 6493992581253686394892) (lf 6510321693) (lf 6510321693)) (node (lf 3359023) (lf 1107975676206120996) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 8560172046994641551398) (lf 1335435)) (node (lf 6509813777) (lf 702640711941718032) (lf 6509813777) (lf 6509813777)) (node (lf 8389107757) (lf 891797947497889800) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 1153022669072302092) (lf 6510338127) (lf 6510338127))) (node (node (lf 9597722763) (lf 3482023) (lf 1153030368606601272) (lf 9597722763)) (node (lf 828759099600830600) (lf 7527046286976412385308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 891802896575283236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1044913185855504398) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 89620667285532) (lf 1108016358136594512) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 138549069316126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472097464460) (lf 1108013062084804712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852433461) (lf 9003074038853966594068) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838921751) (lf 954862082686738484) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 109963377180726) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 828737103596027912) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 1153055655092715542) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9076843010646034153510) (lf 9463472261)) (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 891797947766325260) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 8707908114877520871436) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 1153056756886061112) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 7527172387765978988572) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 1071947981182058534) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 1153003977911222292) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288473609) (lf 810737553727979550) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 109962706092076) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412361) (lf 8707493781512778776584) (lf 53331750412361) (lf 53331750412361)) (node (lf 13798700558169410289718) (lf 7305658333195195957270) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551422750854) (lf 1008913531800387648) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 963875879145553984) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150857) (lf 8781541966586139164680) (lf 14430150857) (lf 14430150857)) (node (lf 3522827) (lf 9076590807967389319204) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 891809488611885104) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 7379517363785671557136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 891797947900542990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 8781325797102559870990) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 878307490117713936) (lf 9003056050843736145988) (lf 112710479093893)) (node (lf 103915728511117) (lf 7527046288075924013086) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 882806692436803640) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 7231916391796985692180) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 1134993975838007326) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 900815588220796974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (node (lf 1007731) (lf 8707691947592964833302) (lf 1007731) (lf 1007731))) (node (node (lf 1286299) (lf 1008918479804039244) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 117661166649416) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1153051256106614792) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 1153029267752779812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 9003074054247129382960) (lf 7305658333200028598407)) (node (lf 12416589991) (lf 9298077826646756917264) (lf 12416589991) (lf 12416589991)) (node (lf 42336097181701) (lf 1062934734143586324) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 792711605111881742) (lf 16443580645) (lf 16443580645))) (node (node (lf 81605370723237347941498886) (lf 1134986279256612880) (lf 9076843028238220197958) (lf 81605370723237347941498886)) (node (lf 61026184060967) (lf 7527136360068471586846) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 1062958374113345606) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 1153029266679037972) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 11543273516) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 7527172400960118521908) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 8707601867903835865096) (lf 14295916693) (lf 14295916693)) (node (lf 17249001711) (lf 9076689879462610255894) (lf 17249001711) (lf 17249001711))) (node (node (lf 86441664369572064459407374) (lf 1135024762163740739) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 138553498501216) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 738667310071709708) (lf 8389369933) (lf 8389369933)) (node (lf 3506479) (lf 9076843009546522525732) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p40083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d43b247af88d61212240c7d706f322c441a420d8bbe17ac28d41d5819e1e143bf87830d0a1dbc37386e922860ae427987170db20de4176820d07fa1044215842502b2055439887370f32020403586570cc615a42c685bd0b8612dc8c4870302160c6c0ea83cf054107560ea870d09021f3c0f4887f0f5e3bd23e7c7cf10ff130c3d547cf9c421ebe26487ab976608645854727846e0922240c48103d2385c7028e231bfe38ac1f682390d3201a4337803b072a21fa240ceeb1e023b6477b83ed08da1a5c11c80690cde12fc1ca924309011c3654b8219157507563ad88a9115e1e943d588b70f9e1d9c15083ed079a065c0ea8e351e1a07a456c41d595b207540f48e251c5a12f40ba8b8886f31a14173840f0e1e0de4398420da2861c5c37982ed07fa104421584250e621cdc3cc86570cc61c342c2858d0b7a170c2f691890e0612c427387270016003c02987af054209a418d81bb041a383c91e8e13245e04e470b4e139c0e04ec8244e0f9c1e1d4491e92451c2604ec83a5245a45e04e471d4e0f9c1e11549228a2b041e28623d7c285063a03c43d75243a2fa09923d0c82d0f42211644486be8f5f48f4921923f0ece22d43d7884504462b3456984a30c4214da91fc22315b1383e707906d20aa418409d84bd247d1d9e3ae8766a48b04e40a28e34a487456c558523fa2b6299291eca6f044a288a393c72707da09a415183cd245301b404b472785420a9c13580968a2f04cc0a0813f1c19033e3c186850ede1b9c3749143057213cc06d82e301c20ba428780cf0a2e0bac39385ed244a15f4397472783c648a433186650e4e009a91dc31d0e051c9e32b87850efe1e0c92086570bd2102c0f181e10e4e1cdc0c6914707121e641f3923d05461b142e0923a8ecb1d743b2523d80da01c404685bb0b911c9e393923d05420a7c2719188a47b17a4205923d054601b491f83cd0f2a0fb2920c26b0e0548fe0368071011a16ec2e5523d8b1a078c0f09189053a170c2df879907d248ee0dc9239a46a304c91bc1c1182148d60e681c718d948ce3ae841b0ecd48a6205872f0e6215a42c6836107120fac1f387990b7a170c91492318d4e1b12914c1e303c206e4914923119de328c63d846b0cde00ec11b8245233e1222918c1e1245a48be0a28a6f043228ca916cc7324570704643522998fa0704647522788d619bc26484848b031dbc342850b0a221e0c2f6870d0b021cba912c70d0bd9488e1b386710072092a910c72b0ef1487e0b1818ca43b114490a40ef8c6211443c640eb81d60034077521b8c1a122c28d52198c5a1d243c55217883e1b6c3b5521583c20822909c4450c521e543c586af085218243bd86cb0329483e314920ea42317c431a520f8f2a4836222878ca417085c54b5209844608bc55c44698c261dea0cac7790ef61c2c3428666831f063c007819488cf11a41fd8466a40f013c24c479f80121e843cf52058da213c2900c07b2401480e19d9184a40311d42dc86b5097147fe227878ea3fb1a0424b51fb8ce209228fcc58d0b8d47de2d984b6a3eb0f048ed51f3814a0c5c08851f186b6103a8f7c353078947b60278190a3d700740db51e982c606ea8f3c4730476014401351e58ab617b28f1c887112f22c444b51e198ce17b28efc68f00a2126a418c8731061477645987d8a3b71c2c3a551d986c20fb28ebc6ab23a147560b2840e8fc301341c381908f471e8c3f040ab83ca02aa8e9c4750965474623a84b4a39f1ac435c831ea38f11d48e351cda32e31628e5c251004d472613a86b30d6e1e3a8e3c6b90969471611e8274a387058c0da51418c1645028e0c1850302009a8dfc169081d46f635a91bb88ea12e28dcc4750d7212e28d2c1df234946de21384648f87228c3e151b597d61e545dd51a383be468a8d9cbeb0f222fb28d8c8c310891f2e44d87ca9127228c44951af8e161cba8d6c6070a3546ae304842f0ef52176459882c800f001c00086730dba121444988a3105d2126461885c8f531ea442447f191721fc28d4d14910ed219643e8864a34f1e9c430481390ca21f4409519b83be466a8d2c6152347109c0fb51a1867e11828cfc83110e61f7a8cec42522fd450e30a9142a337185c8ca5199905a22cc444519783c207940895195886a07da8c9c71d08361da28c8c6cb0dd1463e40588ad117520463d3881107494636156831ea3171aa436251898cfe1cc432b86c4a30f1f4445f5185884a117a8c1c0df03ed460611f8241081d45fe15682f2a2fb1f8c458882aa2f729dc1978b3ea2f313bc2f6517788661b943be51558eba45528bac7af101a0e928abc43722ad45ce8af8456a2e3043c105516f82d608228b6c823101322e4404516b88ee11e42f651698e161cca8b3c5590aed45962ac85a2a2c70ab4215840ea2c31d741ef871d08ae1d9c8afd14910452ac61118ab0a2bb29d407c8a2ca2b708941178a1aa2b307dc0f9842d0321455e1a883a4a2ab180c3b451538d4e454633f86c4a29f1a2c24e487f84920994413c7d7023322c43f14117822e005408c47ad8f5a209a3cec79d10fe19223fec89f0ff91fde46187f6a29b058c013514b83c2082a8a4c8b9116d1f4e46187d28fab21f43ea514787d6108c22f514588560bba8a1c1df01c6450621881f68fa31eac3e841f583be07d289fc4ed0a3144f636b840d0bd9) (ReplayFast.packedGroup 6 0x3fdc35493070cba1c1432486f50e794cb602e932b8fc622c43d89311010d4ca602e846d2622021c3d987b90f6e1ec4459881f10e622c4440883d0fd64ca47d582390d4a49cc13181d51fee1aa498387050c921bd497f532980ba4c4404387b3116620b4356931108da19f49228fd5090e12142b484f326523fdc3a78ff51ff21dbc96fd2df0dcd4ca699281cb03a23ccc76593278b6e47a2992c3c1262d4c8e385876f0e5d09d67f7931d04e94c8626984b4a4b7496c41645918b221dc4397531f84721a8c1d18264a63b1aac98dc47509ae12d213acff11fde3f84236805d2622021c3dc87b7103e21cc41e87eb04ea0e5437b8fab03a63f1c1db83b51fee4b54799531783963cca987c45506694c06027930e8e7b1c0c7f946f784721a94132427580ba4c4404387b9103e227441e846d04ea3ccc96a8ff70dee4c0213ac7b710e6201c3dc881f113a1ecc45988810f6222c413a8fc7262e1cf41438faaa62f1ee440f889d262e4c069808faa84eb4c6c7fb86a103aa3eac1418fb508aa1ab411e82831f6a09d417c8334a63711b435493170b6e3eac3a582390d4a1c1432486c925fd4c662b4858b090e3f5237bc6ad047a1bda98bc6ad047a0f0437bc27505f23fe43bf8ff30d921a7437b5311805200c401693108e7b3fdc352823908da1ecc3dc87b71166207c4398881107a1fac255826504c61cf417c86490d8e1b247f986a70e054c5622886310f154c4e04381c3005200c4988cecb1faa162c2398681261f137424e53018d524c02986c2fd04c54c2e3bf8ff2a61311b43a5877f0b2e3fcc34e84aaa60f11b411c86a504ca12ac1ca85970e954c1617c811aa6031a9411c846d0f661ee43db88b3103e21cc440883d0fd612ac131859705f24c02981c83b25d6098a980c74b0cba1c1438186490d923fca97fcff325fb1dfc7fc52fb808e487a97cc8b1110e1afa97bc11725eb1144979c63124294bc6005801b0d16162424e52ef8b160632447c7b9103e0b7e44786be85a30b7c168840ea5db16341c18190a5d721cc3f552e9a5b21dfc7fb45b18b6216b62d685eca5cf0de444352e585be07b495b52e385fe098a970c6e925bf197439751c780fa471a96ec70b0d16199a96dc68b0b1216028a7c473229d4b661d192c2a5af00bc0158dfea5ab1a842cf84aaa5a721cc3db43cb8d6a01c425b43c98792100c1e552d1807e051c94c5223846e488a961c23925854b3e11c82fd04c603ec966c7e72597228c3e352c98b6a12da963c00f001606d2962c00b036d4b0e34c806504c94b0623a84b0872701dc25a438f87260ff41c752bf8b6612c20dec44b0f1506e60de801703711cde0b1818a8e671cdc32787328de3007406691588ddb1bc432686ec8fe7227c3f94bc78e3a1c7c5e352bd83e6058c8ac52bb85520c3295cc68f04b522de1e083b90541160e2c185ec8ff30c3445b88b90ff14ade04f80e4a56b1c2c39852b388020fec958c62b04154abe0d3816907220fb21d9c3b3075a103a956c217045e2502955c217045e2c0a954c44707854a9e3328026a54b058c0db52a3903e223a3ecc23924e220dc41d88b310e61f643f5824b07aa0992950c6970d32409a124c237006a0b24124529f82c6064294ec09f02294a6e04f8110a533027c07452978e161cd28b7c1e122de17b294ac21704622c72949c23d25231adc13a528f822a0abc04f82f4a51b11cc3028607093d46fe8df8208a51718440fa5289842e08c41178b00a50f088c1178aba83ef077c0fb520984624822942c09f01cd4a0e0f281df01cd4a0604f8112a4ff08fc1578026a4fb1dfc38a525180ba494293dd147031549e61cd8264a4ef0be438152758032199a939c6a524e311b4254526f86a6103a936c401081a0bb2935c23d0d66199a934c1190f61499e0b585ad0acd4996262924aa4c713843624a8585fa292a52dca8514b61c6c52b4a858e3a1c7c54252618af6160292fc08724bb1f6492dc8b30f6520164518804a4b31afc13192578232221a429c87310a549564588800a49707549258086a4a70de4426525188da12a4927c087249b20d4925c8b10f61492600b801d0225491e156831ca48715cc905c8bb10b722b442d458188e6137c022849c83ab11b411c87e3106a099439d84aa819f1a143b786e7019e1454374914303aa1e542c085890e5e195c90592430e05491626e86c4a487078419e9188a4171624206840103c211cc1768051093a137c0ac9189a47a383e111920a83ab14548a181d50b010dd61ba87a58462288c10a8a3286eb2b5c544821116390756206840b03c61dbc3cc8425088a1a142c4873703aa117c16e838905c3013c0c641d5884a0e0422e82ec819f1a143b786e70dd2450c38b86d90f061dfc3c280cf041a075417082d32302103c387872f0e6216141ba835322d6199c35883450f3216f42e187a507c60f6c5cd47a58f4a2abc5698ac5159a128c39d909c83ab1a143b786e7019e08343c286e922861c5c36c81d507fe102415682d70e06195c39787310b1a0e248c48e0e849b08dc8cf824ca45f10e422b5189a28e0f3c3cc85bd07ce1e968c487a5116e48bc1128bcea45f180c3b2518991521d54709ce130e7608945cd4e13844a2f22707c3cf228e0f9c3cc85bd155e2b4c707873b115722ec3aa87a78f4e22aa707cad9157621fe20b87668f9f)) (q (ReplayFast.packedGroup 6 0x58c09f8087005200c47ea84730b16126401385cd243e181c37853858376058c99f5383838e35f29bfc13f010d4a8e95187b88f6f1edc1998873100d4dce355935989764742964c07b259115fe2bf85ec9fdf1aac36245b988ea01ec2dc84b68f8f1aac25ac475096909d63e38fef0d5609d425d847526b212d603884b4a6b335f43e3935900f64ce29acc7c704ea12ec8eb8fee913b11d403e84b48f8f3fbc9b98d7d053a3f843e393731afa01bc7d586a500d639b40368f3300aa11b47f78fc726d21fb440f883d113a1a9c3548ff31fee14c42cf84ac913b4d6444e8fb4a6b34dcc6be829b1fdd22767e38fef113a3fdc9ac937e913b1f1c02a8fe126e635f40368f3300de3eac9b487ed103e22740358e6d05fa1a947f7937f0cfa3fc497f853127031b2437c537f84ea12ec3628feea6e73f8413a93731fdd4dee45988908f8f3f849bd87c68f8b22c43e24899914622629bdcfef053a4dea9bec2c50ce6140c9a4537b84ea3fbc6be937389823f54980933ea6e34954199535782360be4199530f84724d5a3e3cfe11fde1f1c987829b1af94c3e7f08fc704ea3fbc2608fd526024c3a9b1c5890b914c4e37c87ed103e2272980c68126014c3e0e88ecaa56312ec36247c7a6263eac352806904723f1c13a84bb1f6a4dcc6be87c71cda0bf49bf82630fc622c4400930e8f8f3fbc3e3867d1fe21a047ea86530ca24c4c9b98d7d26e23eac7e38fb504ea12ec9bd81630082294c9b18027023a051c3f280991bfe22cc01b82c50a061f0405f47c7a6264dcc6be93711f563f1c7da86a500d208e4236827509763fbc9be8e6d05fa098c3f687e7103e228c41e87c726fe1b143538ff30a6212b4080859703f64a94958537f823a048c04b803f1bfd4df698993731afa4dc413a84bb1fde328c9bd81630082294c36286590cb6009c0538103254a16c42c38ff90c7217329b1c06926c54dee9588fc6a6eb18a431d537381020a7a989cfef26260a246be53139fde1ab49898274a6b319fc9ac53018b164c02995c6ad0d89205e461881707f14c4e2608fd526231a0492242759fde09d4995931100ee39b40388d7d00f63ccc03e8fab00aa006c9bd84d70d5604a498987b710e61fac98686a3257e3fda988c07b00e24c446be532d8d564cb2995c2751fde4dcc14e932a8c87190c2c08fd4a6573fbc13a93731afa4dd47d58fe10d4a4de4995937b85323ed2995c0731cda0154094932b261b08e49865379a67235f29bbc0e303194dd66be807926714dce992806d26e33ccc0e48fc6a64b4c946be536f8cfa4cca9b6c69d0a6249c29b5c65d0e054da61cc86f694a7010404b427594a609d46be8fef023a0a6c7da936909c6025a9b4c03f027237fa529c2751afa3fbc529936788ea1aac26d84b4a6cb07047654a539fde09d46be829d14a54c66239849c94a7294c7f052b1839e3b2a529c28905363eac7da84e31f8e328c529808f03924c6479992b1039e3b2c32181630b9a487c305915894a7025c1ed83e307c201045298a5ea63301a40e48f33256237fc0e78ecb02c64c649b1c6f724f20e5498b8ff6a6331a94034846d0fca1fb4459881f105a20f425585970b924c642c580371fa94ac63528069047211b465181471cda073c17e8ecb04c6058c3f6881f107a12ac2cb85cb254a06ec22492b0a6c349c49afc0ff259620e29aec61103e54d6e3268702a6b31d3c7fa4a5394a629941a9842307114d5e131833524ab49543f1535584c60bfc985464187fe0c7213acfef0c8209d29a9c39904c94cde239804b266d190e2c5858d0c863f529a8c5b7077206e29a7c383269b163439a534b861e103a1b9c37d06e6103a93cc23924f14d2636486dc8c8319047f081c71e664b26355847509ae4b229a2c55f0bd94c8632c865b004d19069908ff700ba19047d593431e6608e4350811d194604fc7da8127026639b46ff809f03a607347e38ecb008e4b940b19345269220ea9a2c46d09564d142cb8201022a06ec18783ab081d4d2643987eb04c64d1e17c8114a68b11b4255859723d6044a9a1c46d07464b5437b92eba5d620ea320c2830c814cee23a867d0096134c99bc51509354cbe289850d0bd94cb6340932ea643074c0e681c71f8e3b2c799933b264d4c5e2db81baa3ef11d435484d723ed4c4698b8fc68c8304fc7da42759fde190413a524b861e0b4c05282b68c8719dc7fa4641a63a18f47f0805d24963f843208ff700ba4c8498880870f6e21cc3f5932d1f56190c37b8fb507360a647e3532d850e4c960e98fc68c8319047f046438c8618f43db88730fd6098c17c93368c83017433486410c7a4c4404387b90f6e207c439883d0fd612ac2cb93251f564c1c3859342a64b4cb4334932526873fd433b92451fa94c9638593250e954c867f886731faa11cc9a186ab26414d0e31e8fe100ba4d0c925c6ad0d523eac7fb931124954d0e7f886731faa19a4922488191662204324534187064cfe0e68ecaa67b027c0a48114a6770ee499cc1c71e6509d67f7931d04e94cde17f873d1fe54cd611c805b24f31a8c93c53338d961baa998c44f081d4cbe26986c4a65b0a1c7e3473d8d961c0a13acfef0e7a09d2994c2b90dd54c0623993008e7b3f849948fc7050e3eac98886a504720174996826305f211b404392510f661ee43d888b3103e22c4440883d03aa) (q (ReplayFast.packedGroup 6 0x2723ddc7bb01391e6e3df809c80131e6c0044fb58ede1a149704fab8cba1ba2799c6a500d2149c9384ecb83be4d72736c6b1258137fe031936c8def01a437b43cb88ea0f2a1c9c4750725329611d92b8849319d41244ca388f2499a650c06924e521c623b9204906b11cc903482d8882480a40ec47323f91f360ef914082db078c0b642b7847e0ada278c47709e107c60ef81f083e7077c0f941f983be07e212dc23b04b512662398498893f11cc24f44b788ea12da1afc24106bd159e23c8566840f0784103420583c2081237ac42122a9126e239849a892f11cc24b45b98d6a16e235ec23f249512ce2259218893b11cc8ef42df8c2645da0eac06300d2398a0d2c4b31fc207540348fab093a069414282df1f8d12ce24e81a500da11d426c85b5096515b69aa8498890b040c01342f78c7e1be2178c2f107fe0bda0d2c56d093a06940378f3300ce12147f0456d893a069403781d5090b1ae426c91d0877f13548e841a59e663eac0d283be84eb175c1fc881d10e1069624e806503aa01c413a8ca309b208247fb874d1fea069473681c11d96294c1c1858d028e063c2e687330c1646520d2c49d04ea01940ea82091fee0e8c96184850e9a3fd43f4889b0f9a0704765804125da056c0fe81a4890b127426c807108ea165c25943bf9e663eac7e3827500ca075424e8209270d0e16175840e84cb1364038820b8d624742104c4d908ea16cc1e541d5893a09d46518fe1041201b40ea84bb097e3f5402292db012e3fd43a9874d1f8e3fdc1c28285052e16dc1dc93511d963eac7da81bb0b9618c497e8451241e082c7f992af07da051c08582ff085a37fc0f48aa483ab09947e3849d03aa0a5c7da41d58ada09d47f08697077e3fdc2428fab25f20752321c6cb0dcd121613286f4877f15b41328fc704ea3f8434b849d050a20b47d542658412065c13a8fe10d2e12746528ca10ea61d441ed8ff50ada4b6c7ea82df1f56099437b84851d950b7e41a827484133ccc9b28fe1093a09d41048fb505be12fc7ea92db1fea1d4c1df42df84123ed424e8fe105be3eac13283bf852e3f1a16fc2091f6a0a0424e4209893a01047f082751946082425d84bf0d7a3f5423992db0b163fd42c084990b9a17243a9874d0d0e13cc31386070b2e3f1c7fb8ff91fe20a142d58fab0bda14341df8dfe84133ccc1048fab0c863f8416f8ff8841309d47f0869704124b9c2b686bf04e908267f082090deb1bd47e351f38d0e4cda8b4c62b0b9522464028334903b21f440e47ed82c64e123f1c36103211bd6142849c8adb127413a866d0cde3fd496d8fd4877f09d434b846d058a04e492c87e50fda1f8c459881f1162224441e88010dba12b419986f526150b7e13a86970ade3fcc97482df0777207c3f64385893a010413a806d02c64bb47fa874d1fee0ee499342658c8609d434b82651e6615b49a942658c86127413a869700da058c97c8264841309d43a88ff70d6e1d4c7fa870b0b1a3fe424e806f0d2e11b465184ab2612165c1df83bb0b8e17243bf86370f223fcc104916926da0e14736840f012a47ca41ac7511fee1adc2db939e84cb08e423687e3106a099425583950b2e06ea9c2c3c103754d560b1921f004e036430a92ff89de147a321c49d04ea19a43378642a4b308e49aa48618296044a16fc2750d2e0b7a416d2ff0adf08e417f92588adb495c35f44a9814e0452242c03b08da1f943f688b3103e20b441e8484890f00ec2368889110e22cc458882d106a12162428487095612a42b7856d0c4213a42eb88610b4535f697386be8de31e7c41b44b18c2a1bc224ecd7d04ea12e42668fd508e6131c7f084bb270a162c027849d0c961a2c7fa84b10b664e229c2cd7d04ea12e42668fd5098e3f8425d93850b6a11cc9cc53859afa4e5476552bf8d6a4afa42cc8b910b14e0e35b83b723b54ce603d91b8a64b48942f6816b0acd163e03e91b88b07163c2c144b99afa4c9499c84b8a67f08e41848262a64b4e0c79993251afa09d465193851fee1d347fc8ff5267e058c2c683830b8e06440c787330c72011c8ca538589724e0c799807b264a35f41dc9384a74711ac2435379847209929a9c2390d324d4a9a0c66f0d7d12e66be8fe100ba4c9413a869708da4e8c2cb84ab107621cc3f584b91f6a4de42db8ff70e9a3fd47fc845d04fe3eac11c8265072a4d041f6524b8d9e492a9d1d32527063ccc9d18ff71afa09d435d874d1fea0734765838302c616342e491ed09c94e8e7f0937925fa4c941dc8d7d00ba09d434b84b91f6a3fcc13f8fab27464c0e11c936d06124c0a9d1ce6d00e64e129d0c11f010d4e7e1e0939ea52301e411e83c125214e7e13a87530e961c2c7fa53238d0a4c8a9cec04f004d4e6e31f86bea5c708e4971539980f612ca9cbc58b0b914e560e18f3290c32184456886ca67316d499c53938d324c329c8c0a30bd94e3e03b91baa71b19bc9c5c6930d7d4e263a68ff6a70f1d447fb44b9864e09d435d82a327063ccc03c938708ea1ae42da84b8a70f0c9c13a86bb054e4e0c79982a300f208f46be8ca31fc211b434b84c700ba4e1c27284732712165c2df84ab106a22c43d881cd1d96058c027813f243e009c04392d703de028c2d85389876a01e49c2538780ba09d4263869708da0ed403c823d19464e142cb84ab106a22c43d881cd1d96) (ReplayFast.packedGroup 6 0x15b414281a51fee297a90cc3fb0799460e0228ec58d02126a3e4c1a50ada4c2c762812f0f913abe03191828f933abc14e87c91f4b07247d247c99d5e0a743e491578a4e3cbe0e48fc48f933abc14e829b24320114340849b09e61f2435281c91e5d1f2602f8fb322ae07f417e87c8a43307249b44f2f9f5e4b8490c4eaf853a3cb47979301039e3aba7fcc5e30c753b1698581a50ada4bf4762939703823fe2957c6990d4a3f8a52fd2af03924bf242ac13124311f2608085510f922152516cf311f8a3ea409781fd073228b49838a5ea727109c0fa52f980c64be479453899e52018479892f9a2aa3caa976d2e125da0e6497c92ed0d3201849bc87eb10763ccc0fe8f30a70f0e6490b53858146039a9b6c35502d94da67e284bd1f854d963409230a6c718f43d74f2f9e6212f4797535d8c62081a9a1c851105d3ce679a8f2d0ea23ce299bc62b040d4c9e0ae803301361e7a992c5290a4e3f9a8a7c593229d4c2e03891d2a61301c47f9530788920812981cc9f0bd94bf679a84c31e614be60fe8f34a5db07f479452e183fa3cb2932c39907363ce28b4c4fd0f5d15b6036856d001e06dc0dd844922d2452a92cce6b097a39a2902d1992681472692b93409d8b47247f184c91fa51bc603080fd25961f9c9bc86f70d323f8a2b6c06d034a15b48e986f105360a2414e8faf1f4a399c7e281310d4a018417e852704c6455490c87e7097a21447e18681093613cc970930e9d831a5c29392588de301b40d2856d23a6499404b86f102aa3b1476082851cce149c7e24ec1a3a60694966852723fa39bc34b85cb0b9215a497692051cd24b9c76052ed8b921814629857b25d217b431b8e76a5d3028c2868870a5cf4d04337803b111221749d152cd9fc639ac7d48fb30d324b5408c88870d7e4d043358fd323e63f92762c06d23a6025c08e86f11d8a0a147338fc91f8a018c34b927110720de442888870a9e1afc9a084f30cd2126c7e14ec5a3a64b348ab8ec4a59b455c96646f180da474c14b82811cce3f147d28527242e0e5404b81bb02b6058c3785267825e29d2932c06d23a615b40d28097255e0a5c142811d034a474c93992650a4e14a47f18fe709923f4c9b18fe91fda1d343bf8feaa4cb474c932927324ce130c0318fad0d4a0bf490c92e584324c3a970c2210aa13b169708e6b1d8a398a970c553109a04641bc92e11fc632847d652e1a5aa3ea40ea92dd8d2e49c296ac06127254b3e34c8262a59b3e8c7d98ec5a4963282429c85311191bc614b8281029a0d047338ec51f4a37e411c8061013600cc95c8fcd257a3f1423686f119414af635884b6a5730c245b152af9f92130c7e252739cde130c73552679fc63ea4264869924323f4c0fd936326a23fa43a68feaa4cb3ecc2618fb6a4c339bc2648e68a4b349c4925d2530aa5486603082fd04c64b34080521799424bac37b52078cfa1b128efc4fd244d472626184bd1fad455635282fd170b464c6504ac38d0e126a2b6c06d034a15b490385cb240a2f642938b848b8b0314013456d95860a24140823d00da069404b81550b8a130c25e8fd708e647cc766858b0ad9171603691d31fc613247e991c923be1712561c06d034a2b0c8aa92070b9648140e78ec183aa3b0c7268ec117af3ccc35282fd23252ebe5d7823317ad45561e78ac305420694036922902aa481c2e59205097a07547fa9155170a485c0e78ec10d4a45c290bc1cf1d85455622a915519323ec47e0864b0936498428685130c6e17b2902c163254a06ec8fdc449176318ac8a54ac380da06948fd9229029a0d2c9038b810a4e485c5618629240a2e160e78e4c958717145d881cf044a0f747268ac3030e2e1290bc23317652e065d7822504660f745608bd71702484e305842d03ed481e8e985cb239318a48e4920582c64a940dd84492295480e30581f2a3fb149c2928e70a3f70a6c03691d3034a47ec26184bd1fae17242c58ecd839e3b328fdc1a51fc613247e985c923bf162c8e4c1cf1d91465607f92cd04c5464e41e83bb04c5460e352917788aa45c617e930ea2b3154c8abc6330b95455622a93111f6145061ca81b89ff33b342618ec89fef1ae425b4ff5825e05147324ff38d5612da7f8c069260d3f8635192649fab45ac9924fc780c24b3a461c1df257922e60ef91588adf1a642b748b38d3a4c0a067c6cb019d22c611e91c88fdb01e43f648ad80ae4e4a452c05b2619228e0a492e4914311cc96e489f80d24d0a44dc46d25a922160349368910708dc8fd487d8eba485a43dd213241d21ce30a91828edb1d743b64247846e091a122c2370489092e11b824a83d707640f5448388d6120a244c46b091121be1e8915683ff076c0ff42678472099a12fc23904bd12ae23684aa84c708e4131426184720982436c44d22e120a63ae91928ed31d743b444a788da129a256c46d09591dae3ae876a8f3720a43cd481590522052421c87d10f5207e43e88428f93207c3e447b9903e1ee241dc8731075210644f88408e1322b4384480b915a202a3dfc8b90f7d1ef645c87bc907f22e441f4819918620623ddc8c30f752036461880c90d7226c4524851914621423e0c8b30f81002645880088e1322843844649910a1922434c8830c91175e43685d6903721bc2eb481990d2175a3dfc86b0bad0fe640d83f88f7b20641fc409d8f7a)))) (q (q (ReplayFast.packedGroup 6 0xa6c8958fdd1fa23cb488d4fe7904e4d4a7e7c297216e0a6c7e7912a9fbb1a647edc28120853f460a5806b012e0a6c140912b20863f447ed8e47003a01ac26c911b220a2f54733882a9fb73f44723828d200600d43388297216e446c5ea88330f46488c1258f2106c20da489a858d03213f4688d8281052e0a3482190030d323f4487384c91f993f4685b8fcfa5b61d4c89a4fcd807a19c435f888910ba47743d7872709e60ae49684fc9862a4cf2796c03f145a391a3f1c03d2746092c2b487e29ceb1a647964e738976203e268934121cd148e40783a48a3b14742ee85228de3046473386f7003a1bc2737c6a500d208e4236811906f2399c37b84ab0132068c0044e6b8d4a01a417f85251709399e3528069023239569a3826297030c6c35991c4890b058c24292a4945b48145ea47c98d2e2224443885d06f2489c29e92708aff161c2bf4101820228b40d282811fe915b635b91f4820306942b68a2d02021f247358e751caa019c25d8289050a39bc73386971702221c1bc92711ce647f273ac1010f9239ac516856d09760a2414282811cde399c732869708aa2e044458805066a0be494887511ce9028616c86cf01413ce60318dff06024d7a79ac16323d93b361a9838896130ad43334101945a0a1408047ed961249c2080c1a5025e04040318527145a15b425d82890502137c7e68f391f923cd43f68fff0d421d3c9388ffd107221442a986330b8e16347664f3980c6149c34b927110720de444c888726821afc7ef8fc30c7e1d4479c8fdd0efe3f6a7e6cfb722ae3ec27d6d25324e13ce618086f89e6b072479a47ed8fda3b3279bc3011495314632a86e6820328b42b684bb034a3cdc6288f390cde1f241428fc50ea23fac7f6877f264a04047f34fa98da6028605082b682031a4c18086fd23c61afa02fc05f02013ce626c84e31fc53cde2b68a2d09b20a047d94f3188861192797c6a70e793ca69a18bd4820307f40804e738ea239cc73a4e778c66171a738c4fb244d314626c8c509cc73284929854c9c9b112c2074ba39626066c5d147778c121dda62ac3ff03ed2f5e03692a487570eac0dd4a5f8d6246ea516c56d09c615b425d81a514be28b47378fad1f6e3cc45d7c06117ad28b652f856d097628b45d78e631cca019426c8e6b113e39d426f8e690cde39dc2b7877f1ce12ebe0d2856d14be28b425d805f09b22ebc7d485271e712ebe2b684bb034a1a645d792d50fd6046441d88871e663cba628c4df1fa52ebe02f84bb1f66227c4598f371e523eea516c56d011a12ec26c8a2d18aa314472a8e631cd61a640ea84df1cd219bc9a0888702320de437b84ab072a1cec8f484871c9928b60d2856d14be136425d8a2d175e3ea429380631e731a5c9388379110e4d0426f8fa6975f12ec0d28699175e149c7d98f3925a92ebe0d284bb00c21a647e68395037207ec42a8fb31e66137c1bc8baf1f613f3634c84bb26f2485c79cc119110e3cbe26f8f2e9e6f01847f58bd71f7d3cb68e492d49e531dfc7e04a5f8ada12ec0d2829714be3ca47378fad1f923cb4798c4d91fc53cb629393869e53297c14b856d097606947968e631cce0e6479484d91cd53cb652f856d011a06947968f310d221a5c8dd8fa89e63137c7d3866f00be12ec26c8fa90a4e35f66be92709e5b017c14b84bb09be3cb426c8fc5113e22cc7e78fcd0efe3f42796c69900be12ec9a987eb023220ec4438f3309b23cba52fc2970ada12ec0d28a5f1caa398c7378e6709b239ac8aa8f298ea239d490b91fd1ce71dfc73b4a5f852e15b425d81a51ce63cd47948f2d0d323cdc7988527242e297c932877f1e753cde14b808d237a3ce2739c2970ada12ec0d287c91ce63cdc7f18fad1f92149c1ed92169e6f069479b8fa91f4e149c03191578d2e455c9384f37a55e3cda8abc379175d3cde03081a51e6e4de48aac39503723f1e2288fa58c62452a79bc7eb023220ec4438f331e5f4d047e94e7389be15b26fec6070a312ebe443934091431b2c45047c989b215b2378c395037515b62b686f10f9239541428bae97031afc9a0866d1cd24b6c73947c98de20a243e44b09a4a6153a3e4c1a50ada1f243788b8100de3fdc1428b091e5d2f5601b91de97033cd40378ff71e621a5c031852724e220e442882811e5604c48ac46f18ada1bc45c0829d1caa2ebe0e48e66961306942938b08973b19dc9d14b81834a15b43e486f117020a745ce852725f22ebc14e8fa4975f018c8aa93871f5d2e7614e93091f8a07247984b8185361bc2584cbd5033e06745ce9307160d2bf60cf84aa8de31bc42b68e550f922bf42e5933716152bf60ce8bde95eb162c98c46f1a6161f242b686f1034a28b40978af50a4e3f8c7d492cd1f661a640fe8dfd01363f1a57ac1a5025e28b402f8a7502aa07f49668af5040a4cdc2218bae95eb0a84584819f242e2bd47d683e90d2e2bf49388233249528b6798852727111bc698587c90ada069414b8b8125da28b408e814d22ae1bc4102844917aa067c5ce46f19612067c7d292170de2026c6fe4a2d945a149c9334b81852e3cc47968527025e29d40a6834b1701297e79a8f291e6e018418482630fce046444c888727361be23e4c56d0f9239540d28a5f261249649808e4d053a07147334a5fa4e639bc93083cb25b639d43a68e728f931f2414487c900de) (q (ReplayFast.packedGroup 6 0x439c00086fb2256221c08c92cf20861ae49d4c4d123a14ae68998487220a017c6ee803121ce00bc801911b005a3c849d485291d5a027c03b91e7038e4ae29d4c6fb225600a402f8ddd005e400c01890e7005a3c849b391350cda0474243910522661a4c35f888b10a2153c27984d109394d9e3478593070e127c06d825a890f017c6ee805d22661bec89586931a4e34ac9b3804b008e439c790866f0d7e070c2435367a6ce446a9d3c66f10354e962c58834a6cf017c6ee805d22661bec89586930a4a35f49b3814124e219a4337866d005a20e487391351e4221442c9854f09e6127a9b3c05f1bba017489986fb22561a4c2928d7d24a219c40a1900321024c1e14593069afb1a4c2928d7c8df7017c6ee9353210204fc02f8ddd0df644149b384c121ce4c049cfcf212733017c0e68ddca6cf44cc37d910526a642049b390431cd6446a9b3d1330df6441434e805f1bba09f4801802f26ce446a971c04f229d206e9d187af0bf21564283884110354ae60b18f98a2ef1a7c97146fb8df601dc98e46fba6a64204899805f1bba3ab437d90b722ee046495c8287208545de37d90b72732017c6ee9353210204a402b87b1010e39bc8bb539980be3774017829320051bee02f8ddd0df64cf6018802d26794ae634f88a48dfb0da49cc46fb80be377402b9353210204a495c87b122660c049cf88970df6191437e539fa26614a488d52b980be377495c8086a68f01ec8eb52b9a68e441488d84cb21ce4c0496492b8a68f017c6ee84c1268d4e6e33d87aea5db1a7c015811f25d94e6633c824aa72b19ec8b453898d3a4da6015813726cf149492846d789da1b5a1e3c353078d4d7e3558392a6a70a64983534783a24cf687393011e414c9617c8b84a60f42dc97ec05f03a6377297cc69f00b604ac976c30925c3021c94ed26904c5498602f8ddd038649669648f98a2ef441402f8ddd1fbb4b243e34fcd83863e62796c4d3093539be02f8ddd1ccf131488d47d9850e42da3e3c1c71f31099602f81c71bb9017e3e3803f1cce441403884d9012e051c88d8ead1e5a1f1c733910500e200fc13290b709b2025c14e912b0fb242041429043028e3ab496a87e725960bf408e805f24c1399e13290b71cce1a5c7374e6784ca42dc7338e6f853a44aa733c7d921024964737806f00d6410c75692d50232221c7334e6f8f8e00fc13290b70fb242047378097050a051c821911b1d5a130c5d74e6fa4b21f1c3ec90810976137c88d90e714723f344439043023201a45d782631d5a0be40a3929c8f8f099485b87d92102391c3e38f9905220a7414290032256410c16080350d32019444187d702324c34756806b1fba12ec26c80951cde44127eec265216e0a1482187d921021f1c7cc8065053a44ac34c82912006391c01a82c111061f5c08c930d1d5a01ac13182ff22664774444925904164414733d11b1473130c35f47c79c8e099485b87d921020a4414e8285200644ac821867105821a6493987db23ba2014444911b027a1afc19984bb09860bfc88291330b6a39b2132c7d92102399c271911b1fba0994723813d052a1f1c80182f11f320b049649229147a441402284bd21cd1f1e0cb87d92102446c1328e47027a3f7473383cf052a0a2480182f120860f241608399147109967ee8e6709c600fc9148f9904ca439c980917684cb399c14a9003007a19ec144904304ca49943f291dd0f8d4ae67cc9177838a3c827eed11b1cce1f6484082950512400c82191771d5a051c72382f1058211547ee90e70a3a13f459983db07c22ca45979291887e451a7eece6726023f728bbc11d04ca1f64840806122ed485e25e8bae8f431e843d74e67a256446c3a9913525b6439c3ec908104ca13249a08a2d110e391c94884d9220a3f348218e751d5a01ac0a3809f1ccd3f362648a2d1c8e4d044438379242e49c40318fcca5234a4480192b904f6410a966c455066d4ae63ec90810ea644d496d90e704ca13245168e47007e39d475692af80d6051c04b529184ca1d4c89a92db21ce13249a0888923ba496401e87c787c2092a132c7c722561a4c34b913304ca44123e3c7c70512410a3e3c4e30d4a1f1a939c03505821c9a933c03b06ce092a932c06507324de2930cf990b6a4c2a92cc66f0cda439c96d9134a42f1a5c2938fcd9d5a3f3413d9002a40b216c2eb51f581b61472796c5291e59478e41987a30495477e03486a525c547261b390b6a327018417e8699261d45668c984aaa2af010c1785155908a220a0ccc19900113ff622e91389fcf092c80147d98fb20a5c85b47d98fb23f760e78f209fb719c4422d1dd10893cb610591328f8f1f1c88247d99e5a3ab402087d9220a11d403884d914a6053414d8281052e0a3488d8e472256410c85b900300c219c401a8fdb0992439c8a7858b226a160424c83690ca64d541258fe71f313f6e3ec910500e2136414b90b70502410c52983411e5a3ab495c9133257a3f462da8fdc8fb33f6c3528f2d1d5a3f4488d8527029a391c031829b052e0a3489590b72006130c33880350fb13f4614090431fa2294c14b806d1feb42dc7eec1c91f313f4626f90e709c644ac88d8f2d1d5a018c34b84bb0a4e49c441b883d077647743378297051a42dc37b900307aa00f41254fcf80e24d9a796c29b22563f3c8738f2d0992446a796cfcf21ce) (ReplayFast.packedGroup 6 0x2f63f780fd00be37747568057017a439c0188161010e1ec408c83132086204c986937921020e5441c912b0cde03dc7fe83ec81ef1fbc07e805f1bba3ab402b80bd21ce00c40b080870f66477407b836106fe3f9a41cc3132086017c6ee8ead00ae03f405e90e70062058404387b10232204c986908105321fba409c7ef01fa017c6ee8ead00ae02f4873803102c2021c3d991dd10ba03dc18990430c7a1a643d7912b09e60a4c801872705720a6484092731c8e011c3f1801d02ae03a23f7c0fd00be37747568057017a439c0188161010e1ec408c831320861fbc1ca83c926f21bdc40947ef90723fd43f7914b0c621fba41cc2650f0a44e23f7c0f702c603f402f8ddd1d5a015c05e90e70062058404387b106f20c4c82181b5037201ec2cb91050d4a12aa183c1a10f3d03f605e90e700be37742609105099a3f7489540bd81ee0c4c821805f1bba3ab402b8d271a5602f4980912b01fa400c017830327724ae404343038ce200bc34c80570f661ec48ee81191106092c45692cf26f20d4420c8303060e205c3f782cc81fb0c4c82180f7009e4c0489586990b16017c6ee8ead00ae1a3c9128af5263213cc88284bb22363ccc293812b1072494473192cb0006086c07e40bd9cce44ac07b804f24c2453c89a866d0626410c34c805f1bba3ab408f809b00ae09942c593190932192c326868f09e6400c05e87e5275349dc13140bd80be377401587c123ba02f412581e726d70d840c752618626410c02f8ddd1d5a12ec9d087b106f213449de52598cae4daa733d30101ef017c6ee8f2101ee4ea2409c699220a4b24895452f86ce09121d2d259220903de07b8f2082c34ee475640f780be3774756812700be37740e180f682bf1a3c9d940f79d5a399c895805f1bba00b402b831320864eb404387b102324b3c11c83cf0d324de418380f7220a09943588f9900f644ca07bc02d00ae021c3d883790f6611b492884ab0a5e03dc3cf815d02c2057c1d288130b45399e02f8ddd005a0c4c8218ead00ae498488286a505324204094930d0fd64b4c7338086a77f134c91853bda20a3ccc88d53b980be049c6ee52fd8fd612ec969808686270c4c89587d9a5fa1f629dbd0e70fc719ec3f153ab8c5e452a387c70f06bd4ea60e890b68627017c6ee93a921ce00c413286b32756441403e93590cde3ab402b8313210204a404387b310ba1ebc27993a30ad24774694911b09fa391c8dd8871269616d47cc81c3276e07bc79053b780be37740e181cb1e4242dc0c7827906c23f9a9d4c2650d664eac882807d27514ebe025849895eb134457a53ab80be377418990811d5a04a49d793ab21cd4ebe34b805f1bba131c18990811d5a04a401892510a4e446a9d5c05f1bba015c73990030d2e131c9d584f32236149c3f653ab80be3774912858b22363c84293802d24a14e2e3389272a44b1a3c028849e90e3028c43851338b6a46ea739c697098e00bc44ec671111d1bee36982b686270c4c141912a862709943598ead00be377418986fb0976131c44e91048df7017c6ee805704ee400c01793aa86270c4c13b900286270994189805f1bba1acc338802f0f664774125836104fe42dc37e913524461bec79047718b1a1ccc3b885ed269648940b385668b2309948dd87030cba193436884b31a5216449a546fb84ca1c0c2c682d58cba193439a4265a2661bec89593af1ce6400c1328671271509961328f99275e0b5472391330df644ac349805f1bba223496993a11d5a01cc9de805f1bba0b5472393af111a4b4c9db48458ce21a4c4229272a74300ac02b93a0a6d3058c1bf81909ce74ee4969888d275e0b5472391330df644ac349805f1bba4d0435f90e70cd219b488d8051226a4da42c491051ce64c629dcc2651f324ebc16a8e4722661bec895869300be37749dc8055277b016c02e9043220a446c51690e7277716d42688ff6a7734ebc02f8ddd05aa391c9dbc02b276b04cc04353b380a24c629d8c02b0d2604dc447c88f010d4ebe37d912b275b017c95c8ddca69716bc2d485ec85ab1bec895805f1bba0b5495cc4cf2235121e27987ae85ab1bec89592b9200619c48998693090e223c16a4487890e441402f8ddd00b2016c7cc90430b6a4ce216ac2d500be37749a58086a6cf04fc840534b80be37740a0911aa5734e7c024823b05aa121c882847522661bec895869300be377495c8ead013e01dc01381631f3201649a5808725a622349d693410d7e439c336936722694eb602f8ddd0092121c882847504764ae47568077013e009c0b18f9900b20b549a580870f62046437d912b022a0be496781cb208609e485b534b809211d411d8077013e009c0b2805f1bba34a408e9281022a113409f908111464d2a95cc04905aa4eb495c9080a75b017c6ee805722661bec8958693060204a404387b525a62014446833326821afc15c90e70cda32941c39134a573017c6ee805705aa4ae49d5c127010d4ae602f8ddd00ae1bec89591330f62046413b904306124b3a16ad11b25720b54540805f0282377216ad2b9090e441488d91330a523ab404f8077022a0be49d5805f1bba00b4790803121ce00bc8018487220a1a3c88d91330a523ab404f807723ce059495c81152502113437d912b00521a4c69486bf0cda44d42c983870e66096c21982d5081d4eae02f8ddd0062))) (q (ReplayFast.packedGroup 6 0x13a429a43af8c9e0eba5c1c71b0e3a2e0a6b0c4251ac122fe035811a908722fc4218634a00717ec4144ffd87061cca7e8c429103d1f8622687e09f931ad49604f99884a0d246b04f3f8caa1b12790d18f06dd39be8a488289c8f0e4420482ee9bbb117c20282ee9ac311143ca84649a5717ec38d87689a4f1c6c37a4187830e07d2650c6db15b1220642d8572903f0d0c409c44108c9203e2be85ec8fc7182c9c947e182162ec23ecc7a711751f1e564820f161d1eee40f88be8ee322ec3d3875a8e3313c42f64709917a210428346c781ae07da2cdc2ed09eb0ac437343f9809e2b0a1d7c65d0dcd0e962c68732874309a418e43978c16468a1b1cb4917ca02e456642fb841e2a9213ac20f1589099630581f6840701ec8e941ef83de080c03480671ac1080e0f78d8500ca35a20f7c05900b6017479f41618cf649ca07ec4db261102f633f868121c90276023819303be07bc2f6405f84ca02f407e809d1072441402f86a50fb2410a02fc05f1bba1f1c27a81610742099405e809d107244141d280fd01e21bcc6938d2b00e6166c3d987b123ba0464393824b04061064840828305323f2482190b71c8e1bdc1318363057a0e5c1fc420384ca02f404e8839220a166c3d8811904ea1ecc8ee885d27323c840b1807309ea0ebc0b083a1074a03f402f8ddd1a521d5c723809f008e046c10193b7008e1a0497482fa8b370ebc2d7859b210116be9a980fc8b370e843b844f5813a099407e86a70cd21b121d7c265017a027441c8e6f220905860b09002874303f402f933d1bb90e7e039914c85f7160c98c409d81fa137404e4275874a02f413282f90636410c0d1c6a504c5027607e809d26a6420204ec05f1bba439c018846b01fa12ec1d282650d4e02f40788d271a560ebc882827500ea01cc8218f9904721a943dd87b30f6221748ee811906f2221437b8263194212ac85b81a3073e0be417d859b05261e7c381900309d61b1c88d867b11024e549d1824b0e321c2404e4275a1ce0ebc882805f1bba00c425d83a5017a09946938d2b02c2400c33d87571c8e027c2d78f990f761ecc3d8885d23ba04641bc87af27461c9c12585f908320aec88d84f50fc2410c35286f7194212ac1d083510c42156413a47e186363fd408d844b25e51eee25d8771874a017c6ee80870286446a2d7c0bd00be37741d284bb21ce00c40b090030cf61d5c723809f075e441413285af1fa2165c82186a5095620dc41e91dd07761ee439382630656021a3abd273026a497a2d7c1612006439c056867b075e441402f8ddd006212ec1d280fd2236050c04387b30f62477408c872704960aec2d781bb072a1d5c37b804720863c8414391c88eaf017c6ee803109760e9404387b323ba21743f1939e8b5f03f488d805f1bba00c433d84bb10ba1ebc27a91dd049608dc23583a50d7602f40788d2702b6058c3cf8f210f760d9c18988a70ead058602f8ddd01fa0a4c0b043af89ae03f21d2c0fd00be377402c805d074903f6132805f1bba03f402a805900b601747cc9043220a1acc89940fd875e441407e8f2104ca1ac405e8077102503f607e9003009a02f41d7910500ee099435891bb107244ac694880f216e1d4c89c913509a216bc2df868d070e1f849a68771003a19742788fcd0a39203e07e900322560ebc882827906fe410c34c880f110e04647fe480fa25603f4801827920861a641d791052256099435880bd00ee4d6440788389ffb4b3c9bc82f9072a0fb413286b11a521c0c89c87850cba1b4c22d840f0d1f05941af43af80be37741d78029006200b401590e71e42391c07e90030d1e453c2c5837f1ff9453e07e90030d1e44ac85b8753226a0e1c2c98ffda44a3f3612d80e3031d0ebe02f8ddd2256131c34b80fd20060ebc3d8811906f23f342554ff580ea2e027e6c59701fa400c02f8ddd1f9a3fd47cc8ffd04f205827fed0430dee0e548f4939e9feb017c6ee81cb033e42dc37b827920853f3605e807500e6410c7cc819f0ded0ebe02f8ddd010e4c1c9b340fd81fa0eba2c8c671005e1ecc3d891dd0232220c12592cf08320aa475643af80be377489583af220a131c34b805d005e02f42c88e471fce3fd48218fcd0fae1f7c08c837925a61bdc25580870b2e067c08e86f11f313fd602f8ddd00ba131c7f3908104fe05827f3c02f026a497c9c5459180be37741d7910500ba090c89580bd04ca027c7e482a30636045408e8e72875f090c05e826500be1ac403b91bb0b22391c04f8fc9054e0a8c5c0831b1fa20ebc08d8fdd8c5e48527e8cb81063606c408d4591a256099435880bd00ee4d6402f8ddd005e090c2c88327026a4e2c15382a30fbe2e0496983b5010e01647cc459184ca1ac405e807726b2017c6ee802f210216443ef92d31fa242dc13f904300b64ed27e8c0bd00ee09943588fd12375164613280bd210244ac358807726b219c402f8ddd005e092c7e6904304fe42dc37e8367226a3c8405e826500ee2e0418a86b10b213f36895805f1bba00bc44182bd058e19c41258265017a03c43798d271a56016c75687eb25a64ed2756c69900b64b3c9bc835108760fe618687fd07f1399e34c8e638ce21afa5cec6290f1520e603b820a902746ec02f8ddd0b6a3f323f7c04902b10c4e2b88b9c82c3074c85b40fd80be377405e80730f8d03de969888d1471) (q (ReplayFast.packedGroup 6 0x5dc640499189963442488c0f90802103417985eb03c6077c2ef81e523ce0134290891119ea311c6408503058a258e0f48a9e9223177c2f581e503c6479c29080f908021034179804d008607940f191e70052095448882c512c6307463b8135132232d49fdc2ff0d3e016c92ac33324aa098a4c8c1e503c6479c13c81d119bd258e16281df0a0619cc9be8b21153e2ca444a82ff10621ebc244817b18e2304413e84cd18f924463648043181a24449fd8c36922307940f082ff0d3e016c13187e711321be408d8c2f0a52310207cc401081a0bcc0f1840703ca258c07c823b0486479ca058027282624441629403188e30dc18f82ff1321244623a85df0bd6148420681df080e31146918cf319fe501c18f8cbd05fe262405c8910a80f1a7401b827b04fa309468c81350982500602e896f810e4a8c9a040f992c6100420682f303c6101c0f2941f28364ffc07c831f047a504207cd3ff03c607940f09401284e03e46918ca905fe0c0401a8cbd18ca08f40888027023a25bca038d1881f350040f281e10236078c0f29425047a009c23980f8a84f50040f281e1188e0c0408d8c2ea7ff509c9ff8c44a837507c4b18401081a0bcc2f581e3080e177c0f2852108e6009c11e831f28465094a00942728363112a13c2c1058a32a2a12d42506020bf465f54258bd617942ef85e918ae0bfc8f0542383ca078408d541f92c6100420682f30bd6078c20385df03ca078466a8c3919ae3264a0f82c90a4211cc013823d063e32c4a0083092843046c62c49638802103417985eb0bbe258c66a8c392816147ca0fcc99059225c427f8cd0a81730e466a8401081a0bcc2f581e303be177c0f2823b23ce009c2908ccd08ea140c3398037199e25cc48e80b311ce507c4e687af012a20cc60c87b92815507e25f84c119a60a5460c541d996a0bf462e541b986e30bc61a82fd058650024b1c9630bd6078c2ef81e528260b0c1628c350476479c013852128122792a0cc40d080e48eaa0bc1e503c2046c8cb82f9023a4b82a0ad269010d504e200840d05e624f2a08c981004d25c60f181e512e225cc0135409a81213fc27d8c3ca81331042818cee927b078c0ef81e503c224e649c8027127a083c486493983be078449c820f121103e60f0897712e624f407c8c5d0a0630ba4b1c1e303ca31144b18027047632a41608401081a0bcc4be4963880210341799409197a311437981e503c211cc23a8cf319fe00dc352806912c632a4160867b0e4e50443eb4963997a11d467f80690d4a11cc679803703ca07844b18d19052a309409a84c1010e1ec4a08c119261a503e131930518c9258e65e847519fe01a4352847319e600dc604840d03ae077c20384bf0cde503c418883b27461ebc5ea9271095617e427c85590c421efc423853501e20bf418e89110172258aa07c6a5111a28e468754098bd6078c2ef81e5047a009c239852128123114a078ca904f209f46738d190ea234b43bf8d28a81f11cc67982c112e6503627e8d0ea80f11cc679867b006e11d467f8289184a1304a03496f91aa11d467f847319e612fc441896f0fbe02549698c25281701740435409a80a500aa03c05d0ead50161618980a80711d42399403058a2602a01c1e303be30f461f8c350ce609e413d827d187630346218031099a1a5c35f888910ba4e8c2b481d1031a30c2a00c1e303ca258c4b08026a7ff0b0c61a53fd823a465a9fdc043009a303461881d104f230ea910c60f085e48829fcc6d10bd94fde11f823d06394fd630880a70bd94fce8cd804722554fc60d481af004d09be13782a2864b0e1c19253ef88e611dc28c53ed8be6141a392c7250e52199a9f5c4490c5e06c490a53e98cae192c39a53e78f52218a9f2c449035a08129f1c68b25c64c6406f81f8a7c3245c11588da9b8f433c6e384c121dd4f7e25e84cb1b394f5e36684f0a77302241a081568f5710d43bc47098bfe1c249dc427584ea1eaa9dbc617276d44ae30b93d690fb0ffc1fd826b22550c96346825a86430c942028320908717cc421887ca7bb1a0c12d53db81b2466a9ecc6090c521e4431d53d7886a07d29eac0d903e52f7638e871f17b94f1e30493c6a7a717d441453d1885211143c98464a79f158c0b653cd88521dea9a6d34d11754f2e222879308c54f26220834308bd4f1e3cb877a8e231c442b351c3876a01e48e153c58e261a3a8c3c42308c509d6585918704e91bd645586f4a30f2c2c8c393c38c164dd63ca9374a30f086c5f041eba772461c0f5528b884e4a2a9e0c269063d1fd61ff83fb07fa09a418f877f07891f463fa87d103d54ef606c91a4a7731b6c2ff876ca76f10d43bd43f78bfe21f215dc3f705760db29d9c45707e60dba283c4e90a0d4eb638d8754a73f189c31d53998d0a4d9e39a865d0dd54cce3429332a6b3090c15153538c521e3a9a6c85b0aed4cf638e9134a6130fa422f52e981a64ba2983c24f07114ba60638026a5970d1c127829ea573178c28f52618d0e4c628e4c73b10dd463e8b98768a29f0d4439091048fb317ec3aa87d90ed145362f3851ea273036c0ac513586a2441620d9104a23710c488d51338abe05b2895c1090639446e30586c683ff189407c81fea20b0dbc40588bb0ed1439e22284250f2611948cd861705c61dea85bc24f0715204e212833b1025420606b919aa087) (ReplayFast.packedGroup 6 0xbcc07c800701620b142f585df12c6147c61084ff027a05c24b1c0b1058a077c022804112c631dc09c81e9011e28424b1c5df0bd6011429082c51a25223e0ef8962816300a42f584010bbe102c6068045008601042908c3d27fe30d40588c4328120a7461d838907c22ca2058c8830fbe20c47388c40800f001c07c80b1111e30fc98d8c4316421ac401481e303ca479c61e84cd0cd63104738885d11121afc34a91bb0b66312a98dc0070162223c61f86b126352c860588c410286020407c80290802103417981df27fe30d433a94290fb6201419b833305f2508c0a982251421223e058800701f200a4a158c2f0252223c62186a7164213049888c3c964300a4094805d010e1ecc42e91dd164230d433a9428964300a40f181e523ce2c82a15c02918821314a135429a7fe1c9c61a542780ba07940f0811b063630dca0fc6a5282d223e02e866b098e1a5c447515399e2326c65a4d138a062d12058c0b1026a0b1404080f90802103417985eb0bbe147c68984ff2812342c02881a5046e4e2c3eb87db100a0ccc17c942302a6318402b94289a2717ac2ef851f026a0b140408401081a0bcc0b84c9b80b61a64a0b4c758976133c41c8cfc82e3056451f40b1858a001c07c80290802103417985eb03be177c2058c75048608dc33a92730fae454c28f8c9b08da01743ab84c1098a33bc689804f072231ec1b58a9b165202c40b88008993717ac2ef851f22a619d493987db0f861f5c11b86a7026a0b1404080290802103417994270976326ca1481531072507aa14c02903be28fc50888d309fe5024058804f001205c463d4c9b800a015c05f84ff1935509e33a92730fbe4b4c3ed87c3026a0b143ab93a1000a02fc27f940918c233ec2698838a83f177c200877d0cea49cc3ef8831058a00a420682f31a0617ac2ef93110a4233b42818489168f1c6c5a351538cea49cc3ed87c3026a0b14014941f017e00143ab84bb22a5507e33a802909fe5024a0f84bb09a61d5c02e8cfaa83f13cc2c4881c9937318441c8cfa98eb0b1407c8401081a0bcc2f581e30bbe079464d91e7009a0954149852128122ca4a0d83e118e9506e0ef8175153d326e1628401081a0bcc2f585df1936147c5a24c9b89fe06924c8c5711685259e0f281e1112b0c6c08d469b912a20c43d74007881a101c34d832305f203e420082f303ca078400389910052259c64d8c0d008a010c61e93ff186a19cc199872727fb47744014c9b858a0ccc401937b23ba4df41248b2f965e01440228c14965f30740218c9c92cf17ac2ef8c47184e0b14022852119ea140c0478a3e800f1034203869b063e0be407c8029000e4ffc4b386750e4e1f6c4028333081a101c9fe8322800f1034203869b063e0c8c07c840105e617ac0f185df03ca07848f38521000e264608e8112800f01340f281e323ce0be401481e1000e26445978c9b058a0ccc401937b26fa31dc0e181d12827322466f913d876a4b1a64dcc3d0982326a597c1e503c6479c04387b30f6a21744028333058a2c8661e867328121eba4c8cc4719ea0b14281825504d209e45948b2f07aa33a2003c1e503c6479c4c8805900ba07940f191e703c22c8400381b7036a44f41da941198f20744670513d80b216d4003c6c9186632241628503000d2c8664081d104f233a24c8c05d0976326c59089911a01326e25d8991187d2c86162833310064dec9be8ced13231ae41c94967a7fe30d465581350666200c9bd937d193a013c637891183c607840e881c31936320c1da81b48d3703e4200840d05e624449ff899116421a6c4b38c15026a44f49fd8c96a27b244459089670d36305409a8401081a0bcc07c899127fe00a489e91c528220a1c64d94130f6a20149665413826a00a42f585e50bbe17a4a09808700ba016498192c91905504e0e881cb18de320c02792c9193a130464f54118052305409a913d054e329c1da8c8300b2504404384cd038632740278c6ea8231a4c33585eb0bca177c2f487b525a62014446940b0d7e314c25d84c707264c0a89ec6910d721ab464f8ca700ba19ac263888e92cf1a6c5908401081a0bcc07c891113224ffc0f281e104921f6c402940b12ce046c60749678d36100420682f301f224444c893ff04921f6c449880528164df459081e503c2259c08d8c5c92cf04d49ff80f9009e07940f0811b0802103417981df189a053c0f48a108d372c84200840d05e603e4488899127fe177c2f285eb0bd244f40148c35181a19d439387d702321a6c61b870580b645da34dc6c9186a19d4014872723ba22243eb82370022004c200840b2822310c3568287238a30ec4b38c3d08d61a6c3ce87050cce19fc624838b06d22cb234dc69b0d3a312c8fb8c3e92cf30ec61a82370022004c200840b009e1a0461883890cce0d9c38289670f3a1a6c3a18c4aa8231a4c35f84cd098e30f461f804f277630c40e18c329643100420682f301f224444c893ff164230d433a80450d9200a4a0887269643177c2f580f9008a1484200840d05e624444c886c927fe2c8433a824928231f6c44994090db9502e180812306652c8602281e503c232742818b210602023c0888c5293234ffc6558675188e09243ef8831132201140278c27280f07346405403823647824c8cc47005217ac0ef85df0a4233d42818a9f0f5e12244c88c270082))))) (q (q (q (ReplayFast.packedGroup 6 0x30b43b786e8a457312c6578fe7108a016c02b8d311986259c63546b78d6e1acc3578cc28d6f34c435b8cbe9657017425549918efe30b215ecd051a0e4c8c68140f981f2334c15e8991165630642678cd0980b19543754b2b808a01046668c73097e333c9158a5783c607842da81b6932303e466982bd1d5a00a461c85eb03be177c4c88045008601046668c9918e6334428d8bd509fa20cc3d1824b02ea024c55f499181f2334c15e8ead132200a461c80071832295c9da8b2b180a3322756c66f0ce233340288c98980b1ecc8ee885d00523ab466d92a7252e3334602804d18e60c4c66c870b07021cd2602c02903be32646028052a52f00a4028804f193231cc125836106d64a5c66c52a7a3ba21740148569274633340288c99281e092a756c7b310ba00a43a68cd919ba3ab42b4858927463332756c76f081a10047da873304b20bb2595c7b323ba21740148b2b199a19bc9d185691d5a1d4466d4ead8ea633649918cdc965701440278c99244631ca52bc1e303c2017402d8059199e32c464385b5037e0f041da8cdb0ea233224c8c2bd005203e46698c39000e103420081e10cd21a1c3448685199a0bb464c8cd914ae306402984cd165615a49d188330f721e8c37e8cc90266021c02d805913212cae6698c19099a32640ef8b2b0fbe30169b5824a965720c49ca8cd094af336464c8ccd0802077c2ef840b0bd201046398595072215c41b58aa71656023c0598a56858f078c0f28663254d0af607c8cd3180a30e4003840d03c6075c20081e519a24d9c013823b047a194c33082ed193232c401a86710d324dcca0686bf1112221c44691dd02324b4c393824b058e0af4a0792610b02134460c8ccf27124e84756540f8b161624639836b19b1503632984bb099e130c98c8c19199e16241048cd90e9a336a9b9c5eb0bbe344a9b3ccd101f2334c61c85eb03be177c0f08473199a146c27e891d12922f54417885109fa132409d82150aa903e661c85eb03c6177c0f280f926ce009c2398475199a333c668851b09fa12f44e684e3183204dc0ac88e6a6cf1004206823b05da198407c80070cfa30e42f585df1a2608ec64c840103be102c98084dd18e64c642c48cd907220dac0f48912a643078c0f29320a5db103420381e503c21a9c35691c3863e046a4c8cc87238632c226dc4f30ad20d849b340f981f2333461c840d080e264435386ad0d56335c658831f199e4bb460c80430082334410684fd09b54bb603481e503c213049769420932303e46668029000e30e42068401132201040268c1905da32649b98cd719a204dc2659389272a333c41992c90f72321c02c8086a7ff12ec26b8ccf271233429b9c67d0bd6177c3658d138a361baa4c8c0f9000e19f44c886cb240e138c106805319370944375499198e603e46668c3919ae326c0218c1919a2132c9c48991199d326e07c80070cfa014c594c4e30d89136e64c8c73081a1004203840b03ca07840478289053a0c7c664838902220d9c62c812514a903e6003867d008a013c26e86c518e63064206840703ca078434886a70d5a1aac66b8cb1063e333c02d81c3190e02fc2cb92c7072a1bdc3f5883b095a14c4a1040bf83c607840db400781f2001c66a8c3909b633340288c990592011460c802904921f6c3ef87c325a62ca46698cd109fe04dc26780bf000a021a5a3c6b50f1d2ca6028804f09ba30e466a8c99059231cc200840d05e617ac2ef840b0a3e334440e84ff0b1233641c8836b1651264696481c3190d136e0038c3919aa03e426d82c9193201346398043039a306226dc5df0bd611ec29080071872335428180f90802103417984db0086013460c8c73132207446644991932231cc1c0941b16512646639847b0bbe17a466c85951321136e2ef85eb08f614840038c3919aa140c07c8029080210341798c9909b6014c6898c9b03120e0c5a1877d168e3362689cc191932140c33982490fbe0a9c41887af097613048eb8cce9937140c33981df031e15a424488330f46092226dc1df153e01040f48c72800f03e4200840d05e617ac2ef8007188a344c2908cf31936309402193ff09b64dcc0488d0f281304f427e8a3ea6e733fc68784fd097a2cea98dc1e104e9136e0038401081a0bcc07c8d1319e6326c612804327fe177c2f58521188a136c98d8c650246082c048940d147d4c6e0f281e11072024408944db800e03e464d8c25008632a46898cf3188a348c26d931b1a321324687531b800e03e464d8c25008632a46228d2326e6136e0f088451a32136c13a4c9b800e03e46898cf3188a00a498d8ca9009a502468c84cd281e326ca148d229937508c18d8c9b197950a63498a2d1a1d503e00380f91a2633cc0148c45263632a402694091a32133463293a10f6621745ea8d0ea81333cca0484bb0982475c67f540999e64c6c6548c7f28121ec408c9429285633fca07827d1979503e0f281e10d4a2294a07542ba3ee017c13e8293197a49e4673542980ba016467f92c91921502609a81c3010e324402e92c919fd4c6e09a81610fbe4b4ca048d19263633fc02e84c1010d50260b087df25a604d426693a1010e2114632805b1a46508c18d8cbca63705843ef883126e64e546874d13808a013c6128b21839a31fa4b1c805066d05c60ef8b4302ee2a7a058c09b024602fa003c401081a) (q (ReplayFast.packedGroup 6 0x7940f0805d27121d5c043863d0f664774122811b282e05ec6388c8104d22e024ccc0f9033246e405780070bd6103420085e50bbe17a44cc82ed26060174015940f0cfa4e240438cab0f624dbc1bc820d27762afa4ccc9cb005603e4a078007033246e405785eb03c6177c0f291e70a362dfc13e8293196e338402d80870f661ec43da87c102322014058917713312dfe01580f9281e0174927805d0bd6177c0f281e323ce146c4e5802b01f2503c0cc91b9015e001c5bf808727121ecc3da87c1100a02c44ccc27d0476078c0f293570d961a9c9b7870304a2093c17c802713320f7c1984b7f80562dfa9abc5eb081a179420385df0bd207940f0831f280532ce292854e96ff017413e829319663ccc352941718b52afe02e942a9397272c3d8837902321ecc07c82c1057200aca078007033246e4057867d157e2dfc9c4935719564dbc10693bb2857325c79986a5282e314a9ddc4730d4e078c0f2823d004e123c3625357a712217415c802b0bd6078c2f285df0bd207948f3851b26de33d43d7863d24a2149c8f0941704fa32fa5bfc2c1057217ac0f185df03ca327c8f3851b26de34048bb827d196d2afe07c819923722afc05749cb81f20b040cc91b9015e272c55fc05d00b632dc13e8c9e939703e4015940f010d05ce64581c318f102be2f581e303be177c0f28c431846342c67e802b281e1314236805d26ae2dfc1608ca70476479c28d84e519e22afc4e589cd015e009c0268c7d02e61ecc043417390ba1e7c0b9848296ff310c6118d0b19fa503c9ab84c50bd6078c0ef85df03ca4eec653823b23ce146c2728abf16762734013804d04b231f40ba8b7ea7774d5c02e84c5005607940f09389010e1d5c68d87b30c7a1f040588c63282e046c18d8cbaa6af0174262802b03c607940f084fd19e2479c65382c1010e1d5c3da863d100a4944293935718c546e60cc942b263a308c8dc81e503c611d411e8027009e31f49dd944ca37303e40cc942b263a310c6118d0b19e207940f18475047a009c0149445194e013463e91b90b6a51360e18c8ea88b132ca22544b98221004205828718360e241b38b2ca893013c63d544798f60744671542ba63a50aaa21c02b288632e465a8c97288b05848cf9394a88700ac02d80870f661ec48ee811922ee32ac0b08cf4a857066407c81e303ca310c6118d0b197650ac67891e7054550ae02d8135005613f426580870f661ec442e81190f5e18f445282632856318aa20c1e303be01341bf818aa87f44f4647543d8d521e3aa1dcc37197e32dc9c18c56a8730c7ca115437805600c461e54358802101c22f5433949e29bca18c329148950b634e9250a85319ec3ab4f3f8cfa3cfc3755421904e45daa0dc02f005630d2a06c67d246150060268324a65304644528c62a4fb49f43bc52d78efe348244ac99118551c8e60f84bf1839066600393290d96225425d80f9081a078c200840b0bd207949b984730d0e479c1768199181a305461082c1006a4e2c261813d0fb6307c3e186b110724af460781530b6602c446884f30cce125c37787230e290666200840d03ca078c44a937323ce0bb499484bb01f2078426784c7281e310496b81a519f608dc160938b10724af43eb815318c216d44698a270136015c0cc8c8ca65322540f181e52652479c9b9d373099a133c67753739842132460e5329912a03e40f281e1265230346138c1518420b049c5813d0fb62014a058333181e0be40ac8110a653078c0f284cd099e131ca078cef188234440d28cfb08e60b049c587db100a0ccc17f8cb9047a4eec0138c8d009e4a9e0e18c7aa45704644564c9b89e64ca244ac0f9254e503c44a940d284230d4338802f28364b4c44686bf0d221a549b9922a912b03e49539401112a17ac2ef81e503c650048f3851b000e1a2411d8475004e50a43658c9aa8570be4a115429a54e50040f281e3047611d4013804d23ce50b463b81c314ae3222a00c0f9254e503ca189401285203e4953940f286250040d2942b19561a4c5168c9d09a24c6aa15c0f9034a4a9ca079431280250ac3d9885d17aa32742688a771072054aa18c02b03ca078434b805d24a23f9c0d293890a4e32ac629941702360c6c64b54018d7617ac2f285df0bd24c0c7f3884500b6015c02c8d01196e317c6458b81076a0a9a8a9cced1ce6327244ac02b281e1aec2f581e30bbe07940f091e70a361394a008ced19de1a5c92893890a4e33d462e889522a55006015943119f61a5ca0054318476078c0ef81e509fa28b44e68abf0d2e009c12a804d16fe05d463c542f815e0022a16c475285e222442e942d17aa070c52b8c8ca85f4e349a086910d2a4dcc698542d83c6079411d91e7004e013463d8bd518ed50ae01593a1010e016c02c8a57190a259c627542985824e2c7f387db00ae0164402833305f2295ca118c4ea837021c02c941aa843503423a81e303ca08ec013804d1862070ca0dca57186550360f181e5187e503434b805d23ce30f4018896ea81f050c09a8c40a81b30d461f8e7380ba39ca953c0f9254e307460685eb0bbe308428d84fd027a056453e53b580d215ba9c1c09b02463ce62988f38a6e716cc8dd52a7981a03e4003840d03c610040f291e705da30541608845184e1b2c95353678b664e0a953c68708e6078c0f286eb167e25f42478026a52f) (ReplayFast.packedGroup 6 0x17ac4bb840102e20bb4057800501f2177c4e589850a36266427e897103aa0b0459d80912811075609e8c9703aa314c352852701360bf49b0497183c607940138971153a27524c2c407081a0c744e5813d03c607940229321004e19844c2870328492a76160852718a5261646b80951309272e0f181e5097a26640229321004e1984381942512c2262c16091fc9333327462e8cb50582149c17e8b22931325dc200840d02e20bb4057800501f2001c4c4898d1332272c54e84c314e712f46784a3d812609d250dca73143602e451e49cb83c60794022802713962a7698d8095232d272e200840b0976130c9308ca70b12162c1608d1d18fa0e441b589649333001c200840d02e20bb4002867d25da4dbc931820c931b10342039438931312840f184010816079461b8c35131a083402280271312310c270930125b650346188c49072228fc1b5899a93131a9403481e503c2130c4c48e66931b078c0f2898d187a1a1c02280270cc21baa4c6c6a500d207940f084bd1cd6311c9b78c43268226264438119260a098a4bbc401081a05c417680070bd6177c23986510cbe344a4a4c2c1193905c6057800501f2001c2f5840d03c6101c2ef81e50476479c021851b2642009c2488171063a25244bb873d284925de4c4898d09fa149c62e4949986e30bc49cc52705fa26320b8c0af03ca078c8f385eb0bbe146c11d80050086009c24880f903c205c461e84bd232e236604a8274900f24ac107895482e307940f1823b0086009c8f38171052210040ef840703c2117c66f87b788aa2514297c20f123505c60ef81e102e1124623a81df03c230fc676817189fa24741078948815f00140f181e502e233ec23a80af033308ec0218026815f124462080f9232e318409180ae82e3310407c813902e200140f181e50922479c67781e103311246620800501f210340f1840103be07940f082ed034a0b04047893883330a5404a8d0b097e09d20b8d197015f32e4620800501f210340f18401080e079418e8c6105fa236446b802700860bb40d282c11469001607c840d080e07940f091b9000a308467d940f02e23444057831f1972046c17f815318c214c452540af800a30848dc8cfb00ba266407c940f1882066405781e303ca08f424881a5050e338ca23852f004e11cc67784c1285114be02e852f009e1304677452f8582021c3ab87b30cf64774677852f2891124607c8199237209f4057424598f6070c646417182e2001c36580f9033246e405786a70e0600146108cfb00ba26642068407048a0c74a0f8cb8848b001c07c8199237202bc2068401048a09f417642458cfa4dbc9dd820c82e346e407c8199015e001c25d940c800b25dc4cc817101f206648dc80af000e124429c8005017613f461f89cb147d02ee676805d0a4a149c67a8c5d0d961a9c381831b283e32d2002c17112ee2664248853901f2503c2798199237202bc00385eb081a078c20085e5080e177c2f481e503c211cc8f382ed26de28fc3db93031a020b0454e85291006201c62f87c123ba4b4c08d8245010e0c7c002823d0176009c0ba804f18f11ede2f585e50bbe17a40f281e100ba14942938cab23c20b0408d808705f21eda51fca3f187d26660f181e52836479ca1b449192ee46e42488c3f098a03e4a07817109e6001c0cc80af0cfa10042ef92510d221a7435286a1188e30dc62586cb284e08f43bf86e702a623b40ca449192ee05c427980f9033246e4057800709fa266467684c50922100420682ed0476078c0f289f1239526660b884f3081a078c20081df03ca479c176836292ef05c427980f9033246e40578007081a078c20081e5181a307c27e8c1d23ce0bb460a936f0582309c17bc525169105c600380f9033246e405785eb03c6177c0f28171181a25dc60a91e70a36307417b936f0476078c0f289e523950bde60f84bd006e04f40f281e1184e149434e93831966303c427884d0236217444b82f905ee1eba4bbc401081a090c1768171181a03e41608007033246e4057867d0bd6078c0ef8999182225dc353936f041a013c362921b031925de60f81e303ca309c2928b4112ea25dc9ce820c93331004206824305da303407c82c1027a46e460f8199015e101c0f281e102de266461385251482512c8e1815293331004206824305da03e40038199237202bc33e86a726de49141064171800e03e40cc91b9015e19f42f581e30bca177c2f481e5281e05c425d84c5099630fc676930123ce31e498182c113322a749188d00953b07940f0940b06664c1462f49998056200c3e091dd018605d4122417181f2503c0cc91b9015e05c44cc8c3e947f1494623499980ba078c0f28999186a479ca1b8c3d010e1ecc3da885d10a21ebc659863d188e49444e5c527284e30ba4ccc05d000e19f42068401048600bc17680870f661ec43da885d06f221449cd8c3d1966311c9b793bb186e3ccc3529417185d05c607c8199237202bc00385eb081a10042ef802b1332090ca2282ed02e2146c6768491a6de4e2467a4171939603e44cc8401081a090c176940f2372077c54e8a9f147e25c459d8153009e12445a18171157e31e254ec4730802103412182ed01f2503c0f181e5153a009c0ac88d0953b1004206824305da03e4a0791b903be013c2478495147a2a7459e8153157e05dc63c4abf8056))) (q (ReplayFast.packedGroup 6 0x33542d793792586191c68c879f02ba0a6463f8ce7017a0a3c65440bd8bd6177c056851f272a1bf467980bd009e3cb22d7c3a30b5e1dfc69641a1997a00ac02b8ce327421ecc3d8885d06f23ccc67f8d1302324de41ca81a09a2718f434c86a31a3234a42dc84d322d233ca671c4c5099e33fc9648d1883431ec41bc81e303c23ccc67f807b0b6a06fa07dc3090d3e14a48ca400984721f1408c826304be03ec32381a1001132ce2678699113931d699091d094930bf45244c498a4e286a61ec077284530d62628c749703002c08d4b7fa6861eba5a1c1e503c22d0603a811a92df4dcc4b78cee967b3344688917719712cee30184210ed52c8e6688525199d2afe0ac8116953f334c2638cce953b318c2618c5e95372624520c5290a4e340251fca3f122e08cc4944a3f844a28f61078940946f14a46234a1b943e290405c8a78939730bc09b8c609333101c2f2878c931317ac2f285df0bd231848f0852518bd261e2618ec0930b078c0ef92ee92e34e2c46bd3fd06652256262938889233244124c1cb19cd05c60028171181e01d460b807318261244124829318360e646068c1911ae30941628401081a0bcc205840707862cc2124c005183205c4607807511ae01541b38c25181a0b144b88077183e305c0398c13182a09243eb81190dee0e8c44a4971982e306449e8c2692931dfc0ca4725803600643658667001610042ef840b0bd21ba412d872524f9235e248800502e2303c03a8c1700e6304c6068c19080e102c4a482c1182a0a4c60d83c30732235c60b8c19081a101c613831f05fe2d6a4a4c00502e2303c03a8c1718320d9c02a893d184e235e248940d0976235a49ec2ff26e245da46bcc21092200140b88c0f00e6304c03a8c1700ee307c6068c1906ce17ac2ef889f1cd630ac61386a90d964c4460e851b09fa29f40848702892300140b88c0f00ea305c60c8367181a124417f8c2705f2308c0398c1300ee103420088d705e6309416281df15460a8c15281e92882304246bcc1f111e1b2c44f87030d5e30aa248cc0f00ea306461184910549223e60f84c3184112466078075182e015403b8c1f0d4a098c3f38805111e30943f291dd2716305434480731826002c24882b904b60dfc91b4491981e01d460b805500ee307c352925482e300140b88c1f00f6304c60c807d182e0bf420380f1081a0c7424848d18d621cf2447c2c506651ae63918c2282e300140b88079182603c41b381e11842054c29381fd14611246078836703c2053c0fe8a2882e303c460c840d080e305c18e82fd06ce077c0f0814f02e10d9e0028367187204cc0908c1900d631621b3c13f027204b4606806b185d075622f943282e3284c1078a2881f330f462184bf187d02be3288653004d001600280af047a25dc0ea8c41000e05c436585eb0bbe146c07c840d03c610040f2828504f60bb42488367004e19443754367834a338c20081df081601040478c7b0712223c1b38a9b016a28da0eac5eb0bbe0014057823d12ee146c07c840d03c610040ef840b03ca1ae409e8289050a09ec17688d108ea009c020808f01260e2450d88d70992075463b8a1102ea28da46bccf1194e0b04a0448d191a233c46538cfd09fa00dc160867b0e4e12f48cf87ae91a317ac2f285df0bd221144688bd5145a20cc34b87a327164c0a468cced193a1a5c7ed938a908b130c2648cec8d730014057823d12ee30f40f08289050a09ec6218c3b186a132451e803d0cde13240f181df03ca009c23a8c3f0d2e28e4444885d23ba4e8c12592230ad20d840c98c3082e30014057823d12ee03e40f181df02e20a1413d88450d7230d46218c47187a30ec01e867109924e34444885d23ba4e8c12592230ad20d84618804103251ae607c8005015e08f44bb8171050a09ec4228401081a0bb42f585df0a361ae44a488d703aa0efc26488d091af17ac07c8005015e177c11e89770a3605c4200840d04f60bb414288450d7204f400388d7011e24f4520494999fa329c68d8cf10a4a0b0427e8b408d7308f40f181e508ea1ae4013809323a121166208cef1a22342c67181a5108a12fc67d82090ea2345249eca3f121e13f4a048091167612f42648cfc921f33b42928cf491af078c0f280270ca2197c37548d1827a0b0427e8ca719563ca4659449198820b040d241d5929230f20b8c0af05120012058c215137d02be057898d015e465c05780f9000a05c4200840d05da075405883bf012a20e21dfc5eb0bca177c2f48c3f05824c0a058c08f127902be0ea8401081a05c417680af000a03e40038407063a235c24894251e5e243c01a82c112c24e2c3ed87df0f8620c40588bd5283902c609e8687008a25dc4688095093613cc0588c5f008a4c841df496198c60bf465d490f992e0bf4629449181f2235c203840d063a0754200817105da00140ef84910cb6258448782c10172327c4c383bf0419124605780f911ae04f4203840d063a075400285eb03c6177c0f289770a3612444b8802692ef078c0f28473008a009a46bc407081a0c740ea80af000a03e461f8c37185e04c417e847503c607944b89321004e474404a88d692e317ac2ef80450a36023c5248a4b0a72024c52341d5815e001407c840d03c6101c0f2897713120c740ea8c37185e04c429382fd1316292c047802683ab101c2068989063a) (q (ReplayFast.packedGroup 6 0x1c9a124c40d0802077c0f280e701d601241774007800e343a0c9c4c124e102f608e9250800f078c0f28007188a064c632824908e6012c24884d519fe149c05e85910b5e009c4e7829b0b2516be24880bd0b5e0a6c68c45af892201b4648806f197a02f40c98c6509aa33fc29384c3270e0a5c67345918922137c12440bd8922001c62280bd081a10040f082ef033223640c98c6509aa33fc2938491049202f46548401081607842618d1925b64c04692839118fe0dac575899b03fa25dc0368c9089ab09240038c450096124426a807118e912460038c450492012c239819318ca02f46548c0903ae3094017812b00ae124416d8cbd10c2021c181932d1a3112466128cff098a064c6328527092204ac05e8ca9005e494434b86a51a320a0c65e4491832602f40038c45081a1004177815703310b6e0f181e5047a01f40134249817a32a4679867b007a177c2f58519032631940038c4503be0794124811d04f230942658057010e06843d982b910ba477407693a30496011c0bc8c7e84f3103420081df03ca00fc0a682ef01d909262ef85eb0a3233cc0c98c65017a32a40038c4503324a0c15c803f184a04ac2658057034319ec01e925f0e4d064e0d08007188a064c66a8149232e01d465e819319aa001c622814903c2092418a8116849333fc3528069032633540038c450292465c0358c25098a07846918525264a045a0d0c007188a064c66a8149033207940f08077067204420c9c0bd000e31142f5840d03c610040ef85df03ca0c9c17781930332051c612824900ee09e407680270a3208f465e81a100b602f4654802f000e31142068401064e0bbc0cc811d03c209d404384d325a634644468e6684f302f40038c45081a100419382ef0332051c61280471641092605e8007188a1034200832705de06640a38c250326078c0f281e119fe131413a8249197a08f403a80270096011c2728c7f03a20a1c6734249800e311420680bd08020c9c1778199028e309426281e104ea32a4017811d0bd6077c2ef81e500d21a94a0b808700164b4c076888d0a3213747338d18833317ac0ef85df03ca03ac072804b0a31064e0ef85df03ca004c9f780ec817b001c62285eb03c6177c0f2823b009202f465e81930332479c0138cf30a3211d49418cff00d21a941248147184a00c4a0b4249800e31140f2804903be177c2f581e30332479c28c80ed05b6335411d802708ea33fc05e8cbd081a101c632831d127106660cc8c9100da09e46128cd50516074c6734199833233fc0c980bd197a001c622840d080e065c2488c6500fe149c2c88cd5063a04c41248a848b2301240ef81e505b60534072449180d6071c6124279833233fc0c980bd197a01cc5d78c648493103420380f10a4e0bf403f831d01162d7a0ccc055032602f465e8007188a01242f581df0bbe0794038807700f630946328c91025606646798519006203b416d8cd505fa39d40438d190f62046412f83990526339a0ccc07b00ee01c4612805518ca04ac6488193017a32f40038c450092066468c81cb19ce0a2c66a82fd115a1f9c3f5880525a60ccc04382b9005a32941bf8c7e833332446328cbd081a101c20584d3051e0a4c66a831d19ce0f0c17e839916b1064e430819300e233fc26182951a31064e0038c45009208ec0f181e523ce092401340bd83c6079405e8199184a01bc0c991e7049311d467984bd19fd066605e81e303ca13142658cff19e601f48f340bd817a01bc03c8c25192209e412440bd800e3114024823b03c607948f3802708ea33fc0cc8c650a4e274413d80bc8333001c62281e50092177c2f581e323ce146411d802708ea4a0c0f0814704ea02f613e84e4800f02b405e8c6511c6001c48f8cbc800f16440cc8c25017a319405685af1a3212441478006892301cc14984908b5f066461281370056016c04387b106f204643d9885d0b2202f463281e303ca1a645ea937919e6479c03b807319fe2bf46484591833230940158137017a30240eb8ca90b5e3464267867112ea32f402d93b1010e3f9c2c84975817a3194056891f80ea001c323c311168516be65485af19e6191c471c19910c30684612464783c2137413a45af833230940158137099651149ca8cd510660a0c3dc8cbd04ff016c0434199817a319405681e503c201ac43080068327078c0f28198817b17ac2ef80ad0a3e078c0f28125017a30940c985290a4e348c67f84750d6201c413f91d119e613f40498027012a238a13fc071008a25dc26a86530935064e05e8c25024a17ac2ef80ad0a3e103420081df032601c467f827f19e616bc50d82f509be12722d7c07119fe078404582752306164e2618d1884ff13f425e8a7901162f420c9c0bd184a17ac2ef80ad0a3e078c0ef81e504fe33cc27e89d5032509fe056840d03c610040ef81e512ee479c48f89d505ea02e44ba419393ae2b1c013804103d231fa05ec12501e217ac2ef80ad0a3e103420081df010202f40c9800505e6054c03e8c4919fd064e13f8ce7017a00ac0f181df034209dc14193a1195234643d9867110ba477412593950dfa488c1b08cf31a4a31fc0278593032509fe13f80bd83424e8493480bc8343131426784cb19fe34649968cf2817b026c0928057197a03ec69181a1192208e401593a10f661ec442e91dd06f2002479982fd19fe) (ReplayFast.packedGroup 6 0x4bec63c489d800e078c0f28ced08e6012c013889900aa2272487c0ad000e075c0ef81e500ba1a5c92880870f661ec4969885d23ba0de444684ab130a302c5398a4119ea243c28a8883153f0ae40764a418c421a5c3378a3914821eba539cc0b0c421a5c05681d70096012467a8cab0cde4e6c51c8a4189d2206a4c2c0070a4a4e347398985009601248a949859292077c0f280ed05d206924a4c51519dd0c9611e800703c607940008029000600c4017802d121e226479c88f700ea009c239915318ee0ba41928cf70cda35f467748998bd6077c2f285df0bd20794981889919d9243e0ef81e519ea226465548f783be079462e889918a5229607f807f000e077c0f28ccf19ae1a5c1818a9f095f00a44524303999e08f403a84af03c607940148031004e11cc66640ff80fe001c0ef81e501fe016c34c8303199e335c4598c590c7e2c8c92888a5806200bc6668c991133145417480ec8c7f016c0058029282d0c0e07f805b00fe02b40eb863f1816226400580290092021c655830326ad226631f8d010102001c0ef81e503c239cc65582e901da1be613a851509c918fe34c805b000e077c0f282ff22ee15bc49e87e70fd618fc33782b911324b4c37c8087005203b428a890f19dd03fe03f8081000e32dc65f805d1ce6325c34482e900920a9412d8381198232e43368d7c80ff01fc07f8270895f2c8c9284271800a10342038075063e02040f08abe82bb330c3bf8cc481ff001c365800500fe01cc03a84af04e2057407f8cfd1976323c44f85911a3d03fe257807f04e2001402a800b06ce03fc3f592d3010e50dc015802d130a30c207fc4af00fe09c40ae80070d96001403980750e7a164407f8cb719164b6468240ff800a01fc039807500aa0d9c07f47c5990e226c66d415d800a01cc03a805505f204240ae8cfd196e1f14967415d800a01541b3846d02ba310c65d802b0d4a4b820aec00500aa0d9c04081df0f8a4b3c6588c37190a3f9c0158c9711ee288c04382a50f621ed4a20880518e20ccc0ae942e8f8b001402a83670fd64b4c043802b14e509c661a8d0b098e33ea07fc0ff005609c46048cbb191e227c68f42718d22131c73980870f624b4c1bc888d0d7e4d043368271190a32347f08c9484e3226c6578cf91a66072c2c48ceb07024fa207fcc43186630dc62584c7113d01fe257800500aa0d9c003807f19fa333c62f8c3f01362c849d087b102321f1496a8cb704e203fc17c830114363402359c9490bca101c20585e90e2a1dbc3c5427198be333c61f800716424e843d8811925aa32dc00286b318be290467d407f84e212bc002805506ce2294263869700fe01e457e802b010e49443d892d306f22234624898900aa01e4627889b18d61a5c003868900361bcc3658c4524d62d0c51c4c49800a01e400385270a62311464986b38d961acc9204c4580aa226c6888d150efe345a612c77f0d9606543734afd8d2e131c6178afd0f620de49388527188101fe263807f005630e46178c37175e310203fc081000a01fc34b84c700aa0d9c0f080870f6204641bc84ab0b2e30946228c56984b131c34b800500aa0d9c04387b106f212ac2cb8119010201fc0f08c25196231168a086f6984b1a5c26392510a4e4b5465c4bd18cde1eba452c00500aa0d9c6698c4318c600ac60480870f6204645e88c8f00f232ec35288a497a3334c6318c43000a30249c18d1b06ce015401580870f620de444d92d71a3d09c6257800500aa0d9c206840728362f4404387b323ba3094138826b0639309667e8ccf077e220c64f4271800a0204151827106ce0154a0d84af17a2021c3d88379184a31147398aea988b1cf40034c25800a0204151827100f20d9c02a941b000e12bc5e880870f620de43d991dd0032334c6538c4318c6323c0b087572706226c67886791a36347c450c8a11a392f465e884c7181313146854bd199fa2c862678cfa95d7314c6ff8caa953f2a7c6678c5919a6335c3498a4d8a624942257c005010201f425782a294531a7c8bb82630612316226accbb197e4e3465a44af8102001403e82a5080e01dc206831d00f6002c1b3815315d612bc25d8081000e13542679373191a49842c592a689ab323ca2081c318f912be03b807b00fa01542578c43191e318c65d896109a912be02a807d00f601dc00481e1164250945148a47149612bc5268bd1033a313a5e8cafd0a521ec49158cbe801331846468c4119722bf4015809b05fa0022590c019000e1b2c344801b0d62199c03b807b00fa01545908c57189e30bc34c802b010e1ec49698119111a4b6435f8c6b168719b43858c68964301ec03e81e115fa1ecc3d8885d02324b5461b8bd5196a134413a4afda74229ca575c00500ee01f403d8cb118b2334c61c8c8719a200ac26792f92742335c3d8811925b2336c3bf8cdc958f50ec6584a858236054253cc04f130929ce0e38c3294371acc39e49cb824e272a4eac1b52469273e0da923891b32364685499b933602c60588213044224aa058c0b11235266e0ef81e112ab2514483822d12a925d60ef81e111e624a410889529273465c48fc14702960012471c4070bca1e3a46cca7319f902be0f181e5015d218620085df0dda1bac34287788b5f078c0f2865f0cc2009a2c9c4c304e91646357870289ab00ac9d0809b001300243d84491904e)))) (q (q (ReplayFast.packedGroup 6 0x33c433d803103be0794093808703421ecc15c885d090e03b2093c1431a1503fe00381e303be079423986870096145424f80ed25060ae4174811d194e00bc07f8cbb047a0b6c0138cfd00aa01d403c808718c6323c3d987b123ba0de43938dff113619e468d8d1f0d6e228207fc02f023a016c04387b323ba1c9c33c85891a3903de03f8081000e077c0f280ff01ee00a4018802f095d03de07f80f700fe049c2b783c1111a11d416d804b19dd0f0603f80f7024e11d41e082db0096011c02487b8878303dc07f81270ade078c0f283c123ce06946888cd1197219c429543c1996a0f0402d8ccd18ba04a40438ccd284a13522b7c05500fa22b2093c0ff01ee049c2b78055115b01dc66888ad197115be09380ff01ee15bc446ccb900b61a6444648ad98c204a4a0a88ac911b001c206840711a2505c18e456f824e19bc23d80ff19a20f04a12856f00ae1354094808689ab1ec49698119111a4b3c26a456f98ae3444295c05b0add0f0604091971a2204743498cb900b625ba093c0ff01ee11d403f807d05b6011c1e0811d024e04a429591971899049e08e807d232e049c62c452b91ee11d416d804900fa19bc688852b0d26222497391dd121d23de03e896719a222960948c608df331cc0948c4c878301fc07b847505b6011c07f8c7b01ee01fc33780ff07821ecc42e91dd274601f423a82db009219bc48743c188ea0b6c02380490cde244403e80870782259c295d38d1a210f0602b8c6081ff03dc03f80ff0a56002c025804700921be445288f70782259c3dc866f12224e349a08cab19021a540e88d3119d20edc94982f9130a20bc41988050f460cd4125845323b126169c6831326ce34ba488c00b1112223442e91dd25a64e8c0438059121e295c636490f948224423dcc1e1193a31dc3388cf50d261afc44491dd2446070ca0943c18016012c4528049008e11d400383c1193a31dc62e867100ae021c3d992d323ba223412586bf06d61a543498cf719f2243c67a43c180162294024804708ea020400381df0782489c279815701d60ae43dc87b325a647744468883271a4d046378695062626123dcc08700ae073462643c183c220cc42e87b91112021c9a0805700b21a546278c6b07824b1a520c179049526166558caf195a243e365870b0d0a49aa47bc52b00fe011c0e68c72914b078408e8143113b04ac9408c588df314ac00586f9023a050c3cec12b23991be6295800b01fe03dc37c808700b6016452b8c848df301fc2958049008e012c00880ff01ee4b4c44686f90f3a016c659479da5a622343d9885d08ea001c65a84d518e21b2c35883132682330434a868519861c2c33346f9993a325c33786990d7d14ae07f80f708ea01fc00381e303ca0b6c29584f30a2a1be43ce889d010e1ecc3d8885d023222949138c9d196a08ec456802700ee23da44ec1e303ca015402d80270476325a3cec0f708ea0b6c04093588df3001c0ef81e5023a050c072889d233e2292295c0f708ea0b6c03f8081000e077c0f2832581da0ba415140ff81ee11d403f8081000e00a4018802f005a0b6c07f84d123e503fe64e8c770d120ba412d837f054903de03f8081000e078407f86cb064a03dc0148031005e00b437c81df03ca03b41748c9d18de1a1c2c5849e895f252407682e9097103de040800703be079425780f70f3a047407380e5121e0ae417488330a5612e23cec0f7095e001c67d805d010e1ecc42e879d121f13cc5e889488f3b017404387b323ba001c0ef81e501da0ae41748883034903de257814301ee1ecc043805d00b6015c02c8c5f196e322c7fa83b50ec3074c67040f7a3ba1d7c0a180070bd6077c2f285df0bd207943438515093e03b42c482b905d2220c9818cad00ba1a5c33680f7010d1d7e04081e109ca09d2257c0070d96002c0258049095e1d7c27980d50ec221745e88ced129232740a18e72895f0124025800b015a17ac2f285df0bd20ae4069876110ba47744419303193a04fc25747618ec21ecc9bf476183ca078402e805b00ae32dc62f831b02211d7e0248047009602b40ef81e101d604743af87b3010e017402d805918f232dc64581d1227a33823afc00723ba1d7c63b8c9d0ce2092c375836b0d0a33da3afc85d000e12bc63c83131a061a1437544af8cde11ac0eb805d0d2e021c92887b125a60de444684ab14821d7c3b08c03046e1e72192c00703be0794667805d064a12bc04387b310ba477444e88a501da012c0238ead199a31cc9d183130ad233647da8860914b13cc28a8cd1244e333244ec00705720ba44418c98895f077c0f284ae864b017400381df03ca047419280290062039c28a8ccc864b047400381df03ca0c9407380e509e6145466882b905d233349138c99106614ae3d18882864b012c666869719a21f249a040ff80fe020400380ff023a0c946678cd700ba14ac66b81df03ca039c28a8b2309ca2f62295cead1afa3342192c11d0252050c67d83251a211206441848124e10c9634b800703be0c944a4928301d600a40258049057232743389154864b1a5c02e80ad03ae0784018938d0cde2224443885d06f21ebc93884ab09e614b42959283274e002c9408c0081ff01fc0f181df03c203fc11e88a5064a243c6808693113a4e343378889111a217496993a3010e15a402a8059191606d41da8ce103a2) (q (ReplayFast.packedGroup 6 0x78c0f083811a62226c6498269037d0e0635682690e9509ae02e840d080e078418f83c104d6263408b8073023a021c92887b102322cf429281c7192509ae1e084a10c7a49444c48a9b070232e205dc15d017a001c02c867d0d961a9c24386e70dd213cc28a82b905d212e400385150d4e1b2c38182f90a560c6c31e826b017518f60a188a48a57001c28a84f300ba14ac0a18cb91292068c8be939a8a57017404381a10f6232d408c81a28973017404084b9193a050c04387b30f62217408c87af0c7a4944293870318a60be418d81a3192d121e02c86a7000e1b2c0ae805d00fe1a8408e80870f661ec442e91dd02321c0c17c81a3090e001c03f815d0d4202040ab40bb80ba021c3d991dd0942001c39381a10c7a33bc05d9250890f001c03f805906364f6424382b905d2325c3938cc50cf21dbc66044878cfa1b2c35384870a56078c0ef840703ca03b42798515196a4e6c64b823b04b6009c8a3899a8d43077c0f280e70dca0392295c01b24e9121e35386cb0cc6199424342718d96121a0aec005000e0164138830300e601d435386cb00ba0d9c04387b106f2046438182f90346321444d815c86071a9c365840d080e48ec35386cb24820012138c05d06ce021c3d88379023202f402c8271060614ac31e869d188e1d5c13e8aea8a5717ac2f285df0bd2494429591e10a4e3442295c5250a6231821e0c69d0d4a32fa181c4a1158e50940d140bd817a1aca05fc00703be079407380e509e60ae41748c990cf61e7205eccd100fe0f04667852b00b213746668031017a1aa43dc9320817b1be402c84dd199a00c41e08ccf0a56103420381e1017e0c0c3508c5900ea32c435287c519ae0c7c59180bd022d1f1600c801b000e19f420085df0d961dfc33381950e161b9c3748cd909e60ae4174867719321e763d7919f0e4d1a8600c801b0062334400383c1199e14ac02e80590cfa10042ef812b0a4e021c92887b30c7a1a7442e87af19ae13cc612430380b202fc37c84dd199a00c4668807f0782333c295805d081a101c16385af0d42021c3d8811906f23fc4658830318b237fc2938cd7094e1c0c2cb83a10e950c0e1e08ccf0a561a844b38cd70d3a0c0a350ccd103c2047444e40bf80b21374666803119a20f04667852b19b61a843dc80bf19ae2c8c928811d0f3902fe1e08ccf00ba001c2958cd100b2137466680310f7202fc66d86a10df21b2c3e292510a4e1c0c18d8c588f8b078408e812b18b20c6c94d40bf99b61a840f181e11962227c64380bf0b2e12ac0da883d072a0eec37b47b999b61ee40958c5900ea01cc658889f190d1ee666d86a100ba021c92887b10a4e0de462c80730f891be602c84dd199a00c466880070782333c295805d0cfa17ac20684010bbe00141b38c390a36006c00c808727fe13f43d987b119ae217408c86cb0d4e4dbc3d7866705da19dc149827d19b23324658870b24f2336a359c3c1199e4c6c295c4c519a10f0609f84bb0a5601dc62c847500fe0b6c658805b00b2001ca068cd707820d9c61c809b01f633421e0d33b07823332295c47500fe0b6c02c86ab000e078c0f2802701c214aa31fc4f3153d14ae6588407081647dc96484d719b60f3464383a31355038633e92b080ff002c002804b00fe333407083c189963342070c07f01c2333c09fc05903c2135c13a40e180160014023807f18e60044009800700b219f402e81d119920a1c2958cb119ae26344598c5880ff002c00280470052016403f83c101c204fc3598287282218fc0e8800b000a011c0148c810df2313434e8a4c8c7f33a462d869d0c7d1d7e3d987b123ba0de4938863d0d3a1c9c65546b38782002c002804703ca0784359811a8d6f1494a1646b384d2078c0f089d481c301641e086ad0016001400980070cfa1b2c070926a87830f0403f800b000a0044009800700b219f4295800b000a012c65a8cb7098200a465f898d0d3a315c31fc12914990f0603f800b000a0044009800700b219f409f83c10a571b2c353866701c314ac070456f8d4a2e12295c6cb0022004c243c4010bbe1aca1e0c25d0052002c4c6838118be31847358c668703016c12e8129010e1ec408c837922ee2cf47998d00827f002c002804b024f049c26084cb19f5049e67684c519dd03fe2f2840726461e32070c6e701c21ba203fc07f00b103de33d926680ff002c98e40598102001c03f8059097647cc9b9805900fe001c25d91f319e2132c685405980fe03dc66980ff19e200c402c8cbb090e33f4093813f0d4a016c043863f26521ec2093c0f700b232ec02d807f19a603fc67880310102001c09383c1010e329c3d9868905d2096c42e82a506fe0e0463e83131a39121e07b80591976016c03f8cd301fe33c4018800703be0794243800b00ee049c1e08c63010e329c3d987b105d2217408c80ed261a13cc9b1448788ea03dc03f81e303ca121c65384d584760124013448780fe016407b8cbb19a6016c07f8cf1006214ac04387b323ba217433d83c12746092c023817918f9016607b807f19a60784243847505b601f40238c7d0a56074426a8ce500b250fa295c11d0252465c63144d581ee01fc07f8cf1090e11d416d8049194e19ec0238c7d0062001c04381a10f660ae442e91dd0f5e4e8c189824b09e615a468e8361273112be4b38156890f03fc3af43c181fe) (ReplayFast.packedGroup 6 0x4fe044915d148d0236203806f081a01ac18e81e1199e334462c84c30a4e2d7c583808901e629d202cc05919fa00246118cd300fe001c20684071a160234037806b027e2a7418e89610262149c0448a4a811b078400291f311b209d203fc05903c6079425d807f09be02f40468cd319fa342c09f8153197608f4013893918c604c4293809511d9054e09f8baf1272318a09fc06f00d632ec5d78c62817b002c01f8004811b02f404a808c817f077c0f280be811b001c0ef81e5011a02fe17480e4817b02f4046c08d000902f625d8007081a077c2f284070bd2079404a80e501ce0ae427986df017e02f402a806f00d601b40b9831d0b2216ec0808671024e33b46778cb5175e317205ec1df03ca039c27980e50572078c99080bd004e04fc337812711fa465c0a9413f91fa465c0ae40bda32e02f2093c03d0f3902fe64c8ccd007a02fa05ec23d080e07849fb9419017a262c474894b284a03cc62c40bd9536262409f8cfb1a2201a4459407f80b2002400381df03ca05c4272807f00961454192409d86260dac8f1407f9846307c34b823d0976001c0f181df03ca139461084730d0e012c28a8027093e03b402a80750b160ae41748c0f18223054293803909010166004807f09c6137460e8c1f183212ec003867d017a305c02c86cb0d4e02741498c15007a03fc3eb882b01c2326c9cd40ff8d4a01a408c93a8813b1a9c00386cb0012138c26e8c1d183205c425d867d03c610040ef840703ca078460d80ff013a08ec17480490e4a009c22f87b681ff05c433e829f05d24a5a05ec00900fe138c26e8c1d02e212ec003827d050e306c05e809d132203fc2df858d0ada30440e28c12813b306c60a803d0cf617ac0f184010bca102c2f4838b18521bf43ef883127460c4c2b4809d182102f614384e30012137460e800704fa305425d867d183602f4616876f024e20cc3d180e101ee0ae4608858d1f69049e01e867b27364e8c279856925bd02f660d8c2b0e9e30a203fc0070cfa4cac003867d2462001c33e8009081a101c18f807f017a049c0359425034207540448367081a100451a829505d907561b38401080e0ae4044829d03a9068600480070cfa01fc05e800b024e077c0f281a10572022407241a1800e02f400580090cfa01fc02a812723e601ac04481738342001c0ef81e501ca0ba40b941a18bd617942ef85e9197e33d46888d01242e47820b9d425081a101c18f81a102a6057407087d7023245dc59e813118ad0576677813118b9054e0d2813118a5049e004800702e247cc02c40e1807a19ec39340bd8012001c33e807f000a47cc05e803f00b102f6003867d017901fe2068407063e30646678cb1078201fc002803f017b4c84362407f999e01a466b81e100d601b462c8a29190e14c418487eb15c620ec0ce84ac80b3307c6108c27183a305c25e8e6a8013001c004805900fe1ab4070407f800e016400484bb281a002403f8153017a057417f812682a732dc2628cb8824f001c004807f02ba1034203831f09760164040812723e64c0400283670342054c0398245098a05ca0d0c1e1022e292c54d89890a6233ea0aecd01098a344209fccb918ae14a465f40bb838e323203fc0090976001c02c802d8d56481a004c13f005a016400482870ec1002605e802d027e33ec0a1800900fe001c02c81df03ca32dc02d80bb04860ba444c829301da00c467084f3010e1ecc3d8885d0232120c3d792790ad219dc15e40bb827e00b465b805b017a33ec0a1800900fe001c64f815d19da02ec8f9415d805e021c3d9885d03be07940d0863f273502ee26e8058801300b405e807f000e016433e8081081a101c00283670036002405d81d705b601dc796815d063a054c936936f284a510c5258a37185d075e03f80bd005a00141b380090176015400c801b000e016433e8081187e00ac04387b10232083403a8cb722ee340436586a703ad08361b3840d080e317c0a983031a022a6c1918f3682bb01fc05e802d000a0d9c00480bb00aa006c00380590cfa0204206840705b601ec03b8f2d063a054ca1b80870f660a4c0ae8c33039630ea0aec40b080e0f0c0f0815d196a321462b846b09fa026c4708a2f060e29820aec20d039632240ae8c4e841b337c62d815d89fa2922004c055003633ec16d807b00ee002205dc20d09e601640ae932d000a01541b3802d017a01640038c3f281a00ac04387b10f6a046442880ba82bb0834279800500aa0d9c01680bd00b2001c2698c3f0056021c3d887b50232214405d830300ea01cc65b8c8b1a0e1dfc98f8d048177015468091770a9e32dc03a8a9a805b016405d802b005a0574a1b9301186105760038059017600bc018815d193a13748f941d78dce09c4333415d800e016403f80bb0062077c0f282e9052603b428a81d319bd02ee05d815d00ba128405e807f00b209ac13e81d70c7a021c3d8837915d60b1c4c48a9b1bfe3442163c05d010e1ecc42e800703be0794928875f0d3a0ae407684f30a2a4e6c67a41d784fa08f4056805d03c607940f08075058e4a04013811b023a11cc04387b106f2075c2439251094e1a742cb838083af017404387b106f21ecc42e81d71a22301c67781a50d3a4e6c33d9251095613a4296881a890f017408e80870f620de40f182c703be07842928275070216fc0c694068703))) (q (ReplayFast.packedGroup 6 0x179621681868b5f179c28c459384ae0a9a2c0c42d03e915be12782a68adb011c7e64531897a1f2207dc06101f514b609889868a57077c9fa42bb88320aea288c4c31af9136e34b8a3889ab132451644b1801a12c215ec68b057909ae221826a80ff19e403f44d38d024efa25cc32d2861064e02e8192895f04249dc44a78a764fb2243c42b216d0eae0b483aa8907018498641dd83ba1e6a240c03d2735068e03481a288d30d0443e43c188524f2a1dfc4310d8d061e3088186875316dc2b643a7809e2bd21d0c475257d0e0602388a286f7019c44d436788862ec21b1c41722c10c96298869d06024e02189c1df10e50c1e0f0886c827f0dec09f430388524f1a16ec6170f550b6e270918280fb01f47fb405180a23292163c1f503ee027c8e0426d84da01ac15141f9830a07e20dec62903790af624b861527c509de3cc80ee84e310141fd834705dd09ae1a48464848b111c1d0420d88120ff412782ee83af105c69541d580ea4a4a0d0c04f0b0649820bdc61503ed05ce372846882e3142c28885ec82a70ea41f983a6827f0594387409d80da47a2046c1e303ca135203fc36b049500ce04e807f1846001c44780330caa192c348808d0cda30a40ea9296811b027403f8c23000e023444780330cb230840d08c270d5e30ac09f8c2c811b308404e8c1f00fe308c261800902e200cc9908153011905c60348063182e191c607415383ca07842928527184e054c607408d8052027460f80330caa192c348807f1846001c0ef9271106e21748ee808d0dd613cc5e88c1d165e013c24784950ce2092c6088ac102f62f4a0aec85d17a1054e18a811a813b00cc35884070bca2d1a019c07f184602740199372817f002c8e84033813a12ec03f8c2303c6079401986710cda305461492f123cd00ce04e84bb00fe308c0198c291842130c60f80bda5e24742019c09d0976001c8f98c0d08f61004205871700662cbc027805118220e441b581df03d22aa2019c717013a12ec00391f3181a11cc03f8c23017a309c34980090802102c44792610b16304401980bf05ba3294145838c817f304416d8c170e2e078c200840b03ca30541c8836b1346092c01387d700aa01dc08c8152813b01fc61180bd184e1a4c00381e303be07940f08c2103aa05cc614866d0d7e222444591dd10a2027460e84730d0e02fc60a81a102ba009c2d78957125a25f4375821502e1068634986bf110e046400580551afa307c16d8077182e054e99f8c0e817f01fc61186930d7e221c08c800903c607948f3828b04ee015460d8c171afa499460f807b1825027603f8c230d2619b435f888b10a2222442e81d50012001c0ef81e5013a28b460a8c0d02a603b405f84f3023a05242a78529181d05ce03f8c23184e1a4c61081d502e630745169341181a222442e91dd03ae068460a41d783be0794a008049182203b401d84f3244d068603f8c230cde001c342803d244e4e8c26d824a82e7001c342807f1846309c34981d50b1205cc0d041d580fe308c004800705ba02347ed8c14834316240ef92e3158a2f6c0bb8c1082e711cc6108c2703c6077c0f284d1183e14944f68b49159a05cc279848f0a2a009c606805501661fb20b9c1df093e0d8c0258c0c82e313cc28a8555016630320a9c029009a054a0aec029009e092c1b58c10813b00f404e8c1103be21748ee93a3049615a49b541538626304205ec0bd132230ac003807f184604fe3a680cf185102f64c885e5080e1e2a046c07f1846002400382b905c60b746068c15006a220a03fc0070cfa02f435392b1027e001c05e86a70d9601fc60f808d182e01a493b856e827f001c00480bd0d4e01fc60f873d062a303c2938c20817b309c05e88e30d5201fc60f808d182e01a400380090cfa07940f086c509760a6460d8c210a4a15bc9c382f91826049e039811a817b309c03f8c1f011a305c03480070cfa17942038c0f116612eca1e86c4811b0a0c004407f800e19f426b8fee80b301ac48f40098012016403884d9017a31d2016c0db0dcd002602c84750012001c0ef8171005a12ec26b84d11842308c60e866f00fe0b6c01480470092304460a809d18521a14046812711124e3435f8c270d2a1b2c935870b1855049e42e91dd244e038427982b901d502360038009005a12ec02c84d1183a135c611866f08ea01fc16d802902e2011c6088049182a0274614868500fa08f40f192e901aa02346138693271a4b9c444856923ba092c1b087330e6a1dbc32e8860811b002402c802d00fe01f4257407f89a2307426b8c23183212ec60b86991cea4d04607888700ee046403f86b1187a46ec17c85b504c60194609407f80ee2632016d31b001205c400391f300b200b49b98c2280b3002400381e100fe0164046817123e61c8c13a408d80b201fc00381e1011a00148f98275108a33ec25f8cee811b02f402c807f000e1034200840708160784037806b063a02340938cb719f6317c96a82fd02621f9c09f8805108a0ccc34392db0b0247cc15c83bf0b16096c148838c824f01fc02c806b03c2049c2c98c60824f01fc02c808d080e01bc206806b063a01b402a80bd000e077c0f281e102a604fc0448367026247cc07280e7017e33bc15c84f3034a19bc093415388da001c25f84c319de32e464686870b0247cc11c92d50b1631043f2932718f5) (q (ReplayFast.packedGroup 6 0x8fc1774c6d94ea4a62635c6d9001131a616182c11c6d319e33f8683071530fe33793b4921f1a0498c4517987e145c09d81451a6d1466309851886af0d541ab890e98cb185428c4c578476315a546c49d071d02d605a8a8c98c703540134c618ca619843774c5f837205b2407c585101d317635084510b72485262dc3fb0f1d226e44d90a298b3100c0b64c57847a0a7a629c44b0f1d313e2158e46951f086c1198227151d313634384968df31a1c37c40b3816e02cc5484c4b86a6393250cc633046648241138a18989317d42f98b10988f10b40ef8747a3021d1c2074c4580e2055a620c6570c961cba0bdc0d902f530de21681df0cba1acc39248618c664a2410d823314551a3634688608daf005436b47098db6107c3844c2b883e1eea60cc611077d2f6670c81e91dd9168e2d18828970b0b7499993b694731c745c2499b8b3e3caa476d19f01ed23a62228c2a915b1c2c398864b23b5223630881f685a30b4494a435f87d20fac1af479d8d12096a389c713081d04460888a3885a30b4461b8c19045e2f321dec25111590b46620931501de1abc2288631186e077c08e8bd908620ce47e3896f242a0ef43ce88ed0e260fb41688e1f027642aa1dec63108a248546228fc703be10c48c0899b262a1d0c1dc83bd081e0b4405281f703e2184462388e9090e223454d4c47985206440208c3c988b10c40ef816902c60b440f84bd9988204745ec4c4387720fb2389c3bd0e25310661b842713120fac98a842713121144318921507723f1c07781df0e26103c1a286fa987f145c69e81391b2930f661e813b028234e2476c24f11d930f670b81331b3d30ee4948229137927b600689ec8223007400b8110987309040118019036e0f325eccbd906991c4e0b48712985330a45e647138e260d7a61bc22315ad30d608a8204986705bc8824c31882e0f448018c2fa2be48ba3fcc2a90ff130ae1f59186907718bc41d41f98c2210c406e81f898530f7c5c9436f88260dba613c4170ed5309633c87268edb3c843b64c23964224423f5c5e30fd5307e0bc916698370aa420c87bc9833109c798476d88361db23f8c80906dd0d96006801d03210b2e3f887bd06ca0b2a575cbff15d62d420b9c43302e5305e219840e982b0bb436586890dcd304e00f80190221304600e80170229303e30685ed0a1a16521adc35b07890db61a8836c981b0ce41348447231915962b287149817007400780e698131c842fd81792209301e21f9308980708ec11e82a0980300fc0734bd981de0c547e348a1889622825e9c43f07d21182323c6a10c8e0fb25e8c31506991bee18c86fa975f1a0c1784b998cfe1cc25c2c60322092d7e00f801101cd2d1e024804707112526217894908c51a1637f868491c32c8447080e8968710541664b3da50201dc03584e4965f002c0c64b23871a01341c5455d8aba17b2590c015001603a2584c02100260392583c42f0e56183c3be479d87b61e7257ec5e50b8d2bd625d84808f3b1e745cc4aeb8db62faa2d1c5d10b451d9e147838e857f0afc3b34ae38cba19543a54ac78632103a560c62d0f1d2afe8258faf0592381a54fc6890dd10c5e18b92a8953b19543744a9b835a069c0134a75808e01241c74a738c1a47924f6c00b0229252e3188700929327b416e46fb814a1bea08fc9491296047c0958e0c9337185c0ef93b713361b2c0774a578d8e025a3cdc5630bd90c4e2f2842d03be185418984b10f361602526c71702de459a346c3890d1a0e32525c07b037518f61a9863c9493107c6954a478082063251cc073036928de35691c4946b110c8a5487d81960b8c43e8026945b18c48b54a298d4e50f24f6c38322552756156833905dd26ae30b912b07061df24cdd31501de18c4357889e932305dc8b3498d802600940c649898886118a4c3c4bf1b7126161a983c28d8f01b4363496fa42a01cc8a549678856060c06e81f08e1f1c3c1764961a4161d924a5cd411bce04dc73f49499a8234dc0928d94927301b40da491f88120bb2488c03f012d243e2b385ec91ef0d5420748ed8e7a4a3a474c42b04b2060c1c448e380da06ea470c00f037523661a2914691a301041c748b386fe0bb2456c0dd05d91f9e31884510fcd22961aa81630711228e20b876891431d243c7489fa2d6065244ec2410e8d226e28190889133176495c488f88060e22446c6510e5d1ed60f1835522c5043e08787b491071e6498a47d98b6e171a3ddc71b0fb1141e1fb87bb0a0d21f6150806f054d01d603a811490e7452c04f870090db452c052870090c31cbc1c6484582fe060c01345078bfe1b6c283483ba7e2485240dc6cb05dd1fb6215840906ee0bb23f5c4ef0e011f9e45880751f491f26325935a8f8b011c9bb47b9823209823b0c40907fe10343b047b788120ffc1c547b5821a009a3d5d21522de06ea3cec3d717551d1e1aa80268cef1d1c33b41878c2a10b40c3831303ea0c1c258879b82fe009a3b0d1811612103a3afc1f703ea011c94c4757881e0dc4176472586ae103a391c64f0c961d2a387c2af02291c0690a914b00e6045237cc04b093d1b5e00e81ba8d8f01ac9ae46b3814a0ada358c25905e11a8631884510f1d1a561bf82f08d0b1c0433346778e86199a163c611058d141e05b853d0a0d19b615886d68c8f0ee490a463f81e2452a31ec449081d) (ReplayFast.packedGroup 6 0x2b1e32c916b0e06100440f48138c5228143188c8f06330cf432f865108ee11cc670831918ca3454374862d0f06186616e8df10b8d0c6667083190b9a33840ef861122d618b42e54319884e077c32f865906321864308916b0f06207c381461999c2111418c81df0b8e18b48b5891d084e077c012866306960254698914702ae0d7c56386188633338450280210cbe0cf40ef8445084e204c20782b706323f1c46748139026197c32c8937867e1c0a409c445004a198c1af8d30867b204c19e8431088a197c32c870303be0ab420780250cc60d7c41647ed87d6121c1a287ec867b204c6708d1b1a0634f44098ce11a36281432f86590e060cf449b4d3d9026338468d8a050862197c32c8d3d0e06379c31685c71afa038c32f86510dce0b746f8c58d2255379e32f8659102633845028d1b1a7a1c0c07184310ca224743738d7da2fe035c49b4d3d9026338468d8d038c6228b42288611242a26fe3ec9314920f197c32c8d2c8a5f14bc4df89068adf0d142b74cff919208bc48d48139262204c5028cff045623f267fc813140a271632f86590e0634a464748139262197c32c870319fe1f844ad88130bbe34f2409c7e112b6335440989c499ff23f467f88fd0cbe194430386090dce340a67fca2d19fd34f69ba89c58426271269bc65f0ca210d4840912b0dd634d68fc877c926f204c46f447988ee11cc23c857f101e24da68dc783123a1e62071c47708e61854071851a91bf346c46f4cf9867633e2699c65f0ca211dc2398b090a361474692c6130dd1085610a88c9043e241a10ac2151a4931d61188c749a63109c22f4d2f8d4a01a48ac4d2d8e0634a60858fc699170f7449046198cbe00842ef8619081e344415b49458466322a467c21b0462233a46fc8df043e2512692c22b119d347623a84731a3a371c25f8d23898e36aa68ec47508e643044c390ee9a3708d411088ce945b07845164d198c6a39bc43b4d1583be18548b54d138c1a1652682c445081d31fe0bd90811a0925ee4bd8c7f1b41344601280130862035c60c819103e1343e84093db0dd5342e1a583eb08cd341637593b699cb1c0c3504c81804a006c1dc9316941318c42f649df8c2a4f524bdcc81098e133484349378c1e1652495c417231d248620d9173200524760ef861722d508361068486921b43642818e3c87870d4c1f2843f078523d632f86510026008448e89df121a07a447a80ed0dde39241138a090db625ea486c92b126e08c44648d05121a33944908d078a76210a4efc91d0cbe19444ef892b126e08c44648d050dde243436d8f2293bf23d41138d06923b277c113891c9a0b201c47a8d04937f14bc112894491eb201c1138223044a23d413589be9a0f25ec009802113be03b405c8df09a0b24ac1358233123527c647e854313e114be10c852e99db182423b847919d933860ef8ce09a07047400980211262039c11489c51a030cec8ce4ced83c233b267fc95b042224c267ec9e50db6260267dc443275533e6220924699ef115482847278cea1c9a67ac42908462e62679c2c301c133c61618cc099db18ac2f64cdd8d3a33724b1c7db044a258a403cc8f100d33ae34f926499d318b42f6424d807a0932673d2eb0959339630f892099c711348a54ce18c1623b266fc6390bd9337603482ff262645da66dc6590ca21b124c3c4cd130d33661a9842b260d335e1a3824f05e1335631c863722d5334e2118464980b27c429d89e491db18a48b546cf807619ec476848886471b2c36783228dbb192c60246458906191436e4cbf88aa32fa4aac427058d02c6058895499a300f49d147798c121de255cc69902862ae2667c0630a4e4b72666ce7123321a5c9a04cc98ab248148b34a21a412286453682251441192611c8707074619241dd8266998b01349b44b018e9a017a55cc6bf254609fa54ac14925312a3e5478a950432083c55c4a959602089454a4cc38b6a080a5bfc4fb0ce62dfc2aa4cc18d4a120c41380e08ef310a43bc472785861c9a65fc12d232532f600a84f099770b0c07093fd066d32e654586db14f932de21381f0996b485413a4cb38c56110c90a424d8cf60932658c0d90a3932be0358096995b00bc043469b8a0600dc34d937c99570da41618246993700f464d4ca986d24352653c1a5214e0dac7754ca58fc21c0a64fcb4b0db62f9a230c42307161182126c24d091132760d2912506d242aa597c017165d326e8cf84889077110c41d47798f2e1de264cc4290f2e11923b4c8ab114513de38d85ff0eba156430e921110ea21dc42c91490ae61da43b283f109ee2062457c3d108ad219643288ae992f1aac9604565a0061c849a6452d80c614b2258c1df096101fe01c807e84d71094135435d86ba159264ac40d00121b6420082f2992700bc0d246f180e61bc2242c073090932462168845113a0e42647c21b044e241a37cc5b50df1323664380ec9917086c4a24c89883e1da2643c01d0319249631980b1128a08b44834131924a1c6c49b4123823e04a409181311a7932160a1813d1a691be603d84b68a2b145437c4c819b3612fc6ce4c7fa116130484a4a8d8bce17745468594885f10bc3be44038806452a1c5c40307f60e2a63ec01d001e03a263dc167031931c611d8c7098f302942074c779e1a07a471a4c75844e232231ec1e10c7931ce42281f498e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e00980268ee7474432a84f08e1710e43fe882508ad1ae6261924b199d14c635280690a62398a34dc58b1e69198e8ad8ab114c9197e03385108cb300fc9574651808a12622e2cb95165a1b6c5c545bf808201b40b181bb0b7a06422d6c67d0dd1161602d8cac8a5f010491444a797ba2e0c5c4447782ce45bc1fd81f488eb078430585ad242911ce00982f305de027c8e541eb884202e40f5435f858225c21adc0130192318a098c01301a21712046c013011a0012090c00f258903e6385835a816318bc071401b8c521e1a009c013024228144a2801b016203e2090c1310c5218ec3058013024214ba098ccd5002607840ef852e81f303bc00987990c62247200dc131002702c4009842500360d24222845f01f2196440380130036197c32880d7277a344484086e719ad008631882148037196450288cf0026109400d80211f8e04541af882c86f71b64253433d87ca47ba18cc0d705d908563c9920c824302c407740f98c62048435040378756103a012c4450f11004e0098659140a00944678d330c2a28b2012c659140a004c9de8c8f088602c43188a2d0d42485430687d880271964502802506320cf432f86510dd6004c012847508e643c4868910f097e274a009c0250cb2281400d801300420cf435c89d31a3a00dc1a5833f01d248a48cd8215088630d201bc33d004a02c436c86b913a6347401b8659140a114c3288475002611cc01089e5130203e4a0282c5034a096c13d8b07254227dc23e90d321824074711806905fe03a408e930e867b009466d4037804a11cc867803720da0cf468e89d2867b11cc867801300420a340d2858512e6140c1bd8e34806f1ae436c8651002627944e9898108fa0b0c4fb81a5160e096a012c65f0ca211d40098473004212ec19e86eb006e139401281a504f6025414680e90b7e11dc33190cf1c6a1a6c8364477816238e483882c508ed198e3358013004203a423a89e5130223f405b8e2b1c1a4ed470245bf816211d423990f1222e43448879033187e41ba012c65f0ca21bac19e80250ee61e4c01245858026008416482c31c6a0dec8364477816211cc8698013004225cc281809501d238e21bdc14d01d100962398475006e139432f86510dd60cf425d80b1004a006c23b86630d72235400390f1222e4344887867b11da446439785690b0a16fc4078cd1145a1e0441581b700be0de41bd8f8491db1d4c851845d050a41bc9da903291cf0b24160906e8ee7004c2398021276e4474076890d0ee638f201bc65f0ca21bac19e80b1006e23549e685d92419237e22091a091ab197c32886eb11d900de009802111be03a4271865f0ca21bac19e84bb0cb22814058847508e61e4c35c90f1222e434471b8dc90d3a00dc09988e711aa2404928861f1085237e271865f0ca21bac32c801b0cc6008446f84270696055c47a912b123a185c3be8d37269e18bc9e4811a91eb19441a588df084e0474271865f0dd60cf425d80b108ea11cc35c90f1222e43446e4906f088a00c402e808708be1ec4143811922ee40ca46fc013004203b427188129193443c88c875321451a6e339869a90270d2c0ac433d8cb20cf23b9c2c912e51966058920e8acb130c2678da88a8b17ec2ac81790ac911e638d8e4486bf110c0f080250cc60ab41af840e86330c644eb854513a10c6629d853f139903e623a84730a8a41b482984bf20bd038e0858ce28163197c32c80b119c2038c6528931044623f2071cce11262083c4ad40b18162197c3288a0501c603e418c89f11a1e201a18cc1e10c6228b4228921508f21dcc4df40f9940a11dc23985191809038e50280b101f21e0c0718d151809038e0718a0501620c6419e89c51a650cf66028a04863328146028a0508e647d463a40e3940a197c32886e90dce038c18c890718e90c66071880681f3281432f8651063203e437480e30dcd0c6650289c5140a0c6410a40f9816211dc2398c65180902c607c80b1067a2514502433d99c214ba089c113067a44c43a790b2867b1d343a990be822742f489d8751225d02c651680b1022603e419e865f0cb2004c010831919c232943028ced0c0e039c4c686b91c6e3c3c0f48cfe863311443189215145a078423b89bf0c2215fc23c860d11e902c608980f9067a1e0c0588639140a346c098c233044e246a058ca2d22d6077c00393ef0d721e440584113867a197c32886e9022628b437580f908ee11cc9ec8a050262146c06c8924826303e419e865f0ca21ba40898a2d27b2237c50241138cbe194469286ea81f30c640898a05138a03e2089c0f910260cf40898a0f0cbe18a456341138cbe19647e8870281f303e418c833d0cbe19440898131060634cc37541318632204c19e80f9022628142228215078218c498a812199024852089c65f0ca21ba45848025002611dc239818d18ea28143148131022645ac29086b9000d044e32f86510dd22c2400d80210c0e1ae471b8f0f022607a47508121119104c60098025031a197c32886e90cc628b430386b91c6e1cbc787911903d204c2507c65f0ca21ba430388ed8d724472409c319102503e618c80f910271e5450289c518ea281235cccfd141d03e618c833d0cb2194423a801b002611cc4098b0918ea281430285c313a623b404b86c501f21ae409988fc90270c6448388130c0a201a409c8130cbe) (ReplayFast.packedGroup 6 0x3d22c1c9c1131623e228cc98f12fa0ca44e0439d8a320e744ad8f48873b0e8c1ce90068a33413c1ce8f5488b7111422d448b8af64cba23cc76d12f9116e22d842908f20fac22f447988b603d4008801f003208fc1208429081e001407685df00121b643be85eb0cb6194c332873508f24544245851888f3116c07a8011003e006411f82410852103c00280ed047a08ec15180090852177c36c877d0bd64b6c28c445b8ca619942c184790846109c22d873112122a547938b09134511e64be858308f208fc120840f07d608ec0ef89090032078401183e9036a48b41618c6f0382320a484c0110046062a2c1c97d0b06117a3b6ca0b0db627822c1c58308f2108c213866518062e6432d8653002208ec00f8a950d8a1db404a80e48edb1db416482c51f791db670182c31c21160e23c876d1212109c21186530022008c332823b24f61cc42c189f112263b4c1618ee89227244c16181cd1b01244e0e68d988b0708ec84290050b063c9a484c76d08c9160e16185828edb08fc120876d081e1db422f81df03c2004400c802307d249ec4e7413593ca1c7409a4479801246044b484790edb116c62b447988ce109c21186610ca60044011866503161db43988479122624cc1f4890913a61bbc78f81cd1bb5242648a8019004606d4481819b1ae6073475e447988461db401184270022062c23383cf08220fa44c184791212198432986e902ea194c33287310022007c78f8ee512ba0b0459544798ca6199439880230022198400c801f134e2594107893f1966274c0dd86ef01da265c2de80b908f226724c1c0230022062c33086530476007c1078983127e25944e986ef01da265c05c8e009307194c3328731047605d47688ecf12ba3182494c10b06391db623383cf084e108c20886530cca1cc41f4876d158e260c33086530dd244da3b6c9a114ca24a450389af02ea180c1a8876c958f089c4894983844e24ca4b4c0092302108c2138ac708b60f3c008802307d249ec4d186530cca1cc400491810822198411d8909165225a4499895d02ea1bbc767496984764012484c9091306160c4b4860306a21c743b64b298cc2194c008801f16520dac77482c1126625743778b2b81da37ba4aec20f044e29944e9871d12b91e8626487a09653194c33287311e4e2c260ba892c960f3f2c82582c11c352b1e601865b0ca62ca2558ceef1e3e0da476749338e3a24ca54dc23f048210946388c6b081d2a564d1871d141529964d0871d140d28b622184292301283e5078233044e245a507c929044a26f21fac8bd11821fcc3d68b4307ea115a502c43101d127e61178223122d08a608e8211045225024fbc6610ca6450c21886e718e1262e197897c845308a448148c59a521c0c07740f381e623e2109c213118a3c042658ef4918b13042628ef6842735446a784bd1aa505ce008801f01ca05cc5af42118422084c10e88c48423245c10888da81eb077c21a918081e703cc07a898a93e3259438e89828b0725940ba89088a43160c29049e5934e1c7c4fc41358e362672091c10f1f8d047e08f8123190a351409a8de883a332e452241c5838a35ac7ae81d11d6d07160e28d5303963baa0e2c1c50386367a35ec53b1501039e00a800b01cd0d9e221862b12de32cc1b381e108520c0c3cb8c9908c61af401b49d78eba17ec3df49d38c5624024e8c44d17610dee4d88bab06f608cc5cd49cd889a25c22bcc47d0bf215e24d8c9b114c60dec1178b9a93630dec5cd89b122362cc431493d9175a0f8c4e68ba70bca16f42e183ed17522e7c10c8afb0fc211447e3921d12de2d6c0818ba5040606ec19488070946003c76589df152a411a4e6c3e3082a08640eb8afb11821f843d68b5b12e70ca491745f7a00646a490845f18cfe46ba19fc441067e451a1bdc37b15f6086c9e18baa832b06543c5437b92e6298c9de8ba1174a26c430d8bab0bee2e9c22184270be221dc41f9149139a2eb48cd8793015a0dec9db49cd9362400c1fb8b7716620efc06b89670bb207c48a59215131b040c00949739362186c1188baa8c37109c3058265137e07d22fbc443084e26c431887448be3110c21389b10be22e9c3a2861b0bee2e944c689cd0c691d168a5896f058d17c62f8898d174117c63a285f112e618d24e6c53b17411d1630f8ba48e831d143a08666938b238c0079228937f32cc4a283668bef17cc5d085f7155e26369de823114c526063148795088a1e2a4b9c53b174925c63158bb100264852248c6290c121e2c0ca878c85cf00bc02d849126f10b5e16b82e7081d09fe3528b2b249a09fa1cec39d0732404a4adcf5507363cf24aac4c30a96494c96e4945813e011c0094931a29624961fd81f6923b01ac0a38a528d971824315843503ea09949f98bb1242a027c00941958d5e1dec3658194923701dc8e9490d88a245ba483c48f01be146a480c6070c7523f6625874a873f1b3405184f08027004c1cf48f58026255241dc013107523b60098c7291ab004c648489d802622723a3c0130e8d233e0098c46908b004c422487d80262a6a342c0130d090c4e009831290f7004c43e41878026061a087c013021d1d8600987608cef004c33b42c780260b1a412c01327e1201e00991c08ffb004c9744485802612123ecc01326a91e26009927e8f03004c43d419580260652333c0130ccd)) (q (ReplayFast.packedGroup 6 0xcb6008887c8627004434242c780220c4a120c01110f5061e0088186821f0044087423f802219da11ec011113d08ee00882c6845b00444bb4221802220920b9c011100d04d600887fc81ff004424240f580221f62079c0110f0100ce0088666804f0044013402380ca4c7a00cc5d924290046110823f047600cc196801111f208d449485190031007e2fa861f0a7e346200cc01f0066006447c8633065a088411f823b046a198432980f3004610b40bd86ef210608b44b540238442194c332873100464212079c633065a1e62011c23302e6271a00cc019002200cc011832d044208fc11d823512521462016c57f0b91008e019832d005a0ae42c14019940200cc008832d0442242497a842d00320f444b483b913b90066329801f0cca00cc008862b04422424216873125ea3f1c0ef865b047a0064011823b122612ec2e089f70b86159c901892d026a4cbc279905b1f7a404424091bb10561bc4833401f80221db40194011806603cc3298661044208fc019823b048208d4374836f023a196c11e83d1003e036423c8fb9201e41bc00886c5262226f414e84bb20ae418c6cb8585007a1adc3d880ff20f900461108653047a004411d82a320f2025424d82750992415a00fc033048203d430582210c52194c330823f047608d437481df0022008c00f92031172162c4d3857e81eb00cc19680f486df00cc19680f5044208fc11d8241046a0cb432d8653047a004400c801f0c1618a428c844f063e233c18e83d107da108415186c50c7617041b744218c52182c0088023028e22e431d85bd06df1dfc4ad4241865a4ab446d8219119503d64a9894081e7088407980f482e71c744c9403392ba0dbc01982210482116c46d8173141d0dbe4ae836f084225e21b7c36f118a1086110845b084a23ca1b7c22106de25744e38917084200640118a0f138226a41ed92f512d206ec39c85bd0f7626da4eec22107da0f424e0c22125ea283c4b483b907a126ce30285c892f327e446d495782963f1a116c2330459254e119895712a525ae4b589c70db626ca116ca07045a25e24abc219128108b636d89dc845310b40bd422191f20d2c11489c1140a2804116822101ea11444ab4a05940a08a650586610cb623e41a087030ca60d1c37489c101de08a43cc4a0b938208644ab4a0582e623e2114c63103c223e433080110046007c4ae8fc70c16052490188b90b1615fc65884f082e71e440b98229118905ce21a817293ef004401185c3032126f632d865309ae1b124a0c941043626f24f8c42b189524b63058011003e07d4502920291f323e4496822f138124b647c832d044624b24f2cca30bd9268622789a087e722ec460880b0f5a4eca1efc3df082e0d8c91983f31e410cb621381df065927861ef892a93ab113460b49cb84a627524d8c259113926be1528043054126ae2cb85c6933b0d649e7411180e62674088454f8a4e153a0c6c8b90319268e325849a933b04541008c78932f0c6c50d48d78e4e0b0c46b498fa256163448a48ab8bea1c744558828924b081c10285d9124926362c58514930f003c00581ba92fb0d1c89c481f884a207a4bac1e30ffa3252473c8e71c192436318890c920f185448341eb8c0207aa476c4c9130d1b2e07a86ca867b10fc19e4761880a1d8236fc37b155d0e7e287839e8cdb1b7c33642cb88320b2a43dc0dd10f51eae4b787aa91c31b5c470440b885a23b21abc40b06ad256e11e8c38920718c462e44918c5a0c662148445032b1e4c0ca821484234bcc4c68fc6836b1e44248402d864e25f4120831912fa0c9c4fb8903005a08440da898e842324241084903884a0c9c4fb899c863325f411f823b064e240c18c823513390906219899704810c66481831913810846108895d1281090611f824101e6305a1b7c44306dd240e212832711e731c436c8009065b08fc1208d0486330cb447c423588620c62016c6610ca608fc11d82ed005a31c2116ca01045a24b2079c8f307f608d407986610ca611442258791147e42040bd86eb07a226ac1f648f387f605cc11a8902918b231411288f29207257422888c491e7086448148c5947a245a11ac79304690f4632d86531806256c62b436f9536116a11ac42901e611141a584648453198432d88c482e703cc330865318fd03ce47c803382e603d401980f3023a1144479421f87a20d441b7417381e600cc61d811d046a4f82019c9af134610a4079811d006611048c0817312e906d6220833b153500ce2228793006505ce115821f120500ce21491810bbe04744d18c1302e64f34232846313961b6414b803281e708a407a844f045210d44848023003208a407a844b036a1e4408e8c131362255c0cd80f31cc1273e1c183ec935f111407a49a78a3a13c24d0c6290f1924de22383cc84532684330865b0c5208a410a8937135d08a64d38228935f08fc11d842905da116a4d3c9f91347078451649a1823a1e440b948f391e62504465823512a523ce4798221043e236a479c9bd043a23ca4cec95d13811ae629386b8932f31ac638498b8c5648524c1c5fb0e361da24b4c6610cb61f8467249658db2309a4aec2251259256e04a86c4927f0d44604490983c22422499c30906024032494c23d047e113449449158f220b72489c65b0ca608f400880190476025c36282a2921311448c0476d88a2) (q (ReplayFast.packedGroup 6 0x88215ed1a50b0a4e4a0d7c845057a24bc0d78a0d08da24bc30b849108dd14263178cfb0886466c89584b38b0a4852237c233125e086c284446d857a27f20d7c1af13f911ae30f8d06835f211410d884511aa25640d785f508d611bc97a8fc708da02b404f822101be0374472883b11a511b625981af08da3b2c47744b38c5a11444b78fc725ea06bc2c2846d11de156c295817288db3f1c07881af0e8a1db446e8857234a46c447587bf10b106be97a81b1035e06a47e38131020619dc46285f508da32dc0f8842d096608cc4dc44b38e8a12cc4ca446d8ec611ac236816f009e060c39988db0e3616d486448db935a267c1f0933c91ab08c442247d98fb24bd2466c873234921ee1fb8329185d21e62b181a902fe4db242cc46d08de187c29947d98b6e4c523a0c9250cef041c08180268c1f113408782048bc711c42248611040a452c0d385e3026219dc4624471820e4f921f8c3f110310af615e819d0fb2256215ec87b108a24bc10d846d08e218742d091a710f2217c8a4883f046208cc3a082bd0a130d9c4a142bd857a4ef446388cc857b183c8cd80ad225610d430b846d08e218742d0885f107e165c15e846b08de17cc28486d91a691d06235846f0e82253c4af8943119a18442fa93bd1832468c4a3893b015a1b6c284474190b226e44e488dd0bca17d460c899512da106c1fb876b136a1b640bd80d90e820fec44c914a90b3187442c8635119e23bc9de89d90a7627a242cc5f30bea2162467c631113d232e3a08fc68c1f0d9c4a343198c1e0c62463c631032923160b98eca8e83041c3a0489f884e110c2404881888600649c9487b8ad2165c15e85c6908b0af450147d9832e4bd21b3d2f5233644ac2c28fc6857b0af44e183670ae718149ba436786ce17243ec889f0b7a15cc440894e8ae721ec2b98881108a257a2b9c5730c4e182431d489f996622362db89809103083c43d487d8c0e4dd243dc92f27861f6242cc9e7277a23fa3b6c46b08e21db23ecc2bd138515ce3ec82bd8ae60af44f148418d021e0651486c48ddf3f1c41c89028ae7089449793d90ae608644ac92f51f8e01cc3778741820605cc4ef46cba7ce14da312d2c123a6192c005849a896711ac23890030e42490a15ec625096618a415e84f306ce11ac236821907c6256422885e5242a25bc5d886cb134a15d450686ed0e3a25fc2ff87690db61ce435092bd2206162486244b3857a0d9c2e442bd8b7a114c1b3846b0ae618943c884b307c6182421a891503ea0af44e790908ddf08bc47d4625844a24ba2f7c60b08621f3406581f501ba114428c41b5889e06d22b9c573141915d630584310f9a16140fa436786ce4f6450643678b860d9c2b9c74513e9107e18d83cc86cf15cc1b385750c061d742f7841f0b8632cc0cb81d908e211b44f489810b821ce44f985a50c421bba2b9c5750e360d9c2fe846b08e218942b94575883e15d41b3462590b622ec69345ef86ce076431285ef12be170c2e0894f12a21d04310894c8bdf03cc20f4367883e18942f7836701e6257a1b3c47906ce24d22f7c625083e17bc235846f0f022334482860b2236468c9de893b015a251c2ff883b87ee1b6c45e88410a111e0620f85ef08d611c423c88c7107617ec38d857310b622ec644878104d6242a20fc5ef08d611c446e85c31372216448c911b12da4f644e485fb083e1c6c9218d2a90b321649ec89c890b3170c42289b88bdf270c312846b08e211b407989810e72088c9ba85c30bde182c49185c1120a249c65981970b4a212449a871b10ae15ca2bac9810e7203cc312846b08e211b44af8cb326ea170c0cb85ef13f617044ff85a502ee217c42c8574908b180c23584711a4e1c6c92146ef8dde217a41dc4790b86248a412c62b0c1618ea403c84910ad0d9e2e083668ffb10d40da47d98f2a270a3dfc9ef13c614f447d47818f2a24623a2c46b08e21c6c2fd924303ad1d062fd87448c4b11ac238862510b208643a0878101e61efc48c85fd02ee15d23dfc0f3043211ac23881e7122a1c5c2b985f9042e26d446e93db12311e063a085c3043203cc4dc47418b82170c31288590e82188c10c87810bde1efc9ba89b88f7f17bc0ed847108de275c9ba89c88f03188c10c885903b611ac23886ef0eba27ec4e48575041e05bc3f189348e8311ac23889f30e8227fc3b6c71b0bf615ca3a0c7810ed918962e185c110be18942e7874113e61e062fc85fd13b6249c3c093bd042e23c2312c5c30b821efc312862313d51efe42f81db0e8227cc3a289ff01e61e0610c89ba8edb11ac238857502de05dc89589268e8b11ac238846f0eba1c6c44085d68e8311c4236819d0b411cc6211926e8de30e8c17346ef88de11c43df46858c121df233bc13118aa02aa333cc6911cd199619c82448c2718ac196921480eb0c6c04f807488ef077c23b85ec832b1114214861303291986350844b1582048232dc02703160644065888c8ca710c40fb461ba1024f6c36e93b6802300444ba41958022065218cc011063112460088490842300441084585802225122c1c0110e8114fe00889cc8a3300444b841b5802206d2242c011137d048e0088122890300443a244798022186a239c01108e504c6008813086b700441ad40138022004a22dc01111e91086008883a8817004420543d1802223521b7c0111089) (ReplayFast.packedGroup 6 0x35c3ab434f82aa055c01f80ec842b08541a7823114f90d3e43c834f0c5a17dc9f58715113e079c10a897717422e2c2368be68bef0854248c21b161d0dd63b88828869f08541138ac885eb089c10d8a90842b21e417a8215126608c454582f5009a08c4522846b150108564ba863306ea33ec07884450c5a48540cb93eb03c201341138231142e284421d83db092210a43c993d1042a1e2c19386f30df61ce495d840f0ff60d3c4084491809a0fc65088a2508d6287a17ac87909224fac67d88db0c5a11144b788b1242a06a433b8617084e1c5409883f1196e05bc44f85f706f62d4c5fc8bf3172a0f6c38f82f508320d443f888768bef21e424893eb19f6236c316844512de22c490a81a90cee185c213871502620fc444f896b0c3e14ec2358b4b0bee2cb21f8c34907e1236e1a593d08c2f21e42488617044e2b64566846b1545185e67d84450c5a48540d4867727d625bc45884250692257c1f8c08f04a20fc2248c879044e086c46d84910c2e2a5a46dc21b163e21e410d897912fe236c4cac4451261236e2f988da932718441a8871d18664e4a46dcafb15de0f6c23683510e3a2c5c46d910492ff0d2c3bd49798436089c54b4505846214124bbcbed0a122b222b5c633252a15aa4bac2270462284a4b9c53b1599251e04782a29267185c24840b5816e02d23b2cb1f07ee2b8234acb1715c24f4c38d80d715de1d9465b86d90d2907e60fc89331cfe0bfc73c437786ee13c2498c34b228d0dde36a840e83f341c481a82fd1d4506be1bb81f880cb01940d744b99262047425c49158a76251a2a1c5b5122913d62a184f48e6310fc39846138892184a332c2ad0cc920b61f587328eaf20b4156844106763254212875687eb10541fa47a18cde1e8223ac62708e906be35181ae84830ba41204971899e2ae235bc4c50d6d25b625e8ccc830f077c0c3496b86f62fcc5c6846d17dd25a610d8b028f7b2eec29d8bc0860b0c143de4965a29225924afc0d3018e19b24aec17716f12566110921490f710544b94879846625623a0c41710f51c5631788790e2a034406286770442081a38ac62f10f2060c3a082210cee1c524acc63312b21e6410d82271606256e1b38aba92b3086c3ec8b02830710b40c181f092a7086c57f493196ba0cac59c41f983f2299a38ad14b080a1c5449844b989720cbc59342498012092464a495190ee452452c88291515206e40d87028de31a8c378494f9ba23e340e18f14929b024c247c48f09c9251e30f9042928b1a9425649438e9a449240dc2b110352506316877f0b75092636c8248927f1c7c58c493b8cfa2eba491c73d1245228631688a09247248c38141ab8356267249bc4430c5e078490a8421014e16c2191c64b18a10bce22082ad084a340417983230dcd24d60f191d48b37166c17842f385e61a2417645af8bb616ba497d2c7243d160e3bf85828cdb088497a45838cda160a496c749079124a62028700922b16cc48a4927855a2752492c04515851e6e0f1879a92470ac41794919855a4cc248bc43103e92456350883926b9244e3688903814e13c23e7c3e307b61f3a41fc5910f1906ce0d981ab004d1f3e1f08b748f7f2f1c5be871b16f1194e3b586528aef0ab419c82ec8343146c0d0851e8a931c6c2bb45438a8615245f247899b8e23b469190c08197032c3c447738ee617b23c4c0dd04411c562ee80aa877b0ab419c83bc8ac3158438a4719803a158c38c43bd88620ef23b5c0cb12051a3e317844d229648540d4810e86ef150c2a48bb4809b0ddc026856b843628ca282c21b145d13d635e8a7c86ef0134319929485eb187c29d921083f314ec534404d83c218bc9f5890b0862450c0fc844d055a452c90a810d0f7e088406e896703e2013417a840f075e1a3a0fcc90b06ee07e21f8c2a305da0bc433e84f486ef18bc2219215035233ec1f88377068a34c21f8c44312de10c408a8873001a196c65b43778c5e110c90a81a912de07844b3878910e60dcc65b41f98462242c119914308624fac31781e114ba299c2f981f908a20d9c97a896f090229c4535875d08da2944439811114d207c41bb861f0a7613a494786350db221d443b883f229214143e7876b0ad60fc20fcd3eb14ba18bc8a5820703f21014535891304424fcc4b38a7108da2942489c0cb01561774329446d87a624fa0fcc1f908d9242e1188909844e288a482c01700160642139c273126d14c601e85309207037401348ff86d61d6a47dc447278123e63278faa91eb0fec43948f3891e1472324c649269121a632b865d19c919264498868835f06bc3244869835e21a23cfc1af0f3d23c6478822f150d23c64788a8704462b4a478c8d527862f22477c67d0f0123ae9d78835240521fe2168844859745243ae8c2710fe174c16548e7930e1d1a472c89f0b8d15be1f5856e91bb0f8445547258e4a23f246ac8d517f5236e0b7928a91ab08c454348d38e361dc469348598e3a2782422c60b04ca07d4023883b8892184c04f8bb08f7f44ac2c2919a8ef710fc1f48d308edb1ad43b6468b8d16125a0d7c1af044e21123b6d1bb24021d1603b935c8beb19dc8a5452b88961d0c3c7423d8f1a26641fd823d0bda1b343bd44b38146009a237c4430c5e12cc67d421fa2da087a066c0cd01be009a108c451042111b6317855b0c22077c10389312722)))) (q (q (ReplayFast.packedGroup 6 0x208c40b9149057d11661a584588c331cf4325919088b32f345c984590c3a2ffa22cc8111a52204422c832707ba18645b784391242232c5fb42cb8596208a389c3fd2431116630e845906960d1c3de8aeb10851bee6d181cd1ddd11661a3886d25ea116430e8c431105116697a845103c2117422c8fc7262a03bc37d871290db0d2c408486580e647ac093481190222f32421c799185242e240dc00d17012066048808b004d204610c8b1c8f7b0d1c37642e182c60b82358c0d30d6105260a48fc68f1b261c39b478b8016062a3bec74d1f7d1b863cd835a8cc30d6c330461d8c3a236c5e646bd8d7a074c0e48d708d7b36940e38f6087df0fbc8ba452ba4b214aa330c51d0a3e125427780268c3f187c122461d84322c741b38619844a2b5a2f9c73d0f1d0c1618290068bc718243cb863a8a9315642a4459b92261a8229dc78d0f16496435785910a761d2a11ec5ab047914ee2d593f88a0b18bc4ac44918bfe4cf2219c42d0b0205fc09881f6848b0d0412243b388661b8433f877c856f31ec2f642afa3a20e4c62240a5804a25dc29d404d804a0abc319802905ea235430e8025014a0084118804d0a0a4bd42f28a6114fe29ec0cb82b685eb00940528021005208cc11382f51566166c5de8bb9172e179413b873b07b62edc6158b3285eb086c01280a5004200a4222853b0bca2fa430e82f50c6209dc97a80e312de1b5c4c3889d06de198217ac49115ee2c4458682b78e760f6c8b28865275908561d982b6804b00840128215046608c45334215842a0bd431885f285eb00940108504842b008402680258bc600941b38631004208541198227156500962f182f5004a00842cd45e3814a00a42f1853b25ea1b5c30c46958e7622aa330c45103c2109c65b840f0c6b0adc7d489748c333f1c3188451014a00a44b586110c2f1eac489897509e1178e052802105ea08cc10d8af715d22c446248aff07a611b44c98b0c8923067c0ce8af685eb008417a40a5804214ec248823304623f1c30b842d06a618f40c180a514ce20441f285e28c2f124429d8367046208cc3188021005218cc30b88d514aa299c53f8545113e29ea0c1d2f508e23f1c0d38131030619da1dec1df12320d641de4617892214ec11d896a8be7227c4b545e3968e060a2cdc23312a5124601084908a77089c0108ac889eb011c64644b9868a2f4a11dc4710bc6040c11d88c502e60ff40688131065a44ca243c721183d12061eb815288d712e4a19431987ce261213bc43101ae25fa010c233004108d6318845110d9085618c896a835f0f947664021846206bc11384810042256c01481af0902008411a861d1f8e03c42f986330f7a18d443a88772362452410a89150de609da11acb37179611ac5df40218c6200a431988e5046a18740148021044e25cc551884315b108d601480210c62089c31988e5046a2b52240c1af12d200a4319897909021e4c30c44818052120410d8ae10a76187410d8843163d120610d8b1a878320642748bc087671bec4ba42af8f2648844b54037993e2fe2012c427088a077c3c993b72256466c7e883c10c361cf40508025081e0ecc9e240218c6211444b792f51f8e0784214802107821bec01b41af84360abc24082f30bca121c5158a6b06ce29c401481af11e1121e17989670856086c06b81f104222c0a240c2af043600a41798431090e23c45288a2b08a218c41b3848114e215145354487805213d2179c22715750abe0148633055e0bcc57e82f3132a2422179c425088a086c24381df05e615ac3188fc725ea25bc0dd816912320442179d0e704fe30641794487844e288c11385f306924f44569861d090e25cc31a448790ee452427b93d315510abe10d848725220d2448481df12ce27c451982af1021121e10d85f30052248c8738487150e187435e89510c69121e8738425088a00a41a4861701ae21e460c8cb7090e4bd410883b9198a198440d864b0b35121e60c85f316361a5445d885b15de121c58b4695983221e41a482b9163e17cc34a4923844e288c212844506924f4422f89790c6234a47e392f512de040c0d3832d077204d433089230c96166c021815892ff4bd47e3898701fe07c24bbc0290c662bf24bacae30d4113de1138ad8835f06bc27b496b805239da499c67726b9237e09a801106b22462458c3e114a121e61a48d30818f034c0638811865a4bd227ac6331832171a243c71f183d0fc61a983e7049e0e245268486877b0ef4087866484ff110c06b83bf196e17644b791e9242908d6565846b154102c69f980b0842b2f0c1fb8b3481634a7c8954029805208c453e8215043600a40588b0e809b089c1188a1c805300a440884f48053204411a82150c663f1c01483671442008418a93d0805308d410a868f00523f1c226862f242a08c44088633009a165c37681d1223a1e641f8889f0b9a16dc2da84bb23fe43c418d903304fe024c6e443f18462089c1f84811846a18bc07182148ff71b3437547f1812a05623bdc3eb11bd08d611a856a8eaf08c4519462d95c21b6c58f4235846608d229dc53b162908d610d82351605187e0c281810bef0414084802685e70dec5778b1f08da2c5a11ac979126608544bc821b046a2c54570846b163d08d6840842703be0d0c15680d70bee246411a82f3196e059412881090cb5185e1a1877a8bef) (q (ReplayFast.packedGroup 6 0xef49408253139619f413640a58cca027c6068913067209a4128842508560b9432182a3014a0424069813505d61b0c08586ff062608fc1ae87330b862a3a175c3fd05d606cc20f42eb88020b9c3cc877f0f061c4c0b58cde85cf172c102c629136618ea052c2b90cca3034128842508560bac172833904d2190c151829f014a0f3c35d822515b22aa438e8ac90bfe1dc445140a59576029494280470096190c200891304d221b41ca86290dfe0c4c11f82050c0a1572102c2050f7e1ccc4308edb1e3e356c7688f250ce61a8c173486da50a011c02586430d8620e45bd817504262eca321c09f028e3002239cbcf0432089454c4251867230343328269055a094408488de84a3027c0738c0b250a300423982510c8619f41514869855a30548bf4811868e2042430c18f0f7e1ccc77e448f820601ec0f0852b034e0cb42b388190e7a123c2f686cd0dc5205e2ba92f48f6b19f432146db889e2e72162c327160e0b0c1628df88cc300c433789708b03182c2c04633803e2b5a30cc07714bd174e56786490dbd15ae2648274843b1efc52d821d09ef13dc576871b15e113de38e893e883f113c4508749083d03a605180e888af2d845aa8b5910262d9210fc413043d0b4600f82d0888b0bd452442bf886e0afa20dc01f16a10cbe00f8bfe857f106c22b892b0ba60afa05bc32f0db602dc1fa83f6814b1e640524307803e2c7217ad20b0a910af600f8b9284b34cdc90a83fb0ebd08ce305862b240623d40fa42318bda1c444348566844f007c5d5421b803e2a220c3c01f16dd029600f82d114d9009600f8bcc804301e467c401f814a061c1138451004200943da8d29003e3f1c08789671431029601080a5060e08cc010801f04362b9a052c2330042007c1188a50804300840528661003e0d9c430423582ce0642052c0a5003e18cc46e87391106089e10d8233003e2c0a052c231044e08cc0528361003e18cc40b8abd14e24bd41f088cb0e661efc3cc9315188642f2026c219163d0086436801f8042029400f93bd1a5225e2010c56b009a089c1188a231f8e185415e92f4803f007c44f88c70149007e0268021088a4ef411a889f088a3f1c97a822709ee0bd402693bd15a62b3446e82590352007c39c8ac50d42186439e42f5888a227c02693bd05e9227e0268445277a25e227bc445009a4ef427b4445846215ac318804d088a089c4668a2290f301b40db487588863f72436c22710e90816436895c8407474c1018077040921de325938e90db05d40bc8ab685eb009411380a510ee2b64566823315763f1c08192f505ea007c36f8ac5034e21b243bc227014a231c43ac233157521b640c8028908724342b34817843608cc5824661a7b602922bcc71b0af118363068660877b10c41de45498bf61522409c5fb229d0f7e38e83de8bfb17f44c844878bf6121a404c42710851c660f0892680430d8401043f3926e33ea061c1e30e31030620983f28007030c00180c08ccf199c0d243758e3a0dd23d2c1570b0a05623cec71f17f11dee36d8bce843f087c21b88ae8d63443c86785031c690d261a48ae48d2b1ad49c743d5a1460b0c824436f8e822d2a17ac3d50d290bce4048aa4830f0bd417980a514320d8401088610c62061a179c0a506c2008417a86331a520bca183cd2900490bd61b0802105ea34a41b0802105ea108c3188fc725ea0c1c086890b10da061c1b786b103e24a4447042f58ad61dec4bc93bd05e91dee1b084450f2625240108fd10f491d9636c800902e102d63b28b0e816702d40598ade856715ec0b840ab8566041427780c901551db60cf819d15f51d5e2ed914c8e572fbc0bb8acc8dcb095446846e38d821b0c01946b18c6211340f0914b060e4bd4086830f0c7a239a357c63114691646211877a80f701ec0c44021804a00822c1c36f03e100860108227043602943ab93bd152d0086119821b0c662184179802115fd12e60aa88bf02b10e4606d82f086932c0c1948ae085e708a4547422b884a12e2014c63108a225bc1ad8812804b00a4115802484b3036c1a48fc7020611444088504845700a41158259277a08d216fca37053d08ae0148a5905be00a411542df8c6211440148025119a0966014823316f508d61138aa8845708ac554421593da32ba0cac2a1135e1e720c4c76d14be1a82014c451046608d44988215005210ac31985910f32029416f872b0b8d00a62158fc7020618c422880290fb2257c3578505032a0d2412c86b105da1b8c20485830d4249641798189019e0e42179c72f072201040ac421588a224c437282f306ce3f1c08184510c6225bc10a46e58dca1c9622889308dcb1c5417946af8c6600a43728816846b1abc48584230c6211440f08fc710da4bd44b7823518221cc40dd46af8c6211440f08a191f8e4bd44b78235085a0b1c6088c4b005206ea2c8c45103c203bc98a85910d5e0ac4392486d8052210e30a939308de07da324c3d90c91205e3cc87d8842b060c1b7863108a225bc97a8987113a3f1c21685e5186e08543464811811e0562372c0db0dca335a404c32915451ef61948b528e7b041c33b835b11e5192639d89828b4700fc95b45238d92192210ac1e107560854207441986a210ec60d852286db1c743aa88a7115221248a485a283ff10f40ff42bf86a2106441182bf10120db215fc75d1042) (ReplayFast.packedGroup 6 0x2b642fd871b03ae151449588bb016e0bcc42d842b07e109fe224898b034e15a42cb862b0fc214ac2b38bb10cee11c40f0860b22360d9c0c18131059a17b405b873324061bb4489871f009e010435083b90a8a09fc70e908f0a062fb2119c5970dbe192431587e10ad207842288fc725ea25bc0d68103130e2b645b985190c16446c21987bd240602dc399814902f21c7c773421b8c3a0cba06fc21b01be2a2c2068a330c5608cc2f18a6e8467103451980df151608941b38a22821b1cec85f88ad2179037e2008a6f081a28cc7e392f501be298c08683ef14fa17fc0cb840114de103451981e1043611b44148a83116a181440691c910de2a1c39c855b0b3633a2086c40114de037c53183d9081a28cc97a8197021a02dc38e8233150e1cec1b685cf0ed108ce10d80df14c6043405b846d065504362068a3308024bd47e38073058e48f206fc40114de037c38e83ee81bf103451992f527d62a1c2008a6f07c6069c7e3807308a2086c31581e10842288c305887f0aea02dc52285451506037c527846b08721d041b18a7d0db203343f585210465037e2068a331f8e4bd410d8575148a01cc189810d1502231405680df14fa13a438485390b8629da210c401044a29ba200c21b0f2a100405b871d07c210345198019144605d43018421226a298a210c401016e1c742068a330032288c0ba8443043632cc4c083b908c6109452281eb10fa29f2206c21b043229bc9e1820f14450fbe1f780b68803086c3ca88e887df086c1128219144628cc19dc42d04ca16047e3858525e90cae2de8a82861b1c2c18642ef826a20420f9c1e10c561f8422893eb035a3f1c081850525ea06a4377896f0c161c5409887cf07da07cc0b7804f0082115c4bd8a290d8a193433e89a708e90b362248bb10c5648549f587e1091e17220d6c6090f2214ea0ccc7bb07de229a09fcc9f169904ce0b78812824710743e882cc821f078418788f7021d04463c982d08217192c54e40dd8c5a2c3a065caa319422b22046c005011a103420080090db20bbc0cc40198032110c3179215035225bc67d847901961c5433b8131003e03740ac40cb819611e410d40cb8886006431792150222109c08580cb03e204740d4896f19f627b446c865a8223110c00c862f242a042c065868f0676037428b410b884e0064404811d19f6110c31792150a124fac23c81df02160be445186ed02661dc44398111108a07c4091813f052e0a6c46441338656106a085c133003211e4404850919f6042c21080dd11461bb43b8817f9e1e07346e44133803211e4404850919f6042c21080dd08de228c37681238ee200840998e3682170434386886110d2141c37f40dd808200fc65b40219a7e04ec6e440198886042c0d6801925ea1b5c4a54019835a110c2138123055a006406e88a90c1e1dac0878020824706b42218427024600660fb80190bb225ba091c615008e171c0bf81228b8f171c30ac1ad02164e4c440861511c1171e02388cf253e4bd20d6d2f5035a3f1a22dc6fb03a6073c6ab41ad835a116c23c85c684ff376c0e990b4821711e4085823b0b8d042e7e388af04fe042c06880c50cee18d445448af8886109c0f881f70bb228d490a8103130e004a00cc1f103ee47a400c48a98886109c0ef91bf0886109c2ec893527251dc63b8853d0cc9215e1f18024908b228c376906e8e8f10ac20787471362034c2704763a226390427e90e089c30ff448f445981b614740af8390877b13840229318865b132c45442bd8bf2215c8b385fd057906d63e981ff036a2d7215ecabb02de160205bc2bd077a2bbc31580b7172a0cb42f18b7a865b0ef457780b7172a0d9c1128aa8816f0cb45c882bd077a2bbc3158459155211e45bd841707c61d8c5c785fb0c921c6c6958b7711761124422885b25ea25bc2189167034e2cb40b792030262033405b4763857a170c3b140b7971602dc52c4763971a0cb45c88b8709460ef457782bd08b22aa437792f508a211e45bd83e30c561d8c3c78c43212608bc29c8a5911962e2a3b1c32d17222e1c25183bd15de0af422c8aa90dde1d8c23c8b7b0efe22bc1f6823b045e2962457c2bd077a2bbc22c8aa908f22dec1f1832d17224274117873b14b208ec5bb4763857a0ef45778459104a2aa222cc1e70ec60af41128b7b08b22e3c399818f0e3605dc3ca8f2688b315cc15e432d857a0cb42b484590ec622bc554818f02ee1ccc38d8f26915f0ef457793eb0ad211643b182bd08f21ccc3e783ed0e3642f222cc3bd15de0af43ca8b7b082e0f8c22c8b8f1a5623043d6822515523f1c40b8b2d045e21ec52c87e116ad11662de82bc877b0ef41078aa8803f007c22c461d803e1872455c01f12a91ae600f86b89153007c5bf48a3803e2baa296c01f0a59227e00f91b490db007c8d94869803e2c92430c01f16e1153600f854c8aab007c2aa4553803e154a3c1c01f17f5154600f85508a97007c2a54771803e2fc2386c01f16cd1bfe00f8b688ccb007c5f5455d803e2fda20fc01f17c10ef600f8b9304324f0c5bd432d8b7a2e3a189c10d06590bae12884e485cb3bdc78684bf1e01094e0868612814b0294606833910d210c4212866504a6042c136c70d044a083c5814253a50e48f20d5c18f03561722128c5c324490296052844708620ab40ef91f101ae0ce460686650626))) (q (ReplayFast.packedGroup 6 0x920f9c1f301824bd430e84530772220a18bc409062d0ff63ca80aa8687023c3f74105854e4cac14f40ab88820d0c23283fd0fc2141c2ab8469015604143038901273e0af42f081b90a3605b41ad41058a0e0d0c220855719a6207c8db8c990fc2158404a85c102ae05640dc85c3020a1ccc076800f00921bb42b2853b0b8a3c8a2b0c0ab08820d0c232850708d2155c1ff8cd308ce207c8db87e10ac204142b5815901da4b1c0248575050e475c18f936f04ea084c2b2c1c1039a15946b78d630586357a2bac1590ac2041407680490fc2251c8e382ef04e915ae1a1844108ce11941ff85070ac2155c1fe87e1011e17dc2b585bd037244ca2b5c44108ca0ff423385c9279e4d444c04565954605d41078ada8ac30c741428156815711041a184650a0e11a42ab83fd103e46dc05587e1012a17040ab815903720414025802701da05b42f08900815711041a184650a0e11a42ab83fd0fc215842b280ab0c0e2404013939f0bc2317a2b2c5610a0e126c24c864f0c9616f43a589808ac30d0c2adc08f009605622acc19d033e2be22abc441068646dc6698573031d14ee2e4854f103214ea2a7c4f7041e1c7438f8ad08a773af40e38d5a8a6f071c6ab45218afe063a284c71d0f39141e1f48343180e1fd423342c5858a2afa1aec56106ba06da257c4fd17aa4d0c2aa448f8d3e4cfa243c1cd038e3afa240cd5d038235d2237c73308de296c853446f8e6611bc85343b7a092073c7714183816e05d40c141d585460a9c1db81d488f324448ab446f845e1efa22bc29d0512405a21ad089212613046cf4421a03242ec17f904c859710e415482cb10f5105e70581e91dc110361f38cd8805302440144401868e46121fbd0ad214213fc70c43f59f2a375c0e18f1c87e3015c2938fad07df13142a743df818200921eec4f704321efa1ecc4d926150b862c582e0876718241d942ef85de1e2447685648783353c6a984c91aa90dbe0e481d31add0d8e84690a309fa386a128c25109390cae1078aac862709145fa42ef8f120bbc26584bd1b750bbe6d684c521850b761d08e6d00350af62ee8ff885634494897856b21d508f655d82bb15a506d611e81b5042e037c10c820f1a162aec0128bc90c164e7a11ec1b50432083c0eb823d157600945e485e50b022f140b787910432085c06f8025041e2aec88d8b39179e0fdc45d885b004a17042bc8bb2847b085c4ca80de83b72b3c38d8ad8836b085c06f8219041e075c0da81db0c6617944d541db8f2a188c0ed8abb004a179488d8bc5167215642fc823d0eba0fdc1e088b4847b00943c88bce836b067410b80df0432083c0eb82ef056208f410d8d0b179e2aec21a82dd0e2e2f040da82bc85df1794319857315750ac62ae8bc527862b3a11ec1d70bfe1d743118219041e076c11e8abb004a16040b78bc109d21c6c664423d842e342c06f41d783ae2eec33280f313022fb439c823d1966065c15880b726ea2f942db860517d22f9c3108487059f201c8b242b183ae2eec44f88e8847b19940eb8bbb27861f1a0ebc1d703e708bc06f41d7844a047422986651592446c5a280b507c62fa42e085bd17ce08f40eb88c10f5a21ec0f982b0847b199488d860b0c522fb44368b850c3608f43c342b184322c3a156c629080a0ab4158883f17390aee08e80b4848b0864119c233048a089454b427f844a2b3a122c11d044a043211dcd2b0e3622ec42d85fc846704740f380b5821a02d4060c219060d02d6086859708a602d436f81b90eda0f5c39d8219152e03042f280b707da3d94391898f163e4ad438e8f6281831cec1eb8b1713064f6458f40b5821a037c11983e32236182c22587fd016a05ec0fa826502de031410c8ae1163e2c3c3a083f715ca22ec42d8549162e12bc0b940b588961ff41f1842d016e08ec10c842d016e0ffc208844b0ffa446c2298ae1163e1c74060816f13be480c05a80dd015a22ec45e83f510161e9c3f9832706920aec3ad824504d20b3c35d814726b1030621680b708961ff458f871d07fe18a488d860b03be114c13f89df24061bb405a80dd018a030478f83270692203c2be93c1058f4fe4278427f885a02dc22587fd163e1c741ff911b08a607b413f80b50182187c1a4427f963e1c7488d8ae10c52182c0ef85970b8606842c6858b161613b46588b150db2042c54f84a307be4b047f482c11c6108ee10c8b170a8a2c7a119c219152d060e05b8179159d043606f810d27b204340c1859704662fe456c823b04fd08ce1f1810d0fc2060c7e392f502060b1c0d386130466182c88d823b059a2dac1b78be684674bd40cb862b08a225bc3f081e1154a2b3c56682330c0a188418985ed0aae0bbc2d04313959a18843f08aa525ea065c7e380f10c5611444b784e705de16842d385d10e721a8437989130a6e18344b2884685df219c3d6887b05de2a8a163c10d25ea065c7e380f108a2105c1f1862b0fc2060c2cb86df0e7609fc2e98aa5159a08cc30286210b4e1eac431886709ce1ea43d688150a6e48bc17f848084ff4bd44c382111f8e040c228862b0c16277c30b4233959a2b3c25185c3158904360c1859708a618cc2ae861d10ae1e642f2823b065e02dc36f83ed0e3a04320c1c4530306187442b8799065e4c5439c898283071f8411993d9058e060c05b83dd04fd0b1e552843907c6) (q (ReplayFast.packedGroup 6 0x155c7db8fa30d32021c951853883ab13546bb8561003e17042ba8fa303aa3ecc99c855c83ab0c6c6fb85751f4613546bb83a90ac2007c2e181a50aae3edc250869700ba0bbc28a8fb90cd614e4288888703aa3eea18dc5751f4613546bb83a9034a15842ab8fb7026e00ac2518fb109a23ecc34b805d112a021c7dd87b103ab0c6c7fa837903aa0ed4255899b1f7d15d626a855704ba0a8a26ac3a90ac2007c2e081a50aae3edc26f84d902023ec47d9806b0cde1a5c26a85391bee22244438147013e217408c82851f4615d472a43a98aae3edc2b0857d09be3ec433784d91f663ebc0d282a10ea21d4c7e08fbf1f7a0ea43bf8f2b0cbe3eea2becfaf03a635da2bacbd51bee019c0348f2b1f46161414285751d8515e626381a48ac3155c7db85791aee13147d985610af2071c6bb45798aae3edc0d284c709823ec47d992db04121df47de456199863caa2abc5611f66155c6bb84e3034a12bc7d893011d860a742bac1cf1f5d155e0d280810282155c06f456ba4a614c22b2c00b263115867e78d77259215760e38f2a8aaf35dc0ab8159039a071c76185851e55154e985891b02ad0bee17d8ae48603154c2ab830105fa3d122abce5705fe397a2aacb9b03362c0a2a9cf3d1ea60c2472c454d8c4233222a5c1770a910bd617a8d2a8a8f1974359412382ee048a2a0c629003d14ee77c81e91c4912ee26084bd21a9021e25d80868a7312ec35f453189761532295c4bb0aa9146e25d85528a1312ec9d1450789761eba255c4bb0955133625d927081c7133407144e58a8e038a267c54101c5132e29c80e28993132c07144c78992038a23fc47f01c5020e04180e2898b131c07144c3898a038a260c4c301c512fe26080e2897b12fc07144af897a038a243c4cf01c50c768e7831c8003130c0004481890e12021f8c4c507e111661a38458894f130c29842678d4a099a168c3eb05a1128e26484ae893310b42c143ef82560fba196c0310659094e12989d0892300645e7448f828e168a23ec061091d0e461a38390885f0d44217426780d2339c13344698c16480c02088b888cb005c3c5440382421cda1c4c0b7041a2ce20dfc8a507123b3420181be88c30b0c33a82fd0666200c400937b023219121bbc3770bd9021604280e288bb181c00f443785d21baa21ac3e3116110c60ef81e12311109e0478089004d107e0e781c91d71106e03688e323f606da0a7c39f09e2029c0a74419a7b21872209c0a702a907ce2e192db0b1a038c98581f2881f4fa48e8430f861e038a200c01d002e046a189c31317890f7e27f889a87af073477143c1816e060c0ba85bd04790ef627d81d684d7157c2ca421381c609ac7f9821286a3182400f431d8b1e4e3c18e415d8946038a000c54b1156213c000815c869b0ef424f80d902b10cbe77881cd1b4d0c3e21a93df1b361314843430786c6385427d8e1685df139417780e2860b11f407142058b4e17542d240e381c608145d942758af616ba102c41f04ea1e541024275883e09d4221862f111a32d2172c87d003d03ce079801e85a30d14127846084ef1e5400f4233a786007a0fdd3d9003d04362de801e81c7038c22981fb11e209d433181e7045e04320fdc0e304ea3f1c00f84530cc6205c8bd833b07c60d9c377859727d616f41f68733094e426c826834d06220be4697901881c709d47e3801f0c56038c1128ac506760d9c40b8b8717c62d8c0fd8b3f27d616f41948b9f18622f6a0fdc1fb04662f7a135c3c104d63bdc2678ef884d713342658f0c83e707cc1724227807625b20f9c1f31e0612f477c41f3898607ca10dceb11d6e3ae475a852d1c9507ce2648ef4821f043c187863d130d06661ed871b03321d520f8c62b0bc506be2de8498833f113c9a941878a2e117461e4133884606ba088c60b240607d4488806b2565035e28480b6802300443a340c1a5ea01cc7e340a99a521f9a014c0a9081d009611085ba803f009400f832f0436044200fc0d7003e089c0148307004a0f4c236855d08d2083c06f8633277a109c30881f503ae05bc2484029804a0304168802901be09ac20d40c181ae009400c863302ea007c11383d306a21e4c51c832e8053009400c863303b2007c11380d707a60b4498a80df0e72086c0608d290eba10640c34025804a061c23480df1a520f7a012c133003e089c01280d707a611a406f8225005104ce012801f044e035c20d83d310f620843fb8823004a007c11380d708360ca410c830708a218c4209843707a60d441b081330c7e4aea099c2f90fce1bcc07783ed0f3218741a68ccb0609035e00f8227016e11a406f821b01ae00941eb8225043218cc18382290e2a075c6948277030e1d0420d40d7816e11a406f84650e4a0c1a060c01f044e065c0cd819f060e21d43c140298c66086c00f822701ae306421881f10266157200fc01f08d2037a00fc1f30c3a030421f85070802146c18381e1003e0d4c211873125ea3f1c31881a70d6619dc295864d0daa2c8c407872e803f146c18393eb03e6030400f8633087e100420d821b016e1c740ba81eb25ea3f1c0eb81a70cee00a42e5451b803e083c319401f83e6030421f8d31132a007a060c025018200949f582450f0511a6111822f252a18cc00c802488cb083c0da93bd0c65044608880de860b331c182444187c202da0f9c1f307d2) (ReplayFast.packedGroup 6 0xd2c0a8822904d9054600f81c5016203642de84b10696277c48281d902de4f6c06b873300260c9c1a0811b02a2023c140929f125a3d8c102855483b3004c14b8341150902c60c081d703f6004c1a5834701620d040da8b0315ca2b843a08b1e8163007c2e081c50c16077c12e81d901620d2c1f6829911420bbc41c934b10e2054212ec297016107fe6aa84c11aa1076600f85c10b7a23ac0e2c013069609b2058c01f0b7a1704058881d0ca24e9462693af03ae0fdc0ec8d9f038a13140ff41d9890e34e427f8da2829b053415484c9098e36820a6d0891b3e038c85040b1803e16f42e0801306960d1c058825d029a07640eb40b18162075c0a6801306960d1c0ecc30704da466c37640b180260d2c0eb826d05762c0c5e281b5060a07640588d9b038e3d6215dc0130996086458a42a99b36121c845425d9b3e42240e384bf1eba07fe2da909283030f8405b83e300660d2c5e483db07c60d2c5cd844b0301061625f84c921e506061a9834107c60f3c3a488a1078a0f1c12e8181030906863058432830b0d2c1a38b388303065c1f1834b0de6004c1938b0316ba10f4154830b0ffe1f540ff40338066165c1a5823d041e107401982250696165c11e4033803e4f6421c83e1057608640ce8623082a007c30581df0b2e0d2c1a38bcf0e3a15141b68bc50e7618a41bd85c30896111406c89df03420e940c081850b162f0410f84ef004e00cc0ae806d1ef911161a58bcf0e3a176491988b50fa60d045ae81ff83fe2f0221cc415016d0aee0f382bb083b0d2c0098b02882b007c9ec8013003e179420a8b170b0205bc122801306960d1c56e8445179d105620a801f0b0205bc2f2834b043207ec5e7841d0e3615242fd8960883b0d2c5e24415803e08a40098347082a4f6406e4415803e08a410c93d90bb10f06900858f078900ce28e91ad021623e427692c10b2a00ca186c4bf1eed0b7616e84af098636da16ecdc509924332091c12321ea373425f90d4859b443c145c4c91ba508ee26380e31b91087e7368fc90f1d076639983470dda0d2c2ec87bf03b108161bd80d7043e02da101c2dd003d07ae3c8801e805300a42f641d9a1ca376c2649118837f19d433d90d082970694649803d1b55048e09190c9098636ca091c4c909a9004e1868225003e004c2de93d906960d1c0914013861a007c1a583470026170c9ec82250247048c59c414987ce0e3a05cc4e90eba18040ec81770e3607ac2a68b368027080c186834b068e075c0a4801308e2474c1128b3917922f0405c815d099638aa009d2f5040605240eb830d03ce007c1a583470296004c3c68441078208946f680b91671052e36b89870292080c00f862b05320a5c0a8891b04020bbc2e4849b0c0a124c3d540138dae261c0a48203003e18ac2e486050296054448d820100261eac54685890e5a1e04177414b803e18ac0a5828d0112027495981be82470c3410181d701721804694834b064e2d745e285d90552048a101c415003e18ac1868d2906960c9c10182050b7a3f1c22892f527b203c42db878f0de608945e78b9b16ba2f14524843b0ff1081600f93d90476080c1868415003e18ac3038d2906960d1c4ab8fc708a24bd40a4807b01e20b340cb851f09ce10741e7828b044a2f3c5cd8bc91782057439d8621040a217c431884922921ea44538b3b0a661d642438d7b059234ea20ec01f0c5608ec1a5895725ea080c0608d2908a20d1c16681490a3a21048f4807b061a08945cd8bc917820f6c0ae8bd92126121c6ce423b861a105420e801f0696170c0fd8225179e2f1411d8bc8859b23e4085874b0be5080e00f860727d611241ef8bb10296040c30982030b860b32101c62b0406172424a88ef05dd0f7e2ee83de882b0c341a58347044a2ce2186c347061a2a8c00f8d2906960c9c59c8b27087210540eb93d916722d4c2ff833b10b202da20ac30d06960d1c59c8d29164e10e4551832704524f6c46580b716a6322c5a543df8c56112423892150b92069c30643638dae261c076430d803e0c342e185c10696007c7e3810327b2052497a895701820d1c03d823d0c161264901869b088247a417782cd05321bb418381d6861b052497a8957003e0d8c1ef86f31f8e03c4694834b064e2aec1f18415154a0aa421c830c87bf007c9ec814925ea255c1a586a10e720d8c11e8abb15b20f8c2de8983159d0d8e3778fc702061144060862b09322314901869b0b920bbc2db847514521e3c3688ca4860f0d8c1ef83068bbb18ac2248bb1242a069c39e44938c9a124c27845d986960d1c2eac5d5167114de29b81cd038235ba29bc5371d7517563bd81d6896f13440d784b68ba743c437c8f848ba30f94211835318ce462c141833c8b9f2c5c1078219156d16e69d7865102b10f0e1e185b90679172e0ae8204857f1c7415f45c7a142169e84484bd2125169627784b880f701ec3a281888b47374425f90f88b4321940ab45958cfa0bba2c1c3fb0c8115f629285271d0d15d634186811bf515860a1832c83ab1a7429281d48abb122c4874557825a05146a2451b9b6a12bc6e14511a1ae43dc25f8dce89ab37042578dcc81ef209c07b41d583aa13321d4c5c1003d0c6e3138a7283ab494c28d405789aa35dc2b0801f0b8206942ab8fb703aa399409580570d723ecc2688fb10cde00c42c78d770ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x9fa102c5870b9a18e4102413f85320a7402b86810d86414c6ca82452592071c7a7411f83863e22052c0850aae3652026c04d09e60a1c14c829d00ae1a0c33e86c3034a047c15c824901c21f5c08c83b3027e0b2c13f81290f92272c052842508560fb213fc64d0c9609fa165c64d0c96365425f905f04ff325c8e88cbd269504fe3618057053a0a64026811f076624ec279864b0c16181407391d1048a1b0c279804d0cfe1a0414e864b053224ec07391d102461a0c02b81a5057203843eb8119050e19f409487c9139610ac06b4129825236e46c391df1b9504a625f81850e0a409a08fc68309e60694182867d0cfe192c09482bf09e60c140e8811f027e0b0c122cd95097e417a09fc4f303a22d2409f85bd11e205740428db8823f0e4c8e88b21023d04a68378dc9038a325c1c991d10b7a3a8459081290cce290a11ec64b055d071687884bf1b9104be7c281c71b91013614e86810cfe1b0c00f812f009a1de41f581230ae6035a026c01f079e19f433f86bb038a0f9c05b82bf089608f413f8245009909fe5e782458bfe0dd211ec6290c9a192c6528646838b04bc361829d00ae1a04325864f047a09fc3a581c517922e6c39d8510838b34a400f82450066071213fc23d1a52007c36183050b7a2f1410c8b16847b04bc33f86810d860a741828057003e19f4325864f057e09fc2de874b07da14442f28e13047909fe5e28b6b003e0f3c5fc87411696446c13f426780361b6c3e4412f8d86192c14c82ae80af1a0c340867d0cfe1b0c325805703ae139406f8013025e13ec25784fd08fe0abc00990631fca0a048818e2f053a0a240a3909720563a6c22a86fd05fa22443ed412f8d8619fc33e868100ae075c27280df025e099c00986830c9e0b2c14e828705020b740ab8159060e130c0e681c71dea16147b4430783ae139406f80130996007c60e8d791b5236446c182c300d224f46d886390c6e244c2f683070b7a157c2bf8d4f03820dac6b380b700e60f9c0dd43079b5201a435285c91946165c2d58d67095a146c41e83bb00450b2e361867f0cfa1a0402b81d709ca037c09782670d060c1c14482810596130c0e990868597004c6bc8d910596366a183c6c300ae075c27280df00261a0c14f867f0cfa1a040978267099619a419a814706520c1c23390e920ba3f7c1f0845505860e22183c01f0c720c1a19ac0130d0219f419a905709fe382219ac01312761a0c340867d066a13fc2ba82c316910cd67ec8e2705822d22183c0df00260a7c0a38329060e431474790571d5e4082194d087208a405474086a500d20c6617e92e510a90c1e06f8013060e40247d382cb88aa0b0c1b48389059602da183c0df00260a7c0a38089003e073c0e483071e963b7c0b18131083616f4523430781be11541838335100620048ee8119034632ac7e943078026007c17e8e6905860da49ba838884cf004c27290e520b6048c86484ff053a0a24714908f2046051c22a86a500d245c4749412f8d86192c02b81d709ca037c00982ae80af1a04361864b04ce037c1838057096a0e4c042812f1a85015e183867d0d021b0c13380df0a3a1a0c33f8319025e050402b832905360a7482d8e7b208a24741b4838f016d0ca63408683060e0c6413380df0d8619fc00f867d099e050402b812f1bfa17ac28e864b0c9e048c6c88d430532366c3a783691b6a02dc217838f0f6e2fcc1c0871b11fa16f45f7405780ae0a6c6bc431984ce0c2e0a280de860f099c06f81450d8612bc264867d0d02099c06f84cf0a3a13cc341867f0c9619a4185830700ae0a6c6bd430b8992133c00f84b52582471c1c993470b7a2fbc1858299025e3502185c30b016e1c7c1f08da6861710bc1c5831917e62e9438d8da71b160e646b94307807a0c1c14c829b1b3a048c1b486fd016e1f7c217883117e61c6c2444307a0ce364c14e8289007e48a4823900b1e9a0da41cc80b7174a0e2c18c42678d02007c33e8dfd09de147427986830cfe1b0c325811d002632c41c880d506160abc13384af06520a742478307016e0d1c1a0906706d2411a1a3c1011f8a16f40e7818f1d910d061618cf312c62a8a194c32d0cd2364c6bd82c3007a33cc46b87db05f2224c3e493491b7d099e36186810d0613cc33e851d003e04740098cb107220c2c325867f055e03546fe84ef0cd2099c19484c320a23f4c161802f11ae1c9c17c87db0f92224c9a490c68653004c00f86070c9a192c6c88d791b520b0c5a485251b6232949ba826c84cf004c14e8289091e0c1c05b832904ce015c822836920b5099e16181011fa63f0c7348fa70b2e0f4c29382fd04cd0ca65a483e1210e149c740430b8cfa1a04341867f0d86192c28e80d5072232c4009801f1bfa13bc2d782af05020a742478427060e02dc185818f03062ac2185c01f1a26058c99b887d04d90c1e00f838f05960e2c28c826c85970e2c49842bf8f221dda15dd059095e4192154c18301ae3c7a140c281095e130c6d74281a18a13246de425d802612e2102cf8d038e37420ecc61905dd02c6340834c806702c49e18033179102c69e193d90c160efc694833b17922d3c2208bfd16da02dc19482cb057e1d0436c837b07be075a019c2191635004e01980b106962f2410c80b10066004c58d41c5843208945494181844a08f20a8d29d010d02c60c080b10026) (q (ReplayFast.packedGroup 6 0x182c4ef82c708ed06b600f8d2908a21f9c31581e1173606b45e785bd003e0f6c7e3810325ea08840608013178a11b405b81a11576234c35d8255128d06b60d6801e859f4bd40608b9b179206ec5e086211f8e03c497a819708a21cec20a8bc5059e152a20ac01f0c4218ac30285c322de05742e584e70d950746065822303a108d62f6857f04690fde7b58f77097a3e0a1eac7cd003d0f4e2e1801e878f2e7400f43c583823c3a1e1c871122605521dfc0d910e10eee29282ba8767243c1d2c0130ab50e662578d6887230034005803f11890e3e0e48d9e871715ac26643898026036425884b8817702ec06f42dd809a462a165c2dd05950e06349852b10a614e21bdd09f03a6073c0e48dc51e1614bc7c04377809a1e021bad0b3212212f484f43698026119a123c671048d0d36930889910690d2e03e83c2805300a41bb434781ae0cba19ac01301b205ec46589df02b20fec25880410a310a0622d8da30b0a071c7af41c58502071212cc60b0c560962199c33303a6073c6a643339b1e073476e43298bde007a192c98d05dd0c263448436860f088c1178ab28507181c97f427f80260552133c6a704bf0134362424d8a261b8210ac01302b1016e02d92fd0e0908360178086830b061410690fb095e443a106c4c7097a43c20c2d0db218a130486840bb89ca075a032c3451bb9015e17e88d6809b1a0c02b81a50cfe1a043618065238e0a24091804d040a0da433e81c50506091416180bb003e1e5422a838881df06146e5406581761a0c02b81a5009a1a0433e867f0d86192c03290a321a24464819803d0dfa1f5c08c80ef096a0e4c6e48ea1266a0c1c3bf805e81df013402b867d00ca428c33f91190d06069434090d1007a1bf43eb811920661b0c0e290f1053601a40d1821522ee0ca2032c0bb009a015c34186810cfe1b0c07780650f921dfc17c820d022e093413f4117a0924224849829b022d093612f82670536093428887d707361a8c3dc42678e9e41d212fd0730536048a106c0650f920be405d877f0d06015c0d2804d0d0219fc361864b0cd212d464b91d1268e052c2cb8055066a08343f287e923ba21ac1258267214e3d7485486a30e0e0e8c39f420d84be098c35190a907323e2a032c0ef0d06015c0d2804d0d0219fc361864b0cd2083425a8393268e052c0328309060e3a147518ceb1cb50c2680b903707420cca183c47d1b96429499a83a1223d0c1680e90d308fa3a2a032c7e523ba092c13390a7202e42947428f5d0d920c2403283a12151099e1b481d31b9908363418057034a0134340867d0cfe1b0c10687e523ba093414d826720a5083602680570d021b0c10a829b0492083410242498492361a106c3051b7243cc02d93350d3e4de42889265072a08347bb430580d2221437b9279072a144439185b71ad612fc7b54215a092403482f8069110a1bdc93c8f4f072a41d4106c5b70e4503be05d868300ae069402686810cfa19fc361864b0cd20c9c161829f096a03bc3eb8119060e0474182820d05f208540fc420d864e0b0c07787d70232083480b81a32125083608e8327058603bc3ed88930fae225c08c83250346430487a90f306d211f49be93491d2e02dc71584f3041a31b2192c11d206e409c81a8369064a39e405b86e5195d0c1632584b50f921dfc17c8305066b405c81b83338e9e40e2183c6690cfe19f43408057009a1a0c0d28327058603bc3ed88050fae046432586c3053e12d405d833506664b341838456866b1f243bf82f906620c1422a9016860b068c87b90930e9e43d2077c267048e32a484440bb8d06015c0d2804d0d0219f433f86c30c9603bc08e8013060a0a7c25a911d21b240ec83b90f904ce0b0c03487d7127a046405d912086530be43e49116860f0bfc852430580ae1a04361830481df015c34086c3003e03bc182c289238e0b2a122c24520a50b2e2d190d881df013402b86c301dd09fe80682490536361a133c03d01c20f5437e907305864462126c1a50296048c37e8205a112424c08bc4bf1b3d03be34181a50d0219fc33490d92076327401e824b0fae046413380ef0f920be40d183a121f103be4d080ef2242045c23e8ea68323326c679413f8a06075a08fc7a30df9029601e8488810701a44a2404d827e0a1c14e80570d061a0433e86c3034a052c02681c50e4e1f5c08c8082809b029402b829d0d024b240268dab1dee070c7b5404d8942029402b867d0d86192c0c8804d0ba6070c787404d80ae0a1c9648191014a1a0c14e86810296069409f867f0d8619a439382c30fbe20c402684890ad217242d982050ae2047a102ced91d6e1bc47894191814a1a0c02b829d034a04fc33e867f1b9237346a982c306d615c4126804d809a007a052c0a50d06015c0d2813f053a1a040a586c30cfa071439387d7023206420e2c1c521a1064609f8287053a015c34086c3010706443618057053a1a0409f82870106092438281850f920be413186a3040a1442124d01d097e409a102c705030a1f243bf82f9034643e20c2c18521a506466d58db91b0e04a405dc1a305f21f22052c29d00ae1b0c964820525921a0c02b829d0d02069409f82990cfa1b0c32580bb0a3a0e4c64b91d1003e005c02385bd165e1f140c880d9266e0fac09780a50586289c10c8a3a81774b241248057053a02ec61042498d86) (ReplayFast.packedGroup 6 0x157c2e4400d8db2105c21d8015001a2b0c029801306da155c00486f905de104c077c5ed0b6205ac2bb4053802a330c0068015245202ec56182ef0cfa462c1338f3f04be1ab428882b90caa0c8c217876f0246014c12280e70fca47741ea83090526093c28b84350409039e12480ef02521c146d5405385de0c9c14c874f022d003613b8015053600341b685570df2065a006c29b002a00341fc8cc30315003614d800b002a10ec20b80e704de014c00682ef029a16d40e78212801b105c21d8431001a31342bd853884df44ac48b86ec80a710c4005800f231209bc16b805305c63134343857b021a17b44c383ab0d9a112437586e705a6305a16bc00b001e094417786f90b6a292c36e83ab08920b5a171c053189a04344c383b5054509be8f980eb05d20bbc17186f90b6a09bc52542ed839e354a14dc00d0876010401f804308da0c1c2ab8f3f04be0a6c8c4832309c21dd438c892905d90c1e00a8cc3008224941838013052e02ec20685a7039e15aa206cf0d039e4282183c03f008211b40218925002a105c2ca810d0242261c2d580bb11e20c1c1b981a5116e1d8c6868f0d18ee43bc71a906d219e342402a81cf0b3a166409c850109f210342eb8a150f4e23fa2d5c10d007e010423685a3830202e22cac6d9001200342e493d70b6115de20d867710f102765eb809d008212ee22481a70be900b601684bb098e12bc87e44bba192130486f4469803a031423444a9a0a641542609050867315ac786428389823db2120c013034a0bbc1238285039242820f7d05f097a414a02ac37320da31dc71a82c1154500b688884bb21e9005600a843b082e00b405d805504820a0c33e918b04ce3cfc12f86ad05720c8c0f7876f0eea0ce428880ef0492048c3a7820505320a4c122942107ab052c61281a48673094456191f30aee27b2120c595005a01540358a53082e245c97b833900aa190c4928015005a09040358a5301760dcc7c181c11e190dce1ea84bd20be0dcc71543d59c46414c1b9c13901bd0b6687b9113097a435a120c06b14a6105c79f825f052a0a6c48b83230c861dd42bb870e8317039c177405580aa039e254825e80ab10ec103802d0176005420b8283124a16ac04b801700aa01bc2d185af0572039c0ef83d505c6090416c82e9034a091c1cf823506c20dcc3c2818a84c7409c25e901c831707e40c54247a19e43bc836903119823a7a0c5d2a1048e1f5c08c830504c612f481340e7802e039c5979189031616343f645af8dda308c217919b2311168e21d802d040e168c376842f225646222d1c417122e168a2d5c02d082e10ec00a8283040e010401f846d0b4709dc8c4428385de4e946268ac3247215ec0068538805b005421d84170ab6155c1778413005a1e6c0868283148e161e2388594805b104c36c8013001210ec01682838506161a209c013073e104c9eb459583f61bb22c3d2f50b0309dc1364575841e06741808aa4850711c489586ec802b0a0c00a92c1095307ec1914015882e10ec254810d0aea005403893d72696077c59792388aeb10ec20b91d10caa0c8c36e80c3085e194c8c444a983c24d7490a807712361134254934a8ae7035c0c18f10860f0c1c06f43af8bce0ebc421457199ee421a2b5cf01097a3bda2adc3a51585155e1b6825e8aab037410c85d48a9b09dc233413b8276037a2a5c52b26862bd22a4c6ab04bd133e26780de8a7f11740f291788a734f5c2f6421f8a82087a141c01306da0aba00fc283003d0afe15f801e896f12dc00f43df87be007a12cc259003d14ce8d5801e806700cc00f4335866a007a0d0c1a1003d147e909801e86370c6c00f446988d2007a20dc41b003d07ce0f9801e835f06bc00f41118222007a1fec3fd003d02ae055801e83e307c400f425184a2007a28cd39f003d0af615e801e855b0ab400f433b8676007a289c581003d094e129801e85d70bac00f450591d6007a281c5e3003d13f67cc801e89d320ec00f44e7904a007a00dc01b003d1396342801e89ab260400f44b98a7e007a25ac519003d1216242801e895b274c00f44a19202007a24cc5bf003d12566b0801e891f1f8c00f447f9966007a23ec779003d06f60de801e86070c0c00f4475a6ea007a132c265003d0e5e1cb801e88e3446c00f446da406007a22bd28d003d113e907801e888b46b400f443d8c4e007a21dc637003d10e6302801e886f18ac00f442f8f2e007a20ec63b003d105e31c801e882b182c00f436d88320c8a0a7c6cd029d067e0cf801e84ab007c3148254859f2bd492d820c858f149434e838a856713740c44255889e0dda0d8c2b324c106b60138505044231620ccc01f0b7a181c2e091ad0a3e0e949304189803e181c3538f2f227e1c0a09ac4c1098a373a05cc01f00264bd40608fc703f6054c5e081b1034e040c5e786770312170c40c8159178a0354098813503ae02e455d4189803e054c97a81b11f8e069c33b810301820624228862b06ee109c0cbc3a505dd054e0fd8bcf035a007c5e08bc90c4201ec7e3810301e24bd40cb80c108a234a45cd8b5d087618ac0f0801304aa1a8439c8ae3130e03fc0dd819907b605ac5e2836d0c0a170c20a80b722de05742e581a109e2219c55d88150dea054c38b82ff181e105a12ac01f0de63f1c08180c125ea18ac0f0898701fe06ec167816b1576))) (q (ReplayFast.packedGroup 6 0x356a01ac2eb12fa0142003c13b0752004c01a821502ae011c07f80071bbe071c7cd4007806a0f4c482818f02760854098816502ce07b406c8415000e10ec13b80fd07da112c01440fd827611040a24035827608540e180fd07a607ec399813b000e0ea4009815708b614dc04f83ed188601cc1d58027076213a41ae816b006a105c21d85ed0f1e1b4452f89130dc64cbc1774035806a377a07ec13b07520f4c009827701fa14dc05585a0838703441e981fb0e660aa20a2c013042a0a040ab413b88320f4c27184df028a136439980d7027505160a3873301ae05120d7c82f10a214aa0a2c11d223244a487284a31c8904ee009911920fe440c894852d1d5503f61818733090a006415440bf80ba0752015c02107520f4c0098dc9000e10ec20b81570a6e116c03983ab050e362403481d51bb21a9c489877f0bda3f54651865d1a5a0d72010c0bf0042130c01581c501364c040e68f0e817f008404d802b038a4c040e68f048043026c01581c5000e008402f8299076502ee0258ec5121e09d4997405f88760ecc10a83a50af64cbc76240218056071404d8dbd1b924c0400380bb0042377c21d93651bb2149405f8d571a7e11b402f40218176377c015809b038a001c21d8021017f012c2ae40bb8176372204dc02b013636f46e484c11ba5026e04d8487098643ea04dd10f098a43c202fc1e9143d00d60e68f2280571524015823b059900ae05f8035013603f40a291c7207a001c66183a11f1e017c01187e523ba04ec21e85a9021a070c997815f1e2e38fc7fd83a7005619a4325824b23a20d84482413b99863e3c09d858b03863c5a0a2c0fd025f325c8eb800b021a243a07ec0350a92436a05fc035017e436c9a38134817f18940d7800b23a2192c0868496813700d46d78dd30d021aac04d80bf0935026e3558681000e325c8eb91c70726002c6c48d4726320c6c2868dc91a7e0494269809b01f6376201ac0fd1b5e04bc2da81ff025e04340af8d7f0ce216d46b785b300be16a421e8007265e34fc8e380351b12008c3f291dd04960d843a68ddb25e2103a097c13b0b1205146ed40fd890e03f4097813b0b163c3c0e18cc31f0904be24385b5025d07fe9d28536828b0e84580413ba3a64b04325856481fb121c868405380a6162c08683d301fa0614985812f042604d207ec3d300a6162c08680fd192e071209acf6f038e36ba07ec0530b1604d407e8f6f03920a7484641359f0a072414e90a281fb043407e83d3095e3dec0e4829d212d014e29b805307a6043409a813b1e2e03f416d8f05095e3bea09dc4c709823bec0c58f0480a70f4c0868537038204d409d8f8f01fa0b6c029413b898e13047b7818b1ef504d61e28f8481d707240e98d49026a0f4c26c84e3012a3adc0a280eb027637aa075c0eb0c864d7410d83452311051620a8917091e09648958513043a1ccc75e41358392074c6a481351d6a051475b413583923adc0e481d31a92062c09a84c71f9e107a0c5c071008a062a0a2c4c1095e107c16d8eb2826b072475940f581ea13042638ef481eb3c0c2578ef880ff3b7c2578ee0804b07fc6a9401f81ea007c16c84c70982432a00fc13501ea4b6c03f80252212007c3a9909c803f0114930865102be0a1414b8feb205a41a402f90f709e605140be8e9d195e051c44c801f1c65009609a804500fe498402f865109e6057c07a84c1034a0dac8548297069a41d47528caf028e047471d8899003f1d5c00f835f084e172417c802508010dae02281cf03923c4c7c582e10d3601b40d09228869b0a1481c829720ea05f6096846080ff03d42c5834d021a15a409a92db008a07040e78435098244247bf909d24520a1414882970aee40b47f5906902b60dac01c807f0fae1f7408c87cb25aa05f474e81e9028e38ca21ad2db008a42a48918f8b050a0a449148297207206942bb907506d600e403f815b0fae1f7408c87cb25aa05f475281e9028e38ea1a6cf0909823c4a09ac0f5026a370c24390f681eb43fc07a8dd50986444a07ad0ff1a3e03d488984af21c201144929261036207f621d829881eb43fc88984af21c2011407a8f93069a025c657806f1d5240fc29386a5039207f48588855052e41ea1a6d0ff01ea3e4c88984af21c2011402f811d002641ec21a8f1b0b164e940af84f31ffe07248588285207e11847548147069a1d5c2dd9396886b03d40e08f9281eb444c25790e125b644b4022806d245203d421a8f1a81eb162c07a93a4886b004c83d811d00be05bc0e790b1050a0a4481f8fff058600e403f88d70fb60bf44028ea9066e051c112846d05e22a8a218c511085f146c26484c321950fd61fa8299082a14642e443f9802607be0f7906c87eb0a642e487d904d90f5639980d700590ed626284c11aa50d966c98dbd058635ea191d101090e37120cac1950e260fb2184c30319ea117c4478b98860f078c2af932e85e7089417942e98d5a097a171c4730e36173a16bc5a304d90a6e14d9101219a038c6e242d585a6155214dc29b097a13146db42d388e209b214dcdd7097e438a14cc3d3021a0b9a145cf75095e3e32137cb13041e2b2a124c081129e121c1fa4213898e0a2a102c58d05aa1ccc0c7836506a24edc0ef843b27e607d627882348317268c25b414d8876105c62d81f48253037410780ca80a73dec2578f6e802b) (q (ReplayFast.packedGroup 6 0x3a3420084750b45000e009800509e6084c08e87c123ba1c9c0c2842f1c4a14ec160800280470bbc1978285203e0a4403080ff0112004c00284f304260474173843b0b9203d40f9809d0afe00b4141867900461f948ee92731c4a051c2878e8d063311840c2402380c20bbc1978285203e01a410982e722ee008c86e877f003d03fe0d284af09823f5a030c2ef065e0a440308fd30af23f8a030c2ef0b920b9c21d808900260014030842f088a13bc213840f02aa13cc0478213023a0b0421a87db0f862014001822503d20cc407a82f901fe4874200406185de0cbc148828509e6084c08e85c90ad2061428e8319028e1094080846100c240a221ac1612716430a197c2ef011e0764196832e885f10e41ad850f26890c6686090ef0cde13cc10982ef0db2064428e81a5028e0a4413d842503b232fc8134061898e406c34c806108c2132c18c4057a182409c01e8056880b101420744259d323a5c2638e88883f1f3c1f681d8881f38ac71684c71c41101671a84bd1c45020e37b92eb01050fe60e4832f865e0a0a1fbc4af0a4a149c748431b886e0c6a1efc54118a50f662bb89328777004c2d2844484770eec11d4389871209b2046c0d904d900160f1800506b6023213ac3a904e90f1615e8503105a0fac290816d03720ea42da82eb02450ed65978a5287630bb426484c31de90eae0f5801b85ba099c00d43a78a8210721a6c559174500ce01988f08223044455a822314d10446117834c80830444020852f195e4d721ccc437195e025c1038017083500562b1801484af175411280ca849b14541e991f280f309341d480fd00f2004c025849f08ae143412b81b907ce0a9413485a084af004c21b83df02ae08043d540798026192c12b859305460f9c03c81b91a524712126c5c90b6a0bbc12693ae872714a47414381a21a449c2618de486bb004c10a815508da0994047810307f612d210cc21903ae0e0406f822306ba0064566421983ae0e041c98a31041e287c119821914d10e4e10b8b14870314f406f42a9804a0704154436ba1f2440426390cc86cb10dc979820705d20fec20281471166063a174c283038203d2154c2a905d10d7e6db848721c50d7606f822f17810d361128a1e867343ac88584af22490cde6a88333895e353a197c32302c615da196c3d9039207620cdc76d1752066c58d43139f1a131c7ca428387ee0c4c1418f6881d7073c0754323839e03d2174c2e91ad10aa61548f79090e3dda18dc44909764852186c04b009e11b2166c2cd1ed60c346b542cd859a130c2648f6885170a2c7c04313898e12bc7bc43038f92113a176cef71aa612fc780428385060fda032c013084a025414a829d00ca003423342eb89ee153c1078aa70e362aaa13ac27505d6424c243909485d7131426190a085d335b42608d6a815f105428280af08d9009601282e91e06130c78640af8096143498c80af0c9e279201bc13b006d0ba601283b5090e3c0216cc59b1f8d0b5e02593190c9e328c9d7801302ae01cc0578541265d09362868013087a055c039824c81eb03d419c42cd8732359a074c43903be3b2c48b85ed009603a215dc57b087217b424593848553130c2628f8283a3118c21286ed03a20082140c2a906460a042618dd68553445487c84c51ba10a06260832284eb367c6ce84c11b4107660ec85c6848b433426090e2847708ec73e4131802604c4122423b8a520aea10ec0732471084e009821307f1086e0868552842712a4106c4af098e41820ecc1d9095e131c84a42059b06130c80d41ff874a4c620ecd08b0982421a0eac0130a99070e0fd810a828b105420e402f81fa004c0ab935f01fa0ecc0098267004204c401784af098636c4364852504ce36c466e82e91b0500be1d980130262099c010811d028a431c6d4802f1fa60d0c13e93dd20360ae49fd402f8026047401782c30e4e4fec3ed901b100a0cdc1438570828b099c0108673099213ec6df83b3042a008400982dd04be075c21786910d5a4fa48fa80d51b0a048c9ee82390e0e0d942914131826212bc2648d9282633644261905081fb0254003405182d6069201ac73301ae356a003c215028a0f4c1d48007006a01441d483d3002604740e281831a9a354c6a58675058604c46a784d109ba35446aa84db1116201419b8453030101460098157023a0d0c0ea80fd038a060c6a98d550cd6070c0eb838112fa356402881d8838713cc27d92251a9d03f614984190e66035c07e403785da367a01ac00707520f4c0098037068607540e1803509ba4f7420c847103fd00d61e983a9006e004c1a181d50386001c0e28205006a0bba102c00707a6134420c81ff83061ccc2b980d70ac23bf20eac01302ae08540c7847101b24f7412d887705d5070e01b8007002604740e683331dc60a4c1968edf09a200d201bc00707520f4c00981c3006e07540e281831dce1ccc18182d683ab051410a40378386085401b814587a6063c06c8471075200cc0f381ed000e047405a820509ca08cc2ea4037800e0f4c01b81fb075207141e9811d0e6615cc0a2832d02d63bf402e84d11e0d071608e81e70066123c895847113be02d42ea4037816e060c0bc912b08e2277c01b41c387520f4c06b8303016e1c7c189416b805e1c9c92e820c828b0734768413b839a074c775413189f6152a07ec32f039e) (ReplayFast.packedGroup 6 0x10f40a2810d00c2000428c82bd0bb6177c1a881c1039216ec16e80f506ea3ff429083eb06724bd4171406b853a4242030c03b009f0b9c21e810d0942194201dc03b0d760a04027806b00c1019e2c4868a80c337442638db70d760a0403385c90b6637948e892f100c101ae071848721b20e84893874d017a4492033c10d2581013e01d86bb05021ad403380e3090e436468b9127009e250a033c6bb05021ad46e88c2d1bca131c6db804f00c31d346f1404f8c96195c2c493e90e5e172424b83510a66142c9a5403b800200ec6e88dd7009e00ec12f8dd6809f1ab435386ab0d5236346f08dc507020e8c292859f010500ee01d911500c24c044a7403b8076013c030c5490595013e9808480807713241af803b274a092201dc4c906be0a0400082031a420a0421e810d0b6616a4997815f226205c47219001238e026c820867505921bc2000cf8d00023dd401d804f00c23e042618d7525b63e7c14e82dd1ece1d3c7d04061809e00ec000812f1ee9013e01d80011eea3e5424384c11aea3e0496d82091f3e1d347d0403b8002013c7ba400188f6000401d84f300d6018408e84e31aea00c426b8f8100ba019c16780871f3a3cec3d8827d02323d1c0d182f9031101ae000847b09920a2c7e78d7480c301846ba800109ae3e040338f9d00ba00c401d83a908f601ac2938e6100da3d5c2b081431f362a1c7978997094a0be40a88f4680db0c540c4406b80ce3e7402e803b09e6000423d818900d63cec57a882b105e0de442884cd0a620fbc35281431cc23d1c1888f5680d7017401d84f3000209f47a386a5051e0e2c0a18f5680cf017401d84f30002149434e82c70326050c41b8f5710ba0a3c57a8f3a80c3138c000c0010077019c10c400186263e5423d803b023a00046fa8445026e04f409284ef1aea3d5c730828d09b201ac08a8f3b1f020c442538f46807f011c64380e4807700047ca84a31be900061898f9508f60004030803b00ce01b432184e7167900ee00080611f2a19bc189847b09e614ac427885d0a0e00ec75f8f95007e01b673086b909b23e0201fc03f028e01ac04f8b3d09720452030c3131f2a35d4030803109e606bc913400186263e5423d806d09e60ea40008d7505de00c40958e610c323e7434987a0800301b4279811d1f2a19bc18984d91f02000429285271f3a398403a806b013e04547a382f909b6495c0d1406d823a0862033c06108f6019c1898fcf0515019e0098f57023a13642718f811f2a14b473084a3028e37d2030cd75099200c410c80131eae15847cd83a900ce35d423d8f9505de19840304067823a135c7c086b71f3a10643da404f89be13747ca84d11f021a5c7c683d31aea050424081d3009e3d9c03384f308ba12341f8841d1cc210dc0368325042a49240c6406d913239cc79d837f0ad9019e1288e731e7501862c78f4680830104086843d08a20ddc2a180c125ea0cec17780af035247b202bc04514ad0156136805500160e942e481fd0872162c2bd81df13be3b2c2f6849b018a124a02ac5c90016162c2bd91890a82008e76581df265e03a2005c2ef0016008c03682830392076414b8043895208340f7402380060bbc52982e90b92000c177891114a63b2c00588f1138a0bbc19181d9052e0fa4088815d099e417a005c00306160c9c1738003087617241778023030a00240058911073e01b42bf82e880171724173800311e2008c0c2800d00860c9c21c82ef00aa01bc036828305d2002c1cb914303ee160c235400b80160e64232918907d60cb202ac00305de294c04b800f08360ba2021c32705de01ac657891114a60e4420280f506e607a409c90ef02ba287a011c3270006172417786d9004601ac657891114a6010c1c8847900aa0692011c00300ae008c21284bd1d3d015e7458023825a037a001c2e70876172421c82ef023a084c0478003001a061402b81d9050a0a44030809d0aee03d413581e3101e019c0d282c3004600e4860901d00d224f446b90d305fa244c745406785ce0bbc04780610aee007421d809d00ae07641488003001a06141de81d7038a13fc067814701da09c47d281b907d209b2030c05703b20b9c001800d030a10ec2e482ef05060ba403083bd03ae13fc0338147019f103c2608e2480cf0a44044801302aa4d7413c819b0afe0fa4051817304d9018617382e905060bbc02b81d905220a14001800d030a084c009811d087617240d282c3004633bc860901d0afe019c49e83c321a5015e177808f07f1008e173811d0426000c006818505de10ec0118147077a015c25e801304860b0c1238241050a0a0c04e840c80af109417790ef00c2069465d805708aa0a140ec406185de0a4413d81d9197e098a011c185004604fc2074023897a12bc35881d680070bbc044821300260b9c21d85c90ad213cc002832f0522018407f8003095e19ec0c8803d09120614419842f0f460584202400385de0cbc148806101fe0a140448013000a13cc109811d05ce10ec2e480030982098c01187e523ba4e2c7118147085e0c64745402380c2000c177832f050a13041318069011e084c17385c908724b540d191771d160be48698147077614741ec8211019e09aa001c2ef065e0a4403080ff050a023c044821305ce10ec2e48439203e1a94011816f0072277c174857700061f940d1848305f2)))) (q (q (ReplayFast.packedGroup 6 0x1ab4004829f028e0b7403880c9084e005408e800509e6003406c803900aa0354044932108ba17b4287805f02c616ec08083c900c2431480d817d1d11018603882070006097c356801304ce0c8416e800507ee0d341378f730e7615d457d405f80be12bc7638ed51df61184727405f9dae3c1476484611ca1002602a800d0006001414e800907620cda004c00500860154001829d00be08dc16e84310026055c13380d90192003401c80db09e6097c32b8691009a04742c2934f059a048c0e387070cf2002401082c30682148c6d8400981aa036422e807100261b6428780090afe0ada02ac00304ce0364064800d0072010c06a845d04be1ab432b804d000a01c400981a500aa04140a580e705da4d3c3f2812323ba19e4393824b001200841b0850f0469015602181a500060364064800d0072035422e825f0d5a00140388089028e109c99080150bda143c02a81631e023bdc76c8f0f19e2394a02ac0130006099c12f86ad03f20c84038820705f500e6001825f0d5a099c16e800500e2004c098829d028e109c00a803920920edc0e481631e9d00e6190823b00fe058c2dd83c9040e0e74137857515f1003600180050026003409881cf053a045c82384af2089003602180d50192036422e800304be195c133800500e2004c0068039053a02240a38427264200542f6850f02de11740e7806b159a1cac112826b06122f0201cc00d0086035406d80d908ba000c12f86ad04ce00140388013023a055c02f81cd038200e4166807326420d6c00a85ed0a1e00841a088d7040a0bfc6d84043800600140098295052600b602a8156801b05bc001800d052a0a4c01b400d89e6000c12f86ad04ce00140d28039005a05dc0ba800d037e092c3eb87df023220c407380a5028e0c12006c0c908ba001403880130db2143c004800d0bda00540e684271b5500b60d280db01b2000c12f800515460b0c00690d10756042a006c0130012069401c816f09e6000c12f86ad04ce0014038867b001a0294367882b106604643d180e704960a740448361194e428c21793e8801b00e4001825f0d5a099c00280130ad205e42e4824b0fae0464073804f0112051c00681f921e2068c8194003800a000c177810d009e023c20b802d00ce487c19181d900c2010c1f3806f044209b2037c08f00e2004c00e81e5127203bc081806d81460552021c005000604340214061800a0bbc001810d005a023c033921f06460764038850307d61ccc0304067805a0014177804f082e02240478003021a11a420581b30932123c20f402d800a0bbc02784170112000c086802d08d2102c021c41907a900b600282ef050607240ec82e90112000c086818f07d60e0c01680431a5207ec0224043800a0bbc14181c903b2000c08682e9031e0fac009804304da02e41b282f2801b105c038800d0a1e1b8202fc06d098612bc6bc4055861e074c0e481cf059a16146a8833305d901161ee81a105c5001602f8005274a01bc0228055021a0714010405f800a156a02ac005093a019c9d2805f002601bc086804505460a9c03a807d189e13f417883ed018e0152022c06f0af6043421c800500be01c402780450316022413b849b045a015432685ed12063f1a03ac06f021a001403382bf093a4e9402f801305460a9c010807d019600940ba85c507d60f9c054805480df001400985b8800b01c41d2800500de17a400a81b10eae0324213406f80e201bc1d2853f00ea172433680130eca11640af800525b6128422e82e501064f6c06c82291186035c220894111420fb4162909b21760bdc853408385ca09b203ac0710a7e001421383070b160434037805f00ea34a41fe805480eb004c0aa89df00e2128420082770b450016009815901b201c4037805f074a0014245932f05ae31ec15440058026055c53c821d000901c621e81fd0b9101be009821b002608f40ff405f8766017c1d28ec480bf07f402f840706ed017e0fe857b0a7e097c03780bb0036099c16e801300be055404486a104aa046a037c0130eca0db2036cd7b09923f4a035c57d07264262031c2eb00c6070477e8f11098e3c62031cf911ee2131c7c44061831e0ba401682eb0d5e06a433b4059834209b2027c09505ce00ec2db806b00da013c257847b06d60a547f6810d087a05148868013095e41ac23d836b0076097c14e82670d221ab4030808f220e40bc90f82ff0736098407b8f0a809f01b401d806b00b2013c1224059809e00ec035806d00de016408e90cd1d2a018c2938551109a046412f829d05ba1ab403090ed24f24092037c03b00da01ac27984cb05b6433414c85c90b2e16dc876829d00c20a24812839b010501b6036804f21b101b601d806b21f212f488a806d053a42aa036c03b0532172421e8145011e073c90f8f1480d716d41734059853200ec2e482bd00b216c420a806b098e12bc880806d039e023c90f8f0a80d70a6401d86590b920af40cc865100b216c420a806b039e023c90f8efe80d74334260806b21c501b623d84e3053a018684f84af212100ee036803b00c200040e081c900de0a7404b807114a601d204bc2e90016043428c8415076901be77990912156294c257807106f501b614c85c900da01842a483f510ea01ba03aceff1e2a131c78e406f8532172421e851906a205141b48d0b105a0bac158406d85ce) (q (ReplayFast.packedGroup 6 0xc5c47d400d8056009c009800502ae042400183a9005a00e40178287001900be009800502ae042400183fd005d00e61fe8013000a055c0848003001e00be07e81a1002100b622391bb237a0c7420482728057009c1dc819e804f00241fe8013000a055c08480270056001c02c83ec805700243e781a107c60f6c1958af2800f00140048003023a0ea426b81b9000e1af401581c7017e3d6a015c19b1ac9009e00183a907fa004c002815902ae0024001819f07a61a5439182ef032e023424f401d825213d429b4015809e00242c04011801209b2007c01302b20934177400d888e19f4009831f08120ad411f83cc80130034007831b095a09dc0a98003001a0ea4256827700120602007c0030026024406a8158801b00341a88013082e013c0ac800f0636034c3768013001a105c0278159001e0c6c024815725ea161400180fd0292000c007800d07a60d440098417009e055c18d83a5075231049c782ef0be206f2007c013001a105c027815702b24bd410081070206000c1d480091a5207841b181bb02d2003c07e82ad0021003e0508384801b000c007800d01f9003e00a890d002a003c00e8009002600140ac80ed08560d5421b81e10bce1144014401580060ea41e98013002a07ec06092f51f8e0b640dd81030cee240c1dc8743103219343978a7502b1005600183a91a520f4c21b81e10461003600183a907a6104c20c81e1075e2822004c4370006004c20a833506ba034404a8157020e19dc2198477029e03f2003c007000a37440038009000a35ac01380151b3e000c1e9800d002610ec20b81590382354c02383e701fa063c11a850f064a19f423887fa804f0f3c1c740159b3e000c1e983a91ad607046a9801302ae365400681fb25ea3ff46e68015165e04242388033046606741a4401583f615040098159008e055c04f8027008a059c0b2827708ea08cc05583c50606115a004c0030012025400987a5006d00260038009002a000c271801302b2000c02686c10526138c1438d870006138c26e814b034a01a46d580131b2a0f4c1d4811d02ae027c03985851aa600b43f286f7034645dc1ca82f91b9606e44c387030566496479782010da62b8c20c872f09aa0f1c07e802b228a0f4412b402d8cf621748ee8a410a11005600183d300260254177802d02b1003600181e503c6206461040078012000c0098081002a0f4c0ac8007001a0bbc016c24d00f1003600183a9050e0a4c040801302b2055c2c2802f0d4a08e403980ad01e20174001811d1926021c00687b30f620e5408c83790376068c25584cd02b618843cf84eb05560774425853500b60f5a003c015038e002402e8003000e137414981a519260a1c0164007838e073475b80131e9e02040ac801500120174001811d064a001c7c2837f00a1003602e8003023a0032017c1cd1db100b6001811d010e1ecc8ee80131e9e3dac7a0816b059e038402d8f8509e60ae49b78f86804315040a2401583a6071c7ae80810026055c0ac85850275003697e86f6801300146dc801302ae05640e381cd1eee16147804005812a000e004804f082e0224047800300e2004c2a982af0b524c842f68005084e029c0364005802600240278003055e19542a980890416105c1048071003a030c00280db0a86067c12e40058012013c20b80130006154c03882af0caa030c006801d0c9616a408680890416471c66191d7011e0054150825b113a05b41c380050a0611fc19f840100420bec21081db041e2c5c38d8b1e8043002404480030416471c661801303920c0417d4005805a001200ac009009e105c00980030aa601c41578655018600541f580050c960082016c0130006070c157402183f61ba2002c00d0012000c66180050a3a051c9ae826c802b002402784170026000c2a98071055e1954061800d003a16a408680891986475c047800503564fa40c783ed035a140c031400d8006471c66180090112475c027841704120014009847108664ef4658819502f500260018071002600240ef841502b2055c06c809f01a201dc01380150ee500260018005002605640ab809f00ee00242a98cc3055e471c08685a90cae192c15182a50686009c006818f0e6a06b420c8062801b0dc41bf816c8013000c009935f02ad000e00183ab0006097c004836d04ce0b74006829d004200b413b86a105a900b6001825f00120db4006829d0cae0134038814505320fd439783eb031e00bc2b9400d8006097c004836d0caa00140388013001a119ca1a8417005a023c032803904fe0e5c48185ed01de005423f8129007a014c52380ea80730024001800d005a0194044808f0026119c20b943504be0db43568267000a01c408e81470d5e00e4094834f007a026405181c901de39747a18f8501f63e5a01cc4170012000c12f865504ce0b740388038807b428c84684af212d00b60028013005a0562006c00304be00241b6865504ce0b74038801b06ee1a8420b83fb080e0b54010808f011200341368039886603140fa814c801b099413640098006099c16e80050012095435083ba8013003402180d501920364001845d09e6097c35682dd000a01c4009811d00720154004829f0112051c2139321002a17b4287805f02c616ec2e481010ad2163403084af0cf600f40528191220620cc08f909680c3004c021800304be) (ReplayFast.packedGroup 5 0xac3df4037807e0014021805d00be014401086ed082a0cec7e38733007a104401b8c430d42010401c81ed008e327c0bf40478dda1c6c2a285c5223100de0108047006e0f8c1f0816f05ea2de200bc09325a2005a031c03f00c300142e4405f807e008419d80270f9e0fb4023405d805600b41948aba80b700b454b402183d6008401fc02b005a2aea007c45d074d002e027821f001500260078008800f15040034003800600fa02bc00300ad016600185410575015600181d080a7000c10c405180060962027c54106ed013604280088093061c0044047800611ba022c0b30011010e00188f08083000c5e8403d80061d7a01cc517001100ce95580088063383c004402f842e0022016c223001100ae117800880530434005400580060012013c0030a821144258870106520d9c06092f527d6069c12985c900f60334483830d129a13b42d6851c804716dc01d401d8a8207842d887aa8003165c0004017882a230a00ac27711d1004e226810e80231504001857b0b16008a007d23f04462b3c390817906c21ccc0c782771e4d00060cd8000801b06e4000803b07a6067458b40098006037a003c0030bd6179c9978c7d009612ca002c3a90081000e00280030026001c0ef84150752003400780090342147c2f2842d002e022c1df8157021249642a08567028a0d5c3c28028801f00342c38006801b000c003801301b21fc2004c0fd0005001e0098007002a0562003c00904da0024001801303f609dc26a849505ca0f4c376804f08ce4d4400e4005800a113c0084005800a004c0ab8159013e0024006811b00ee001c001800f01fa0ea408e81e701b200cc0da80b5089e2c0a003c44f00120b4c0138007002600140ab8159013e002400681270802000c015826d03be10541d4854103f6112c1ef83d305aa1bb41d687110a6e03f41be80288057004c002815900120232013c00905a6000c1e981fb001200340138389002600140ab8159013e0024006812705aa1bb46ec81c71f2d009e00183d303f6004c002815702b2027c004800d1036049c5a0826d01b202c41d482d50dda04d40cd8003002604746b78f431ea200c402d4007802600140ab8159013e00240068127004e075413681fb089611c406c800705aa1bb41b74027802600140ab8159013e0024006881b1682000c14f86c1004e4f7423884fd04d9009e002801302ae056404f8009001a049c5a08003228e2614965826d0a821e3c61b83a90e950036009800502b2055c00480030212009c223800d075200ac2c28121036e0d641e08039009a1b041348c0d11f60a7c1ff876127ba03e41c6402b801a009c009800502ae))) (q (ReplayFast.packedGroup 4 0x140008003031e003423f844307a60434170800a801b0004001818f07a60004001800d080600ea006c001000604340c7400384660012000c0050466005c00683d3002e000c021800507ca2cbc8f4847f0001000e00b800d07a6006c1c380050846262400b8b2f254a0074001800f01e6006200ec0050b22001c2b7822b068a0b7a00dc0050846262400b800d08fa0b441e98b2f00064a940078019805e001c02280dd0dda37cc69f81cb1c3500362e4858b0086006c002842307d626242e4856900520d2c0064017802e0e0c1d492e3070e043400380190e5204140028423002e0e0c4c483a925c60434003803b125e16d42e8829a8033001c620825f0536330c01d4017875204340028423002e262400c82dd04be1ab419e892f007500660118112802f0fac002401584ee0012003c005046600c4002847f03e2006426a85b7000e00460048015016d001e1e98006800b0014019803f08a20f4c008804f0dde00a2003c451009e015c3638029257a0f2c3504005806600fc002802100561242002c03f082a01740108017000a018422892f5067603043998037004e01ec3e783ed23d20074236850f000e00f42718041007242d2020c73301ae3bc484d90af044e423a01ec733068d00de0298017807e017402f805100c63f1c00b80368073) (q (ReplayFast.packedGroup 3 0x3e00280030886013a006c0050006002c0218001000e1abc48d804d1aa20574016848f1599002e0268005000611fc0f88001000e04342da800b006a0034012400b800a000c23f85b50b6e0434000848f000e060c006801f00161d441f58274801b0014001844303e2000412f83eb228e31043b3400b800a000c23f85b5009a001c6eb81cf082e0bbc024804b07e50026004800507a60fa400a8005087e118c2148001091e001c17280548013002c0018005000207c42478009016d002e002800327d611fc35781f103c2000421183e502660d4c94887310026093c2a3868c800700bc0028001091e016a000c00504ee) (ReplayFast.packedGroup 1 0xe0f4c002800303e200042478010800f0014001847f0d5e07840048001091e001c00585c9130e246c006800f005201640e7804905cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40083 : (runProg 6 (evenMask 217) (s40083,get4 s40083 0) p40083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h60 h64 h76 h80 h84 h103 h104 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z7556 u64 64),(R u1 Z3 1)⟩,⟨Z767,(R (R Z4694 u56 56) u120 120),Z767,Z767⟩,⟨(R u93 Z1487 93),Z5883,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6954,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z141,Z3767,Z7680,Z141⟩,⟨(R u84 Z1021 84),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1733,Z6218,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z7118,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z325,Z4044,(R Z7786 u64 64),Z325⟩,⟨Z1158,Z5263,Z1158,Z1158⟩,⟨Z1942,Z6586,Z1942,Z1942⟩,⟨(R u127 Z2831 127),(R Z7257 u104 104),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z492,(R (R Z4356 u56 56) u120 120),Z492,Z492⟩,⟨Z1348,(R Z5609 u103 103),Z1348,Z1348⟩,⟨Z2170,(R Z6805 u64 64),Z2170,Z2170⟩,⟨(R u127 Z3243 127),(R Z7369 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,Z7592,(R u65 Z30 65)⟩,⟨(R u16 Z787 16),Z4763,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1510 29),(R Z5998 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),Z6992,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3837,(R Z7706 u104 104),(R u65 Z226 65)⟩,⟨(R u84 Z1037 84),Z5096,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,(R Z6369 u104 104),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z7147 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4160 u103 103),(R (R Z7814 u64 64) u104 104),(R u16 Z355 16)⟩,⟨Z1197,Z5422,Z1197,Z1197⟩,⟨Z1975,(R Z6670 u64 64),Z1975,Z1975⟩,⟨Z2965,Z7285,Z2965,Z2965⟩⟩,⟨⟨Z524,Z4450,Z524,Z524⟩,⟨Z1377,(R (R Z5676 u56 56) u120 120),Z1377,Z1377⟩,⟨(R Z2211 u44 44),Z6833,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3320,(R Z7397 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7622 u64 64),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4805 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6070 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z7025,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z271,Z3879,(R Z7733 u104 104),Z271⟩,⟨Z1107,(R Z5149 u103 103),Z1107,Z1107⟩,⟨Z1822,Z6438,Z1822,Z1822⟩,⟨(R u84 Z2664 84),Z7202,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u16 Z371 16),Z4210,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u84 Z1233 84),(R Z5473 u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2037,Z6736,Z2037,Z2037⟩,⟨(R u127 Z3037 127),(R Z7324 u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4538 u56 56) u120 120),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1406,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2273 108),Z6853,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3373,(R Z7511 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,Z7654,(R u1 Z100 1)⟩,⟨(R Z958 u20 20),Z4840,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1654,(R Z6138 u104 104),Z1654,Z1654⟩,⟨(R u113 Z2517 113),(R Z7067 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,Z4013,Z7757,Z292⟩,⟨Z1136,(R (R Z5218 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1860,Z6498,Z1860,Z1860⟩,⟨Z2778,Z7229,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z415 1),Z4314,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,Z5544,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6766,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7349,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4606 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5779 u56 56) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2318 109),(R Z6880 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3496,(R Z7531 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7568,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z4704,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5935,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6972,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3794,(R Z7689 u104 104),(R u84 Z173 84)⟩,⟨(R u84 Z1025 84),(R (R Z4894 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1737,Z6254,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z7128,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z332,Z4130,Z7794,Z332⟩,⟨Z1167,Z5271,Z1167,Z1167⟩,⟨Z1949,(R Z6605 u104 104),Z1949,Z1949⟩,⟨Z2916,Z7263,Z2916,Z2916⟩⟩,⟨⟨Z505,Z4388,Z505,Z505⟩,⟨Z1354,Z5615,Z1354,Z1354⟩,⟨(R u108 Z2176 108),Z6813,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7374 u104 104),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7599,Z35⟩,⟨(R u16 Z791 16),Z4770,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1530 93),Z6018,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6998,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R Z7710 u104 104),(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z7161,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z359,Z4170,Z7834,Z359⟩,⟨Z1203,Z5434,Z1203,Z1203⟩,⟨Z1987,Z6682,Z1987,Z1987⟩,⟨Z2990,Z7307,Z2990,Z2990⟩⟩,⟨⟨Z551,Z4470,Z551,Z551⟩,⟨Z1385,(R (R Z5694 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u108 Z2217 108),Z6839,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3335,Z7492,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R Z7635 u104 104),(R u65 Z67 65)⟩,⟨(R Z906 u20 20),Z4817,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),Z6090,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z7030 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z277,Z3980,Z7738,Z277⟩,⟨Z1114,(R (R Z5161 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1830,Z6450,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z7206,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z382,Z4220,Z382,Z382⟩,⟨Z1241,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1241,Z1241⟩,⟨Z2045,Z6748,Z2045,Z2045⟩,⟨(R u127 Z3044 127),Z7332,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4547,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1410,(R (R Z5739 u56 56) u120 120),Z1410,Z1410⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R Z6858 u104 104),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7658,(R u1 Z104 1)⟩,⟨(R u84 Z967 84),(R Z4851 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1658 u80 80),Z6158,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,Z7085,Z2522,Z2522⟩⟩,⟨⟨Z296,(R Z4018 u103 103),(R Z7762 u64 64),Z296⟩,⟨Z1140,Z5238,Z1140,Z1140⟩,⟨(R u45 Z1873 45),Z6518,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u120 120),(R Z7237 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R Z5561 u103 103),Z1322,Z1322⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,⟨(R Z3181 u64 64),Z7353,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4623 u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1444 84),(R (R Z5803 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2324 109),(R Z6893 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3503,Z7536,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7575,(R u65 Z22 65)⟩,⟨(R u16 Z779 16),Z4753,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6979,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z180,Z3811,(R Z7696 u64 64),Z180⟩,⟨(R u84 Z1029 84),Z5064,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1753,Z6274,Z1753,Z1753⟩,⟨Z2575,Z7133,Z2575,Z2575⟩⟩,⟨⟨Z347,Z4136,(R Z7805 u104 104),Z347⟩,⟨Z1180,Z5283,Z1180,Z1180⟩,⟨Z1967,(R Z6614 u104 104),Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R Z7269 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4408 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1358,(R (R Z5639 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2181,Z6819,Z2181,Z2181⟩,⟨(R u127 Z3293 127),Z7385,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7606 u104 104),(R u1 Z39 1)⟩,⟨(R u16 (R u12 Z795 12) 16),(R Z4776 u103 103),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1534 93),Z6034,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7006,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z256,Z3866,Z7721,Z256⟩,⟨(R u93 Z1077 93),Z5138,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z6402,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z7176,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,(R (R Z4176 u56 56) u120 120),(R Z7842 u64 64),Z363⟩,⟨(R Z1222 u20 20),(R (R Z5450 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1996,Z6694,Z1996,Z1996⟩,⟨(R Z2994 u124 124),Z7311,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4498 u56 56) u120 120),Z557,Z557⟩,⟨Z1392,Z5712,Z1392,Z1392⟩,⟨(R u108 Z2222 108),Z6844,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,Z7502,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z7643,(R u65 Z71 65)⟩,⟨(R u84 Z921 84),Z4827,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6113,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2509 113),Z7044,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z284,Z3990,(R Z7743 u104 104),Z284⟩,⟨Z1124,Z5176,Z1124,Z1124⟩,⟨(R u108 Z1846 108),(R Z6462 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2719 113),Z7212,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4231,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1255 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2054 u56 56),Z6755,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u60 Z3061 60),Z7338,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4560 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1414,(R Z5753 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2298 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3456,(R Z7521 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7663 u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z972 84),Z4857,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z7091,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z4027,(R Z7771 u104 104),Z300⟩,⟨Z1144,Z5245,Z1144,Z1144⟩,⟨(R Z1920 u103 103),Z6546,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2786 u120 120),Z7245,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z460 12),Z4334,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1335,Z5579,Z1335,Z1335⟩,⟨Z2156,Z6775,Z2156,Z2156⟩,⟨Z3196,Z7359,Z3196,Z3196⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1471 29),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),(R Z6916 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3528,(R Z7541 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,Z7585,(R u65 Z26 65)⟩,⟨(R u16 (R u12 Z783 12) 16),Z4757,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u29 Z1505 29),Z5982,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2381,Z6986,Z2381,Z2381⟩⟩,⟨⟨Z194,Z3821,Z7701,Z194⟩,⟨(R u84 Z1033 84),Z5071,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1760,Z6354,Z1760,Z1760⟩,⟨(R u49 Z2579 49),Z7139,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4147,(R Z7809 u104 104),(R Z351 u103 103)⟩,⟨Z1190,Z5296,Z1190,Z1190⟩,⟨(R Z1971 u104 104),Z6654,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2956,Z7280,Z2956,Z2956⟩⟩,⟨⟨(R u12 Z513 12),Z4436,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1368,Z5658,Z1368,Z1368⟩,⟨Z2203,(R Z6828 u64 64),Z2203,Z2203⟩,⟨(R (R Z3316 u120 120) u124 124),Z7390,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R Z7610 u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4801,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z6054,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2473 108),(R Z7012 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z267,Z3875,(R Z7726 u64 64),Z267⟩,⟨Z1095,Z5143,Z1095,Z1095⟩,⟨(R Z1817 u103 103),(R Z6418 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z7182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4194,(R Z7848 u64 64),(R u16 Z367 16)⟩,⟨(R u84 Z1228 84),(R (R Z5460 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2031,Z6720,Z2031,Z2031⟩,⟨Z2999,Z7318,Z2999,Z2999⟩⟩,⟨⟨(R Z561 u76 76),Z4527,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1396,Z5719,Z1396,Z1396⟩,⟨Z2235,(R Z6848 u104 104),Z2235,Z2235⟩,⟨Z3359,Z7507,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,Z7648,(R u1 Z90 1)⟩,⟨Z926,(R (R Z4834 u56 56) u120 120),Z926,Z926⟩,⟨Z1643,Z6122,Z1643,Z1643⟩,⟨(R u113 Z2513 113),Z7056,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z288,Z3996,(R (R Z7747 u64 64) u104 104),Z288⟩,⟨Z1131,(R (R Z5188 u56 56) u120 120),Z1131,Z1131⟩,⟨(R u108 Z1853 108),Z6482,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2734,(R Z7219 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4239 u56 56) u120 120),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),Z5522,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6760,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7343,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4595,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1420 60),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),Z6874,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3489,Z7526,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7673,(R u65 Z128 65)⟩,⟨(R u84 Z1017 84),(R Z4868 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6198,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7099 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z320,(R (R Z4034 u56 56) u120 120),(R (R Z7775 u64 64) u104 104),Z320⟩,⟨Z1148,(R Z5250 u103 103),Z1148,Z1148⟩,⟨Z1931,Z6562,Z1931,Z1931⟩,⟨(R Z2810 u56 56),Z7251,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u12 Z475 12),Z4350,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1342,Z5601,Z1342,Z1342⟩,⟨(R Z2162 u44 44),Z6796,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3207 u125 125),Z7364,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z722,Z4666,Z722,Z722⟩,⟨(R u29 Z1483 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z6948,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3538,(R (R Z7545 u64 64) u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7559,(R u1 Z4 1)⟩,⟨Z768,(R (R Z4695 u56 56) u120 120),Z768,Z768⟩,⟨(R u93 Z1489 93),Z5899,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6956,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u12 Z150 12),Z3769,(R Z7681 u64 64),(R u12 Z150 12)⟩,⟨(R u84 Z1022 84),(R (R Z4885 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1734,Z6238,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z7119,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z4122,Z7788,Z328⟩,⟨Z1160,(R (R Z5264 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1943,Z6590,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),Z7259,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z502,Z4362,Z502,Z502⟩,⟨Z1349,Z5610,Z1349,Z1349⟩,⟨Z2171,Z6808,Z2171,Z2171⟩,⟨(R u127 Z3245 127),(R Z7371 u104 104),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7594,(R u65 Z31 65)⟩,⟨(R u16 (R u12 Z788 12) 16),(R (R Z4764 u56 56) u120 120),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1527 93),Z6006,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z6993 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7707 u104 104),(R u65 Z227 65)⟩,⟨(R u84 Z1038 84),(R (R Z5098 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1770,(R Z6370 u104 104),Z1770,Z1770⟩,⟨(R u49 Z2590 49),(R Z7148 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z356,Z4163,(R Z7815 u104 104),Z356⟩,⟨Z1198,(R Z5423 u103 103),Z1198,Z1198⟩,⟨(R Z1976 u104 104),Z6674,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2978,(R Z7286 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z528,(R (R Z4454 u56 56) u120 120),Z528,Z528⟩,⟨Z1380,(R Z5681 u103 103),Z1380,Z1380⟩,⟨(R Z2212 u44 44),Z6834,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,Z7489,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7625,(R u65 Z64 65)⟩,⟨Z883,Z4806,Z883,Z883⟩,⟨(R u93 Z1582 93),Z6078,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),(R Z7026 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z273,Z3881,Z7735,Z273⟩,⟨Z1108,Z5152,Z1108,Z1108⟩,⟨Z1824,Z6442,Z1824,Z1824⟩,⟨(R u84 Z2670 84),Z7203,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z372,Z4211,Z372,Z372⟩,⟨Z1235,Z5474,Z1235,Z1235⟩,⟨Z2039,Z6738,Z2039,Z2039⟩,⟨(R u127 Z3038 127),Z7327,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4539 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1407,(R Z5730 u103 103),Z1407,Z1407⟩,⟨(R u108 Z2279 108),Z6854,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3375,Z7512,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,Z7655,(R u1 Z101 1)⟩,⟨(R Z959 u20 20),(R (R Z4845 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),Z6146,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z7082,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,Z4014,(R Z7758 u64 64),Z293⟩,⟨Z1137,(R Z5227 u103 103),Z1137,Z1137⟩,⟨(R u108 Z1864 108),(R Z6502 u104 104),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2779,(R Z7230 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,(R (R Z5547 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6767,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,Z7350,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4607 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5784 u56 56) u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2319 109),(R Z6882 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,Z7533,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7569,(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z4714 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5939,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6973,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z174,Z3795,Z7691,Z174⟩,⟨(R u84 Z1026 84),(R (R Z4899 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1749,Z6258,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z7129 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z334,Z4131,(R Z7795 u64 64),Z334⟩,⟨Z1170,(R (R Z5273 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1956,(R Z6606 u104 104),Z1956,Z1956⟩,⟨(R u113 Z2921 113),(R Z7264 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4390 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1355,(R (R Z5621 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u108 Z2177 108),Z6815,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7375 u104 104),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7600,(R u1 Z36 1)⟩,⟨(R u16 Z792 16),Z4773,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1531 93),Z6022,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z7001 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,Z3860,(R (R Z7711 u64 64) u104 104),Z244⟩,⟨(R u29 Z1056 29),Z5125,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z7164,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z360,Z4172,Z7835,Z360⟩,⟨Z1204,Z5436,Z1204,Z1204⟩,⟨Z1989,Z6683,Z1989,Z1989⟩,⟨Z2991,Z7308,Z2991,Z2991⟩⟩,⟨⟨Z554,Z4474,Z554,Z554⟩,⟨Z1389,(R (R Z5698 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u108 Z2218 108),(R Z6840 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3337,(R Z7493 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7638,(R u65 Z68 65)⟩,⟨(R Z907 u20 20),(R Z4818 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6094,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),Z7037,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3982,Z7739,Z281⟩,⟨Z1117,(R Z5166 u103 103),Z1117,Z1117⟩,⟨Z1831,Z6451,Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z7207 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,(R Z4222 u103 103),Z385,Z385⟩,⟨(R u84 Z1244 84),(R (R Z5490 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2051 u56 56),Z6750,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z3049 u124 124),Z7333,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4553,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1411,Z5741,Z1411,Z1411⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z6859 u104 104),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7659 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z968 84),Z4852,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z7086,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z297,(R Z4019 u103 103),(R Z7767 u64 64),Z297⟩,⟨Z1141,(R Z5239 u103 103),Z1141,Z1141⟩,⟨(R u45 Z1886 45),Z6526,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2783 u120 120),(R Z7240 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z5568 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2144,(R Z6771 u104 104),Z2144,Z2144⟩,⟨(R Z3182 u64 64),(R Z7354 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z696,(R Z4627 u103 103),Z696,Z696⟩,⟨(R u84 Z1450 84),(R (R Z5807 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),Z6901,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,Z7537,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z7576,(R u65 Z23 65)⟩,⟨(R u16 Z780 16),Z4754,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1501 29),Z5966,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6980,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3813,(R Z7697 u104 104),(R u84 Z183 84)⟩,⟨(R u84 Z1030 84),Z5067,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1755,Z6278,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z7134,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4138,(R Z7806 u104 104),(R Z348 u103 103)⟩,⟨Z1181,(R Z5286 u103 103),Z1181,Z1181⟩,⟨Z1968,(R Z6618 u104 104),Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R Z7270 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,Z4426,Z510,Z510⟩,⟨Z1359,(R (R Z5643 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2182,Z6820,Z2182,Z2182⟩,⟨(R u127 Z3294 127),Z7386,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7607 u104 104),(R u1 Z40 1)⟩,⟨(R u16 (R u12 Z796 12) 16),(R (R Z4780 u56 56) u120 120),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1535 93),Z6038,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z7007,Z2435,Z2435⟩⟩,⟨⟨Z261,Z3868,(R Z7722 u64 64),Z261⟩,⟨(R u93 Z1082 93),Z5139,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),Z6406,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z7178,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4182,Z7844,(R u16 Z364 16)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5455,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1999,Z6702,Z1999,Z1999⟩,⟨(R Z2995 u124 124),(R Z7312 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z558,Z4518,Z558,Z558⟩,⟨Z1393,(R (R Z5713 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u108 Z2223 108),Z6845,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3352,Z7503,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3694,(R Z7644 u104 104),Z87⟩,⟨(R u84 Z922 84),Z4828,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z7045 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3991,(R Z7744 u104 104),Z285⟩,⟨Z1125,(R (R Z5179 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1847,Z6470,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z7214 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z402 u104 104),Z4234,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1281 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2055 u56 56),(R Z6756 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u60 Z3067 60),Z7339,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4576 u56 56) u120 120),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u12 Z1416 12),(R Z5761 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2301 45),Z6869,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3460,Z7522,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7664 u104 104),(R u65 Z125 65)⟩,⟨Z980,Z4859,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z7092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z308,Z4030,(R Z7772 u104 104),Z308⟩,⟨Z1145,Z5247,Z1145,Z1145⟩,⟨Z1924,Z6550,Z1924,Z1924⟩,⟨Z2787,(R Z7247 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z466,Z4336,Z466,Z466⟩,⟨Z1336,(R (R Z5582 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6776,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3198,Z7360,Z3198,Z3198⟩⟩,⟨⟨(R Z719 u80 80),Z4651,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6927,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3531,(R Z7542 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,Z7588,(R u65 Z27 65)⟩,⟨(R u16 (R u12 Z784 12) 16),Z4758,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1507 29),Z5986,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6987,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3823,Z7702,(R u1 Z195 1)⟩,⟨(R u84 Z1034 84),Z5089,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1761,Z6358,Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z7140,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4148,(R Z7810 u104 104),(R Z352 u103 103)⟩,⟨Z1193,(R (R Z5299 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z1972 u104 104),Z6658,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2958 60),Z7281,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4438 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1369,(R (R Z5659 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2204,Z6829,Z2204,Z2204⟩,⟨Z3317,(R Z7391 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R Z7611 u64 64) u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z6058,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7014 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z268,Z3876,Z7727,Z268⟩,⟨Z1096,(R (R Z5144 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1818,Z6426,Z1818,Z1818⟩,⟨Z2628,Z7183,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z368 16),Z4195,(R Z7852 u64 64),(R u16 Z368 16)⟩,⟨Z1229,Z5464,Z1229,Z1229⟩,⟨Z2032,Z6722,Z2032,Z2032⟩,⟨(R u60 Z3009 60),(R Z7319 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4531,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1401,(R (R Z5721 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2241,Z6850,Z2241,Z2241⟩,⟨Z3361,Z7508,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7649,(R u1 Z91 1)⟩,⟨Z934,Z4836,Z934,Z934⟩,⟨Z1645,Z6126,Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R Z7060 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z289,Z4006,Z7754,Z289⟩,⟨Z1133,Z5209,Z1133,Z1133⟩,⟨Z1854,Z6486,Z1854,Z1854⟩,⟨Z2754,Z7224,Z2754,Z2754⟩⟩,⟨⟨Z406,(R (R Z4240 u56 56) u120 120),Z406,Z406⟩,⟨(R u93 Z1293 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z6761,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7344,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4599,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5770 u56 56) u120 120),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2314 109),Z6875,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3491,Z7527,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7676,(R u65 Z129 65)⟩,⟨(R u84 Z1018 84),Z4869,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1712,(R Z6202 u104 104),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z7108,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z321,(R (R Z4035 u56 56) u120 120),Z7782,Z321⟩,⟨Z1149,(R (R Z5254 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1936,(R Z6570 u104 104),Z1936,Z1936⟩,⟨(R (R Z2811 u56 56) u63 63),Z7252,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z478,Z4352,Z478,Z478⟩,⟨Z1343,(R (R Z5604 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u108 Z2164 108),Z6797,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3208 u125 125),Z7365,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z724,Z4667,Z724,Z724⟩,⟨(R u93 Z1484 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6949,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3539,Z7552,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7565 u64 64),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),(R (R Z4696 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5907,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z6963 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3774,(R Z7686 u64 64),(R u12 Z159 12)⟩,⟨(R u84 Z1023 84),Z4887,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1735,Z6242,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z7120 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z329,Z4123,Z7789,Z329⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨Z1945,Z6594,Z1945,Z1945⟩,⟨Z2893,Z7260,Z2893,Z2893⟩⟩,⟨⟨Z503,Z4382,Z503,Z503⟩,⟨Z1352,Z5612,Z1352,Z1352⟩,⟨(R u108 Z2174 108),Z6809,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3246 127),(R Z7372 u104 104),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨(R u16 (R u12 Z789 12) 16),Z4766,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1528 93),Z6010,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6995,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,(R Z7708 u104 104),(R u65 Z232 65)⟩,⟨(R u84 Z1040 84),(R (R Z5111 u56 56) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1782,(R Z6371 u104 104),Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R Z7150 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z357,Z4164,(R (R Z7816 u64 64) u104 104),Z357⟩,⟨Z1199,Z5426,Z1199,Z1199⟩,⟨Z1983,Z6678,Z1983,Z1983⟩,⟨Z2979,Z7290,Z2979,Z2979⟩⟩,⟨⟨Z538,(R (R Z4455 u56 56) u120 120),Z538,Z538⟩,⟨Z1383,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1383,Z1383⟩,⟨(R Z2213 u44 44),Z6835,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3331,Z7490,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7633,(R u65 Z65 65)⟩,⟨(R Z904 u20 20),(R (R Z4809 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6082,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2495 49),Z7028,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z275,Z3978,Z7736,Z275⟩,⟨Z1111,(R (R Z5153 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1825,(R Z6446 u64 64),Z1825,Z1825⟩,⟨(R (R Z2675 u120 120) u124 124),Z7204,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z373 16),Z4212,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u84 Z1238 84),(R (R Z5477 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2041,(R Z6740 u104 104),Z2041,Z2041⟩,⟨(R u127 Z3042 127),Z7328,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4540 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1408,(R (R Z5734 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z6855 u64 64),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,Z7656,(R u1 Z102 1)⟩,⟨(R Z960 u20 20),Z4849,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),Z6150,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2519 113),Z7083,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z294,Z4015,Z7760,Z294⟩,⟨Z1138,(R (R Z5231 u56 56) u120 120),Z1138,Z1138⟩,⟨(R Z1867 u104 104),Z6510,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2780,Z7233,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z5549,Z1316,Z1316⟩,⟨(R u109 Z2128 109),Z6768,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3179 u64 64),Z7351,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4608 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z6883 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3500,Z7534,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7570 u104 104),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4715 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1496 93),Z5954,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R Z6974 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3799,Z7692,(R u84 Z177 84)⟩,⟨(R u84 Z1027 84),Z5058,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1750,(R Z6262 u104 104),Z1750,Z1750⟩,⟨(R u113 Z2557 113),Z7131,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z4132,(R Z7796 u64 64),Z340⟩,⟨Z1172,Z5278,Z1172,Z1172⟩,⟨Z1957,(R Z6607 u104 104),Z1957,Z1957⟩,⟨(R u113 Z2927 113),(R Z7266 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4392 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1356,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1356,Z1356⟩,⟨(R u108 Z2178 108),(R Z6817 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7376 u64 64) u104 104),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7603,(R u1 Z37 1)⟩,⟨(R u16 Z793 16),Z4774,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),(R Z6026 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7003,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z247,Z3861,Z7718,Z247⟩,⟨(R u93 Z1070 93),Z5127,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1791,Z6390,Z1791,Z1791⟩,⟨(R u113 Z2605 113),Z7165,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4174 u56 56) u120 120),Z7840,(R u16 Z361 16)⟩,⟨Z1209,(R (R Z5439 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1994,(R Z6686 u64 64),Z1994,Z1994⟩,⟨Z2992,Z7309,Z2992,Z2992⟩⟩,⟨⟨Z555,Z4487,Z555,Z555⟩,⟨Z1390,(R (R Z5703 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u108 Z2219 108),Z6842,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7640,(R u65 Z69 65)⟩,⟨Z908,Z4820,Z908,Z908⟩,⟨(R u93 Z1593 93),Z6102,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z7039,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3983,(R Z7740 u64 64),Z282⟩,⟨Z1119,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1119,Z1119⟩,⟨Z1834,Z6454,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z7209,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,(R Z4223 u103 103),Z391,Z391⟩,⟨(R Z1251 u120 120),Z5492,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2052,Z6752,Z2052,Z2052⟩,⟨(R u60 Z3054 60),Z7334,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4556,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1412,(R (R Z5743 u56 56) u120 120),Z1412,Z1412⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6860 u104 104),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R Z7661 u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z970 84),Z4854,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6170,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7087 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,(R Z4020 u103 103),(R Z7768 u64 64),Z298⟩,⟨Z1142,Z5240,Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z6534,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u120 120),Z7242,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,Z4327,Z455,Z455⟩,⟨Z1329,(R (R Z5573 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2145,Z6773,Z2145,Z2145⟩,⟨Z3183,Z7356,Z3183,Z3183⟩⟩,⟨⟨Z714,(R (R (R Z4634 u56 56) u103 103) u120 120),Z714,Z714⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5812 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6906,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3506,(R Z7538 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z7578,(R u65 Z24 65)⟩,⟨(R u16 Z781 16),Z4755,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1502 29),Z5974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6982,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3816,Z7699,(R u84 Z186 84)⟩,⟨(R u84 Z1031 84),Z5068,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1756,Z6286,Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R Z7136 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4142,(R (R Z7807 u64 64) u104 104),(R Z349 u103 103)⟩,⟨Z1184,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1184,Z1184⟩,⟨Z1969,(R Z6622 u104 104),Z1969,Z1969⟩,⟨(R Z2942 u125 125),(R (R Z7271 u64 64) u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z511 u76 76),Z4427,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1360,(R (R Z5648 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2187,(R Z6821 u104 104),Z2187,Z2187⟩,⟨(R u127 Z3300 127),(R Z7387 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z7608 u104 104),(R u1 Z41 1)⟩,⟨(R u16 Z797 16),Z4799,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1536 93),Z6046,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7010 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z262,Z3873,Z7724,Z262⟩,⟨(R u93 Z1083 93),(R Z5140 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),Z6410,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z7179,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z365,Z4183,Z7846,Z365⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5456 u103 103),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2001,Z6713,Z2001,Z2001⟩,⟨(R Z2996 u124 124),Z7314,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4519,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1394,(R Z5717 u103 103),Z1394,Z1394⟩,⟨(R u108 Z2224 108),Z6846,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3353,(R Z7504 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3696,Z7646,Z88⟩,⟨(R u84 Z923 84),Z4829,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u16 Z1623 16),Z6115,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z7054,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3992,(R Z7745 u104 104),Z286⟩,⟨Z1127,Z5181,Z1127,Z1127⟩,⟨Z1848,Z6474,Z1848,Z1848⟩,⟨(R u113 Z2726 113),Z7217,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4236,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1286 93),Z5511,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u56 56),Z6758,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7341,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z4590 u103 103),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u60 Z1417 60),(R Z5762 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2302 45),Z6872,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3465,(R Z7523 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7665 u104 104),(R u65 Z126 65)⟩,⟨Z988,(R Z4860 u103 103),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z7093,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,Z4032,(R Z7773 u104 104),Z309⟩,⟨Z1146,Z5248,Z1146,Z1146⟩,⟨Z1925,Z6554,Z1925,Z1925⟩,⟨Z2803,Z7248,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z471 12),(R Z4338 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1337,Z5587,Z1337,Z1337⟩,⟨(R Z2158 u44 44),(R Z6778 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3199,(R Z7361 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4659 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z6931 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3533,(R Z7543 u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7589 u104 104),(R u65 Z28 65)⟩,⟨(R u16 Z785 16),Z4759,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1508 29),Z5990,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6989,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3825,Z7703,Z218⟩,⟨(R u84 Z1035 84),Z5092,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1762,Z6362,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z7143,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z4156,(R (R Z7811 u64 64) u104 104),Z353⟩,⟨Z1195,(R (R Z5303 u56 56) u120 120),Z1195,Z1195⟩,⟨(R Z1973 u104 104),Z6662,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2959 60),(R Z7282 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4442,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1370,(R Z5664 u103 103),Z1370,Z1370⟩,⟨Z2206,Z6830,Z2206,Z2206⟩,⟨Z3318,(R Z7394 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7618,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z6062,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z269,Z3877,(R Z7731 u64 64),Z269⟩,⟨Z1101,Z5146,Z1101,Z1101⟩,⟨Z1819,Z6430,Z1819,Z1819⟩,⟨(R u60 Z2642 60),Z7185,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z369,Z4196,Z369,Z369⟩,⟨Z1230,Z5466,Z1230,Z1230⟩,⟨Z2034,(R Z6723 u104 104),Z2034,Z2034⟩,⟨Z3015,Z7320,Z3015,Z3015⟩⟩,⟨⟨(R Z563 u76 76),Z4534,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1402,Z5723,Z1402,Z1402⟩,⟨(R u108 Z2269 108),Z6851,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3365,Z7509,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7651 u64 64),(R u1 Z92 1)⟩,⟨Z936,Z4838,Z936,Z936⟩,⟨Z1650,Z6130,Z1650,Z1650⟩,⟨(R u113 Z2515 113),Z7063,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z4007,Z7755,Z290⟩,⟨Z1134,Z5211,Z1134,Z1134⟩,⟨(R u108 Z1858 108),(R Z6490 u64 64),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2757 u56 56),Z7227,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4246,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R Z6763 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7345 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4602,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1425 12),Z5772,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),Z6876,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3493,Z7529,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7678,(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),(R (R Z4872 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1723,Z6210,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7109,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z322,(R (R Z4036 u56 56) u120 120),Z7784,Z322⟩,⟨Z1154,Z5258,Z1154,Z1154⟩,⟨Z1937,Z6578,Z1937,Z1937⟩,⟨(R (R Z2812 u56 56) u63 63),Z7254,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z484,(R (R Z4354 u56 56) u120 120),Z484,Z484⟩,⟨Z1345,Z5606,Z1345,Z1345⟩,⟨(R u108 Z2165 108),(R Z6798 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3209 u125 125),Z7367,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4679 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1485 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6950,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3540,Z7554,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3550,Z7567,(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z4702,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5923 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6971,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3793,Z7688,(R Z164 u20 20)⟩,⟨(R u84 Z1024 84),(R (R Z4890 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1736,Z6246,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z7124,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z4124,(R Z7793 u64 64),Z331⟩,⟨Z1165,(R Z5269 u103 103),Z1165,Z1165⟩,⟨Z1948,(R Z6598 u64 64),Z1948,Z1948⟩,⟨(R u49 Z2895 49),Z7262,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4386,Z504,Z504⟩,⟨Z1353,(R (R Z5613 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2175 108),(R Z6810 u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7373 u104 104),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7597 u104 104),(R u65 Z34 65)⟩,⟨(R u16 (R u12 Z790 12) 16),Z4769,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1529 93),Z6014,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6996,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R Z7709 u104 104),(R u65 Z233 65)⟩,⟨(R u84 Z1041 84),Z5120,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1787,Z6378,Z1787,Z1787⟩,⟨(R u113 Z2602 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4167,(R (R Z7817 u64 64) u104 104),(R u16 Z358 16)⟩,⟨Z1201,(R (R Z5427 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1984,Z6681,Z1984,Z1984⟩,⟨Z2982,(R Z7291 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z550,Z4462,Z550,Z550⟩,⟨Z1384,(R (R Z5689 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2214 u44 44),Z6836,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3333,Z7491,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,Z7634,(R u65 Z66 65)⟩,⟨(R Z905 u20 20),Z4816,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z6086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z7029,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z276,Z3979,Z7737,Z276⟩,⟨Z1112,(R Z5157 u103 103),Z1112,Z1112⟩,⟨Z1828,Z6449,Z1828,Z1828⟩,⟨Z2681,Z7205,Z2681,Z2681⟩⟩,⟨⟨Z380,Z4219,Z380,Z380⟩,⟨(R u84 Z1239 84),Z5479,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2043,Z6743,Z2043,Z2043⟩,⟨(R u127 Z3043 127),(R Z7331 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4546,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1409,Z5736,Z1409,Z1409⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z6857 u104 104),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3385,(R Z7514 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,Z7657,(R u1 Z103 1)⟩,⟨Z962,Z4850,Z962,Z962⟩,⟨(R Z1657 u80 80),Z6154,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2521 113),Z7084,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z295,Z4016,Z7761,Z295⟩,⟨Z1139,Z5236,Z1139,Z1139⟩,⟨Z1871,Z6514,Z1871,Z1871⟩,⟨(R Z2781 u120 120),Z7235,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4319,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5554,Z1321,Z1321⟩,⟨Z2133,Z6769,Z2133,Z2133⟩,⟨(R Z3180 u64 64),(R Z7352 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,Z4615,Z671,Z671⟩,⟨(R u84 Z1441 84),(R (R Z5798 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2322 109),Z6889,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3501,Z7535,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7573,(R u65 Z21 65)⟩,⟨(R u16 (R u12 Z778 12) 16),(R (R Z4716 u56 56) u120 120),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5958,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2361 109),Z6976,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3800,Z7694,(R u84 Z179 84)⟩,⟨(R u84 Z1028 84),Z5062,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1751,Z6270,Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z7132,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z4134,(R Z7803 u104 104),Z343⟩,⟨Z1177,(R (R Z5281 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1960,(R Z6610 u104 104),Z1960,Z1960⟩,⟨(R u113 Z2928 113),(R Z7267 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4406 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1357,(R (R Z5634 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2180,Z6818,Z2180,Z2180⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7383,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7604 u64 64),(R u1 Z38 1)⟩,⟨(R u16 (R u12 Z794 12) 16),Z4775,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1533 93),Z6030,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z7004,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z255,Z3863,Z7720,Z255⟩,⟨(R u93 Z1076 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,Z6394,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z7174,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4175 u56 56) u120 120),(R Z7841 u64 64),(R u16 Z362 16)⟩,⟨Z1215,Z5445,Z1215,Z1215⟩,⟨Z1995,Z6690,Z1995,Z1995⟩,⟨(R Z2993 u124 124),Z7310,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z556,Z4494,Z556,Z556⟩,⟨Z1391,(R Z5709 u103 103),Z1391,Z1391⟩,⟨(R u108 Z2220 108),Z6843,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3341,Z7501,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,Z7641,(R u65 Z70 65)⟩,⟨(R u84 Z920 84),(R (R Z4822 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6106,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2508 113),Z7043,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3984,(R Z7742 u104 104),Z283⟩,⟨Z1120,(R (R Z5174 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1837,Z6458,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z7210,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4227,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,(R (R Z5495 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2053 u56 56),Z6754,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u60 Z3056 60),(R Z7335 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4558 u103 103),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1413,(R (R Z5748 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R Z6861 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3437,Z7520,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R Z7662 u104 104),(R u65 Z117 65)⟩,⟨(R u84 Z971 84),(R (R Z4855 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z299,Z4023,(R Z7770 u104 104),Z299⟩,⟨Z1143,(R (R Z5243 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u109 Z1906 109),(R Z6538 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z7243,Z2785,Z2785⟩⟩,⟨⟨Z459,Z4332,Z459,Z459⟩,⟨Z1330,(R (R Z5577 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2154,Z6774,Z2154,Z2154⟩,⟨Z3195,Z7357,Z3195,Z3195⟩⟩,⟨⟨Z715,(R (R (R Z4635 u56 56) u103 103) u120 120),Z715,Z715⟩,⟨(R u29 Z1469 29),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6912,Z2329,Z2329⟩,⟨Z3527,(R Z7540 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7580 u104 104),(R u65 Z25 65)⟩,⟨(R u16 (R u12 Z782 12) 16),Z4756,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u29 Z1504 29),Z5978,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),(R Z6984 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3818,Z7700,(R Z189 u76 76)⟩,⟨(R u84 Z1032 84),(R (R Z5069 u56 56) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1759,Z6350,Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R Z7137 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4146,(R Z7808 u104 104),(R Z350 u103 103)⟩,⟨Z1186,(R (R Z5294 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1970,(R (R Z6626 u64 64) u104 104),Z1970,Z1970⟩,⟨Z2946,Z7278,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4434,Z512,Z512⟩,⟨Z1365,Z5654,Z1365,Z1365⟩,⟨Z2189,Z6824,Z2189,Z2189⟩,⟨Z3306,Z7388,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7609 u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4800,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z6050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2467 108),(R Z7011 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z263,Z3874,Z7725,Z263⟩,⟨Z1091,Z5141,Z1091,Z1091⟩,⟨Z1815,Z6414,Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z7180 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z4184,(R Z7847 u64 64),Z366⟩,⟨(R (R Z1227 u20 20) u56 56),Z5458,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2003,Z6719,Z2003,Z2003⟩,⟨(R Z2998 u124 124),Z7316,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4526,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1395,Z5718,Z1395,Z1395⟩,⟨(R u108 Z2225 108),(R Z6847 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,Z7647,(R u1 Z89 1)⟩,⟨(R u84 Z924 84),Z4831,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1628 u64 64),Z6118,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),Z7055,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z287,Z3994,(R Z7746 u104 104),Z287⟩,⟨Z1128,(R (R Z5183 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u108 Z1852 108),Z6478,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2731 u125 125),Z7218,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4238 u56 56) u120 120),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6759,Z2083,Z2083⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z7342 u64 64),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z618,(R Z4592 u103 103),Z618,Z618⟩,⟨(R u12 Z1419 12),(R Z5763 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),(R Z6873 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3488,Z7525,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R (R Z7666 u64 64) u104 104),(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),(R (R Z4864 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6194,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7094 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z316,(R (R Z4033 u56 56) u120 120),(R Z7774 u104 104),Z316⟩,⟨Z1147,Z5249,Z1147,Z1147⟩,⟨Z1930,Z6558,Z1930,Z1930⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7249 u104 104),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4340 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1341,(R (R Z5594 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2159 u44 44),Z6794,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3205 u125 125),(R Z7362 u104 104),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4660 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6947,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3536,(R Z7544 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,Z7591,(R u65 Z29 65)⟩,⟨(R u16 Z786 16),(R Z4760 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1509 29),Z5994,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),(R Z6991 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R Z7704 u64 64),(R u65 Z221 65)⟩,⟨(R u84 Z1036 84),Z5093,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1763,Z6366,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z7146 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,(R Z4158 u103 103),(R Z7813 u104 104),Z354⟩,⟨Z1196,(R (R Z5308 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z1974 u104 104),Z6666,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2962 60),Z7284,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4443,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1374,(R (R Z5668 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2209,(R Z6831 u104 104),Z2209,Z2209⟩,⟨Z3319,(R Z7396 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z7621,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z6066,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z7022,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z270,Z3878,(R Z7732 u64 64),Z270⟩,⟨Z1102,Z5148,Z1102,Z1102⟩,⟨Z1821,Z6434,Z1821,Z1821⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7187 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u16 Z370 16),Z4202,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u84 Z1232 84),(R (R Z5469 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2035,Z6726,Z2035,Z2035⟩,⟨(R Z3025 u63 63),Z7323,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z564,Z4536,Z564,Z564⟩,⟨Z1404,(R Z5726 u103 103),Z1404,Z1404⟩,⟨(R u108 Z2270 108),Z6852,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3370,Z7510,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R Z7652 u104 104),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),Z4839,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),Z6134,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),Z7064,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z291,Z4008,Z7756,Z291⟩,⟨Z1135,Z5213,Z1135,Z1135⟩,⟨(R u108 Z1859 108),Z6494,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2770,Z7228,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z4247,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R Z5543 u103 103),Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6765,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7348,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4604,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),(R (R Z5775 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),(R Z6877 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,(R Z7530 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z7679,Z139⟩,⟨(R u84 Z1020 84),Z4874,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1725,Z6214,Z1725,Z1725⟩,⟨(R u113 Z2550 113),(R Z7110 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z323,Z4043,Z7785,Z323⟩,⟨Z1155,Z5259,Z1155,Z1155⟩,⟨Z1940,Z6582,Z1940,Z1940⟩,⟨(R u127 Z2828 127),(R Z7256 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z491,(R (R Z4355 u56 56) u120 120),Z491,Z491⟩,⟨Z1347,Z5608,Z1347,Z1347⟩,⟨(R u108 Z2166 108),Z6801,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3242 127),Z7368,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z750,Z4687,Z750,Z750⟩,⟨(R u93 Z1486 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z6951 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3542,Z7555,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40083 ok40083)
